"""Offline official 4B byte-range and resource plan; no fetch or torch."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

REV = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
MODEL = "Qwen/Qwen3.5-4B"
FILES = tuple(f"model.safetensors-{i:05d}-of-00002.safetensors" for i in (1,2))
LOCK_SHA = "878db28c8d38b9e2fa1489d408ea3e86ba1f9ed8494e65eb4136958d122041b1"
STREAM_SHA = "8ff5cc96de5a17688e2753c858c70ac97791b6bb3d29e00d63dca53f946952b0"
MTP_SHA = "9d00d7c67eeeee0025a2d638ef40b13f7918d1af4008a237500fb2a20a911882"
HEAD_SHA = ("f46b4aa8c303583fedfb3780fd2a3b981300ee9cad9bc624999bac343e799fd7",
            "270d6faae3bc0e1642498e5ef12d222429a666c781022fb891302e42361b9d66")
TOKENS_SHA = "af7841ba08f670e9b5298413eb79699162c91905e7a6515330c944eecee9393d"
PROMPT = (4274,279,8028,13)
TIE = "model.language_model.embed_tokens.weight"
NORM = "model.language_model.norm.weight"
BUDGET_CPU_SECONDS=300
BUDGET_WALL_SECONDS=3600
CHUNK = 128*2**20
GROUP_BYTES_MAX = 1_497_246_400  # tie + largest co-resident decoder
DISK_RESERVE = 1536*2**20
MIN_MEM = 4*2**30
MIN_DURING_MEM = 2*2**30
RSS_LIMIT = 3*2**30
HEX = re.compile("[0-9a-f]{64}")


def need(ok, message):
    if not ok:
        raise ValueError(message)


def unpack(raw):
    def unique(pairs):
        d = dict(pairs)
        need(len(d)==len(pairs),"duplicate JSON")
        return d
    return json.loads(raw, object_pairs_hook=unique)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",",":"), allow_nan=False).encode()


def valid_sha(val):
    return type(val) is str and HEX.fullmatch(val) is not None


def pinned(path,want):
    need(not path.is_symlink() and path.is_file() and path.stat().st_size < 100000,
         "missing pinned data")
    raw = path.read_bytes()
    need(sha256(raw).hexdigest()==want, "pin mismatch")
    return raw


@dataclass(frozen=True)
class Tensor:
    key: str
    block: str
    file: str
    start: int
    end: int
    shape: tuple
    dtype: str
    src: str
    dst: str

    @property
    def nbytes(self):
        return self.end-self.start


def inventory(e1,stream):
    lock = unpack(pinned(e1/"qwen.complete.lock.json", LOCK_SHA))
    source = unpack(pinned(stream/"stream.receipt.json",STREAM_SHA))
    mtp = unpack(pinned(e1/"mtp_candidate.json",MTP_SHA))
    need(lock["model"]==source["model"]==mtp["model"]==MODEL and
         lock["revision"]==source["revision"]==mtp["revision"]==REV,"model identity")
    drop = set(mtp["proposed_exclusions"])
    need(len(drop)==15, "MTP inventory")
    rows,groups,seen,counts={},defaultdict(dict),set(),Counter()
    for i,name in enumerate(FILES):
        s = source["shards"][name]
        pin = lock["files"][name]
        raw = pinned(e1/f"header{i+1}.json", HEAD_SHA[i])
        h = unpack(raw)
        h.pop("__metadata__",None)
        payload = 8+len(raw)
        keys = sorted(h)
        need(s["name"]==name and s["whole_file_sha256"]==pin["sha256"] and
             sha256(("\n".join(keys)+"\n").encode()).hexdigest()==s["sorted_names_sha256"] and
             len(keys)==(87,651)[i], "source key order or whole-file pin")
        cast = s["f32_expected_bf16"]
        need(set(cast)=={k for k,v in h.items() if v["dtype"]=="F32"}, "wrong physical F32 names")
        cursor = 0
        for k,r in sorted(h.items(),key=lambda p:p[1]["data_offsets"]):
            lo,hi = r["data_offsets"]
            need(lo==cursor and lo<hi and k not in seen,"range overlap/gap/duplicate key")
            seen.add(k); cursor=hi
        need(cursor+payload == pin["bytes"],"shard length")
        for k,digest in zip(keys,s["per_key_sha256"],strict=True):
            r = h[k]; lo,hi = r["data_offsets"]
            group = None
            if k == TIE:
                group = "tied"
            elif k == NORM:
                group = "norm"
            elif re.fullmatch(r"model\.language_model\.layers\.\d+\..+",k):
                group = k.split(".")[3]
                need(0<=int(group)<32 and str(int(group))==group,"invalid actual Layer")
            elif k in drop:
                counts["mtp"] += 1
            else:
                need(k.startswith("model.visual."),"unknown route")
                counts["vision"] += 1
            dst = cast.get(k,digest)
            need(valid_sha(digest) and valid_sha(dst),"invalid source/deploy digest")
            if group is not None:
                counts["text"] += 1
                row = Tensor(k,group,name,lo+payload,hi+payload,tuple(r["shape"]),r["dtype"],digest,dst)
                groups[group][k]=row; rows[k]=row
    need(counts=={"text":426,"vision":297,"mtp":15} and drop<=seen and
         len(seen)==738 and set(groups)=={"tied","norm",*(str(i) for i in range(32))},
         "coverage")
    need(Counter(r.dtype for r in rows.values())=={"F32":48,"BF16":378},"text cast split")
    return lock,groups,rows,counts


def merged(group):
    """Exactly union of selected adjacent tensor bytes; max 128 MiB per request."""
    seq=[]
    for name in FILES:
        spans=[]
        for r in sorted((r for r in group.values() if r.file==name),key=lambda r:r.start):
            if spans and spans[-1][1]==r.start:
                spans[-1]=(spans[-1][0],r.end)
            else:
                spans.append((r.start,r.end))
        for start,end in spans:
            seq += [(name,a,min(a+CHUNK,end)) for a in range(start,end,CHUNK)]
    need(sum(b-a for _,a,b in seq)==sum(t.nbytes for t in group.values()),"wrong request union")
    return seq


def mem():
    return int(next(x.split()[1] for x in Path("/proc/meminfo").read_text().splitlines()
                    if x.startswith("MemAvailable:")))*1024


def free(path):
    fs = os.statvfs(path)
    return fs.f_bavail*fs.f_frsize


def report(e1,stream,work):
    lock,g,rows,counts = inventory(e1,stream)
    byte_counts = {key:sum(t.nbytes for t in group.values()) for key,group in g.items()}
    requests = {k: len(merged(v)) for k,v in g.items()}
    text = sum(byte_counts.values())
    maxblock = max(x for k,x in byte_counts.items() if k.isdigit())
    need(text==8411510272 and maxblock==225848000 and byte_counts["tied"]==1271398400
         and byte_counts["tied"]+maxblock==GROUP_BYTES_MAX, "hard resource gates")
    mem_now,disk_now = mem(),free(work)
    config=lock["files"]["config.json"]["bytes"]
    return dict(model=MODEL, revision=REV, stream_receipt_sha256=STREAM_SHA,
                plan_status="PLAN_ONLY_NO_HOST_OR_NETWORK", stage_C="NOT_EVALUATED",
                expected_raw=738,unloaded_vision=counts["vision"],excluded_mtp_physical=counts["mtp"],
                expected_text_tensors=counts["text"],expected_text_payload_bytes=text,torch_text_blocks=32,
                expected_f32_cast_tensors=48,expected_tied_parameters=1,tied_bf16_bytes=byte_counts["tied"],
                largest_decoder_bytes=maxblock,largest_decoder_layers=sorted(int(k) for k in byte_counts if
                    k.isdigit() and byte_counts[k]==maxblock),
                source_by_block_bytes=byte_counts,source_by_block_requests=requests,
                total_range_requests=sum(requests.values()),pending_config_bytes=config,native_gpu=False,
                planned_stream_payload_limit_bytes=text+config,
                simultaneously_mapped_payload_limit_bytes=GROUP_BYTES_MAX,
                max_request_bytes=CHUNK,reserve_disk_bytes=DISK_RESERVE,mem_available=mem_now,
                disk_available=disk_now,pinned_standard_min_mem=16*2**30,
                pinned_snapshot_size=sum(p["bytes"] for p in lock["files"].values()),
                pinned_standard_preflight_sufficient_ram=mem_now>=16*2**30,
                pinned_standard_preflight_disk_with_reserve=disk_now>=sum(p["bytes"] for p in lock["files"].values())+DISK_RESERVE,
                streaming_preflight_sufficient_ram=mem_now>=MIN_MEM,
                streaming_preflight_disk_with_reserve=disk_now>=GROUP_BYTES_MAX+DISK_RESERVE,
                cpu_seconds_cap=BUDGET_CPU_SECONDS,wall_seconds_cap=BUDGET_WALL_SECONDS,
                planned_prompt_ids=PROMPT,logic="exact tensor union; no whole-shard transfer",parallelism=1)


if __name__ == "__main__":
    if len(sys.argv)!=4:
        raise SystemExit("plan.py PINNED_E1 STREAM_RECEIPT_DIR EXPLICIT_WORK_DIR")
    print(json.dumps(report(*map(Path,sys.argv[1:])),sort_keys=True,indent=2))
