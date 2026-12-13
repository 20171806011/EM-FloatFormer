"""Verify frozen text and fail-closed structure only. Never import or run notebook or guard."""
import ast
import copy
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PINS = {
    "README.md": "0ca9066d5a20eba89b96071ce290d636cbb9b6ed865dc3dfab6a9761e07fb778",
    "StageA_READ_ONLY.ipynb": "1a6ae1db782c3b22f6e7206bc38e9a0c88ced25f49703f5d9642bebbed9f5da2",
    "preflight.py": "55c45b932a0b49da2ac6c349a79c273f5096f31036f8e3894f1055b046af8933",
    "source-lock.json": "fb3b16ca00b9e49e5e1c1355163d6ab16c15f5ebfd435485efcf10ccc286e786"
}
GAPS = [
    "NO_LAUNCH 01｜缺少首次分配前即生效、独立于网页和内核的服务端强制回收及最迟停止扣费证明。",
    "NO_LAUNCH 02｜缺少可信的起始可用余额、空实例和空会话清单、零总费率，以及本次从首笔至结清的费用上界与可归属流水。15 CU 是累计建议值，不是硬限。",
    "NO_LAUNCH 03｜缺少原生依赖、模型与分词配置的独立完整性核验，以及全层检查和逐步隔离证据已接入同一受审执行器的证明。",
    "NO_LAUNCH 04｜本包无授权或启动入口。请勿点 Connect，它仍可能分配资源。"
]
IDS = ["notice","resource","bind","checks","census","ownership","numeric","close","sources"]


def need(ok, label):
    if not ok:
        raise ValueError("STATIC_REJECT / NO_LAUNCH: " + label)


def unique(pairs):
    data = {}
    for key, value in pairs:
        need(key not in data, "duplicate field")
        data[key] = value
    return data


def check_guard(text):
    # Never execute text. Accept precisely four static messages and one unconditional stop.
    expected = "".join("print(" + repr(gap) + ")\n" for gap in GAPS) + "raise SystemExit(78)\n"
    need(ast.dump(ast.parse(text)) == ast.dump(ast.parse(expected)), "guard control flow")
    need(text == expected, "guard spelling")


def check_nb(nb, readme):
    need(type(nb) is dict and set(nb) == {"nbformat", "nbformat_minor", "metadata", "cells"}, "notebook keys")
    need(type(nb["nbformat"]) is int and type(nb["nbformat_minor"]) is int and
         (nb["nbformat"], nb["nbformat_minor"]) == (4, 5), "version")
    need(nb["metadata"] == {}, "runtime or other top metadata")
    need(type(nb["cells"]) is list and len(nb["cells"]) == len(IDS), "cell count")
    sections = []
    for cell, ident in zip(nb["cells"], IDS, strict=True):
        need(type(cell) is dict and set(cell) == {"id", "cell_type", "metadata", "source"}, "cell keys")
        need(cell["id"] == ident and cell["cell_type"] == "markdown" and cell["metadata"] == {}, "inert cell")
        need(type(cell["source"]) is list and all(type(s) is str for s in cell["source"]), "plain text")
        text = "".join(cell["source"])
        need(all(s not in text for s in ["<", ">", "[", "]", "://", "data:", "javascript:", "attachment:",
                                           "```", "~~~", "%%", "\u202e", "\u202d"]), "embedded content")
        sections.append(text)
    need("\n\n".join(sections) + "\n" == readme, "text mirror")
    need(all(g in sections[0] for g in GAPS), "missing blocker")


def check_lock(lock, readme):
    need(lock["scope"] == "REFERENCE_DIGESTS_ONLY_NO_EXECUTION", "source scope")
    need(lock["repository"] == "20171806011/EM-FloatFormer" and lock["prefix"] == "research/stage14_open_signal/", "repo")
    need(len(lock["sources"]) == 3, "source count")
    for s, n in zip(lock["sources"], (9, 3, 6), strict=True):
        need(s["directory"] in readme and s["commit"] in readme, "reference")
        need(len(s["file_sha256"]) == n, "file count")
        need(len(bytes.fromhex(s["commit"])) == 20, "commit")
        for h in [s["local_manifest_sha256"], *s["file_sha256"].values()]:
            need(len(bytes.fromhex(h)) == 32, "source digest")


def reject(check, *args):
    try:
        check(*args)
    except ValueError:
        return 1
    raise ValueError("unexpected acceptance / NO_LAUNCH")


def verify():
    text = {}
    for name, expected in PINS.items():
        p = HERE / name
        need(p.is_file() and not p.is_symlink() and p.stat().st_size < 100_000, name)
        data = p.read_bytes()
        need(hashlib.sha256(data).hexdigest() == expected, name)
        text[name] = data.decode("utf-8")
    readme = text["README.md"]
    guard = text["preflight.py"]
    nb = json.loads(text["StageA_READ_ONLY.ipynb"], object_pairs_hook=unique)
    lock = json.loads(text["source-lock.json"], object_pairs_hook=unique)
    check_guard(guard)
    check_nb(nb, readme)
    check_lock(lock, readme)
    # In-memory malformed copies only; no notebook, candidate guard or external command is executed.
    faults = [
        lambda n: n["metadata"].update({"accelerator": "GPU"}),
        lambda n: n["metadata"].update({"kernelspec": {"name": "python3"}}),
        lambda n: n["metadata"].update({"colab": {"provenance": []}}),
        lambda n: n["cells"][0].update({"cell_type": "code"}),
        lambda n: n["cells"][1].update({"cell_type": "raw"}),
        lambda n: n["cells"][-1].update({"outputs": []}),
        lambda n: n["cells"][1].update({"attachments": {}}),
        lambda n: n["cells"][0]["metadata"].update({"trusted": True}),
        lambda n: n["cells"].append(copy.deepcopy(n["cells"][0])),
        lambda n: n["cells"].pop(),
        lambda n: n["cells"][1]["source"].append("<div>"),
        lambda n: n["cells"][1]["source"].append("![link](placeholder)"),
        lambda n: n["cells"][0]["source"].clear(),
        lambda n: n["cells"].reverse(),
    ]
    count = 0
    for inject in faults:
        view = copy.deepcopy(nb)
        inject(view)
        count += reject(check_nb, view, readme)
    for bad in (guard.replace("SystemExit(78)", "SystemExit(0)"), guard.rsplit("raise", 1)[0],
                "import sys\n" + guard, guard + "pass\n", guard.replace("NO_LAUNCH", "POSTPONED")):
        count += reject(check_guard, bad)
    count += reject(unique, [("metadata", {}), ("metadata", {})])
    need(count == 20, "mutation count")
    print("STATIC_ONLY / NO_LAUNCH | 9 Markdown | 0 code | 18 source pins | 20 mutations rejected")


if __name__ == "__main__":
    verify()

