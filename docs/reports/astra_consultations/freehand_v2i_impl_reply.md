 ├─ 我先核对仓库、蓝图和取证文件。清单实际列出的是 6 个模块和 2 个测试文件，共
 │  8 个；你限定只能创建点名文件，所以我不会自行补第 9 个。验证只跑指定的静态检
 │  查和两份测试，不启动 screen 或 confirm5。

 ├─ $ pwd; uname -s; git rev-parse HEAD; git branch --show-curr… · timeout 20s
 │    /c/Users/李则徐/.gemini/antigravity/scratch/EM-FloatFormer
 │    MINGW64_NT-10.0-26300
 │    752cc0fb4d07cda18037d384f1cf9a86aa44be0e
 │    … +3 lines
 │    /c/Users/李则徐/.gemini
 │    <USER_HOME>

 ├─ $ D='<LOCAL_BRAIN>/ · timeout 20s
 │    8353 <LOCAL_BRAIN>/
 │    10685 <LOCAL_BRAIN>/
 │    73778 <LOCAL_BRAIN>/
 │    … +213 lines
 │    
 │    把 S3/S4 和旧 S1/S2/C25/E 在完全相同输入及成本下比较，种子和角色表冻结…

 ├─ $ D='<LOCAL_BRAIN>/ · timeout 20s
 │    {
 │      "schema": "v2i_fast_forensics_v2_factored",
 │      "head": "752cc0fb4d07cda18037d384f1cf9a86aa44be0e",
 │    … +1033 lines
 │        else:
 │            parent()

 ├─ $ cd research/stage14_open_signal; wc -l phase2_v2{h,f}*.py… · timeout 20s
 │       142 phase2_v2h_encoder.py
 │       283 phase2_v2h_full116_cpu_audit.py
 │       252 phase2_v2h_prereg_manifest.py
 │    … +464 lines
 │        assert r["min_yd"] == 1 and r["median_abs_a"] == 2.5 and r["count_a…
 │        assert r["odd_only_both_correct"] == 1

 ├─ $ cd research/stage14_open_signal; cat phase2_v2h_verify.py… · timeout 20s
 │    """Read-only scalar replay. No Torch, RF generation, checkpoint or CLI …
 │    from __future__ import annotations
 │    
 │    … +372 lines
 │    -rw-r--r-- 1 李则徐 197121  12M 12月 12 17:50 results_phase2_v2/phase2_…
 │    -rw-r--r-- 1 李则徐 197121 242K 12月 12 09:14 results_phase2_v2/phase2_…

 ├─ $ cd research/stage14_open_signal; cat phase2_v2h_full116_c… · timeout 15s
 │    """Frozen H1 diagnostics. Exactly 2 direct and 14 ambient fits on histo…
 │    
 │    Run only via phase2_v2h_runtime audit. No Fresh loader or model selecti…
 │    … +278 lines
 │    if __name__ == "__main__":
 │        main()

 ├─ $ cd research/stage14_open_signal; cat phase2_v2f_4ep_role_… · timeout 15s
 │    """Matched physical sketches and full116 CPU readers. Diagnostic histor…
 │    
 │    One ephemeral compact cache per split. No mini-batch models, test calib…
 │    … +400 lines
 │    if __name__ == "__main__":
 │        main()

 ├─ $ cd research/stage14_open_signal; cat phase2_v2f_mixed_rf_… · timeout 15s
 │    """Fixed CPU G2 scenes on actual V2F encoders, F1 reconstruction, host …
 │    
 │    import copy
 │    … +594 lines
 │    if __name__ == "__main__":
 │        main()

 ├─ $ cd research/stage14_open_signal; cat phase2_v2e_116tok_cp… · timeout 20s
 │    """DIAGNOSTIC_HISTORY_ONLY. Run via phase2_v2e_runtime packet after dir…
 │    
 │    Frozen U, fixed beta_s. No task-dependent rescaling. Compact feature ba…
 │    … +726 lines
 │        levels = np.r_[rng.uniform(14, 20, n // 2), rng.uniform(22, 30, n /…
 │        noise *= 10 ** (-levels[:, None] / 20)

 ├─ $ cd research/stage14_open_signal; rg -n 'def _endpoint_out… · timeout 20s
 │    /usr/bin/bash: line 1: rg: command not found
 │    /usr/bin/bash: line 1: rg: command not found
 │    /usr/bin/bash: line 1: rg: command not found
 │    … +639 lines
 │            val |= FLAG_LOW_ANCHOR
 │        if reserved:

 ├─ $ cd research/stage14_open_signal; cat phase2_v2_116tok.py … · timeout 20s
 │    """Append-only 3 x 8 relational slots. Neither the encoder nor the pack…
 │    
 │    For each page the complete Stage 14B packet comes first, including its …
 │    … +520 lines
 │    
 │    {"classification":"DIAGNOSTIC_HISTORY_ONLY","selected_arm":null,"phase3…

 ├─ $ cd research/stage14_open_signal; grep -n -A100 -E '^def (… · timeout 15s
 │    1630:def _endpoint_out_dim(endpoint: str) -> int:
 │    1631-    if endpoint in ("amplitude_ordering", "open_signed_frequency"):
 │    1632-        return 1
 │    … +500 lines
 │            spec_full_emb = fe_full.spec_proj(spec_full_feats).cpu()
 │            spec_pow_emb = fe_full.spec_proj(spec_pow_feats).cpu()

 ├─ $ cd research/stage14_open_signal; grep -n -A65 -E '^PROTOC… · timeout 15s
 │    38:PROTOCOL = dict(classification='DIAGNOSTIC_HISTORY_ONLY', train_spli…
 │    39-    eval_split='phase2_promotion', train_seed_base=2241000, eval_see…
 │    40-    train_pairs=2048, eval_pairs=512, batch_size=128, epochs=40, ste…
 │    … +341 lines
 │    25-def unit(z):
 │    26-    return z / den(z.abs())

 ├─ $ cd research/stage14_open_signal; git ls-files -s -- resul… · timeout 20s
 │    100644 8cb41fbd6b3954554332e9faee4bd12ef59f85c1 0 results_phase2_v2/phas…
 │    100644 f0dfa53b3d4431985001f5a8f0e577a3ff2bfa47 0 results_phase2_v2/phas…
 │    100644 d448b95b937de818806adb4a9af0f49508718068 0 results_phase2_v2/phas…
 │    … +32 lines
 │    ls: cannot access 'tests/__init__.py': No such file or directory
 │    -rw-r--r-- 1 李则徐 197121 354 12月  6 04:33 __init__.py

 ├─ $ cd research/stage14_open_signal; cat __init__.py; head -6… · timeout 20s
 │    """Stage 14 Open-Signal Understanding: Reversible C1+C5 Complex I/Q Fro…
 │    from __future__ import annotations
 │    
 │    … +358 lines
 │    "stage14b_sha256":"ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f…
 │    "source_sha256":"a203f56aa7b822976cc71f3b0c6013399ee47479cb7c03e71d6ec4…

 ├─ $ cd research/stage14_open_signal; grep -n -A90 'class Phas… · timeout 20s
 │    1567:class Phase1ShallowProbe(nn.Module):
 │    1568-    """Capped <=250k shallow reader: Linear(D, 64) + coord_proj + …
 │    1569-
 │    … +226 lines
 │    869-    scanned = 0
 │    870-

 ├─ 已核对固定 HEAD 和两份蓝图。仓库有两处与任务描述不同：Mixed-RF 归档实际名为
 │  phase2_v2f_mixed_rf_and_contracts_audit.json；旧频率探针是单输出、232193 参
 │  数，也没有归档 ID 行。我会用实际归档并核验指纹；频率按你指定的 232322 参数
 │  使用原生双输出探针，两个输出训练同一标量目标，原生解码仍只读第 0 列。新增
 │  ID 单独标注，不当作历史复现。

 ├─ $ command -v apply_patch || :; cd research/stage14_open_sig… · timeout 15s
 │    def guard_commit():
 │        import win32job as job
 │        handle = job.CreateJobObject(None, 'Phase2V2A_' + str(os.getpid()))
 │    … +191 lines
 │    "full116_qr_plus_const":{"scores"
 │    "full116_qr_plus_v2e":{"scores"

 ├─ $ set -eC; cd research/stage14_open_signal; cat … +123 lines · timeout 20s
 │    (no output)

 ├─ $ set -eC; cd research/stage14_open_signal; cat … +275 lines · timeout 20s
 │    /usr/bin/bash: line 176: warning: here-document at line 1 delimited by …

 ├─ $ cd research/stage14_open_signal; wc -lc phase2_v2i_*.py; … · timeout 10s
 │      122  4802 phase2_v2i_encoder.py
 │      175  8103 phase2_v2i_probe_protocol.py
 │      297 12905 total
 │    … +23 lines
 │            self.eval()
 │    508166144

 ├─ $ set -e; cd research/stage14_open_signal; f=pha… +102 lines · timeout 20s
 │      274 13452 phase2_v2i_probe_protocol.py

 ├─ $ set -eC; cd research/stage14_open_signal; cat … +143 lines · timeout 20s
 │    (no output)

 ├─ $ set -e; cd research/stage14_open_signal; tail … +114 lines · timeout 15s
 │            raise RuntimeError("CPU-only Torch required")
 │        torch.set_num_threads(4)
 │        assert torch.get_num_threads() == 4

 ├─ $ set -eC; cd research/stage14_open_signal; cat … +122 lines · timeout 15s
 │    (no output)

 ├─ $ set -e; cd research/stage14_open_signal; cat >>… +57 lines · timeout 15s
 │      310 13712 phase2_v2i_runtime.py
 │    i/lf    w/crlf  attr/text=auto eol=crlf   
results_phase2_v2/phase2_v2e_116…
 │    i/lf    w/crlf  attr/text=auto eol=crlf   
results_phase2_v2/phase2_v2f_4ep…
 │    i/lf    w/crlf  attr/text=auto eol=crlf   
results_phase2_v2/phase2_v2f_mix…
 │    i/lf    w/crlf  attr/text=auto eol=crlf   
results_phase2_v2/phase2_v2h_s1_…

 ├─ $ set -e; cd research/stage14_open_signal; tail … +114 lines · timeout 15s
 │                    for metric, sign in (("B", 1), ("B_fp32", 1), ("L", -1)…
 │                        deltas[f"{ep}/{split}/{axis}/{metric}"] = sign * (
 │                            b["paired"][axis][metric] - a["paired"][axis][m…

 ├─ $ set -e; cd research/stage14_open_signal; cat >… +103 lines · timeout 15s
 │    (no output)

 ├─ $ set -eC; cd research/stage14_open_signal; cat … +102 lines · timeout 15s
 │    (no output)

 ├─ $ set -e; cd research/stage14_open_signal; cat >… +122 lines · timeout 20s
 │    (no output)

 ├─ $ set -e; cd research/stage14_open_signal; cat >… +103 lines · timeout 15s
 │    (no output)

 ├─ $ set -e; cd research/stage14_open_signal; tail … +127 lines · timeout 15s
 │            dst["scores"][key] = au.evaluate(ep, models[k], sketch, isolate…
 │            if key == ID:
 │                with patch.object(au, "_Selected", encoder):
 │    … +5 lines
 │      582 phase2_v2i_screen_cpu_audit.py
 │     1490 total

 ├─ $ cd research/stage14_open_signal; head -100 phase2_v2i_run… · timeout 15s
 │    """Windows-only V2-I diagnostic launcher. The job bounds commit, not ma…
 │    from __future__ import annotations
 │    
 │    … +335 lines
 │    1400-    total_steps = n_epochs * steps_per_ep
 │    1401-    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=…

 ├─ 编码器、统一训练协议和两个审计入口已写好。训练数据在映射关闭前逐块克隆，并
 │  按第 92 号槽掩码清零；每臂训练结束后释放，再用原始 ambient_rows 评估。现在
 │  补独立标量复核与快速测试，重点验证掩码、梯度、逐父对统计和负控，不跑长审
 │  计。

 ├─ $ set -eC; cd research/stage14_open_signal; cat … +108 lines · timeout 15s
 │    (no output)

 ├─ $ set -eC; cd research/stage14_open_signal; cat … +117 lines · timeout 15s
 │    (no output)

 ├─ $ set -e; cd research/stage14_open_signal; f=phas… +72 lines · timeout 15s
 │    (no output)

 ├─ $ set -e; cd research/stage14_open_signal; cat >>… +62 lines · timeout 15s
 │    def test_clean_text_zero_delta(frozen, k):
 │        receipt = screen.clean_bypass(frozen[0], k)
 │        assert receipt["clean_text_bypass"] == receipt["all_masked_bypass"]…
 │        assert receipt["encoder_calls"] == receipt["export_calls"] == 0 and…

 ├─ $ set -e; cd research/stage14_open_signal; tail -… +89 lines · timeout 15s
 │            assert min(err.values()) >= 0 and max(err.values()) == p["max_n…
 │            assert len(silent) == len(p["silent_page_max"]) == p["silence_p…
 │            assert set(silent.values()) == {0.0} and p["max_candidate_vs_le…

 ├─ $ set -eC; cd research/stage14_open_signal; cat … +102 lines · timeout 15s
 │    (no output)

 ├─ $ set -e; cd research/stage14_open_signal; cat >… +110 lines · timeout 15s
 │            full_checks()
 │        assert "torch" not in sys.modules
 │        print("verified torch_imported=False")
 │    … +2 lines
 │    if __name__ == "__main__":
 │        main()

 ├─ $ set -e; cd research/stage14_open_signal; cat >… +102 lines · timeout 15s
 │    (no output)

 ├─ $ set -e; cd research/stage14_open_signal; tail … +103 lines · timeout 15s
 │        for k, v in dict(selected_arm=S3, phase3a_admitted=0, gpu_spend_usd…
 │            with pytest.raises(ValueError):
 │                rt.policy_guard({**rt.POLICY, k: v})
 │    … +10 lines
 │       303  14711 tests/test_phase2_v2i_probe_and_audit.py
 │      2343 110209 total

 ├─ $ python -B -m research.stage14_open_signal.phase2_v2i_v… · timeout 1m 00s
 │    STATIC files=8 HYGIENE_HITS=0 SECRET_HITS=0 git_diff=empty partial=0 CP…
 │    verified torch_imported=False

 ├─ $ python -B -m research.stage14_open_signal.phase2_v2i_r… · timeout 3m 00s
 │    .....................................                                  …
 │    37 passed in 32.96s
 │    execution_audit {"exit_code": 0, "worker_pid": 15304, "wall_time_s": 42…

 ├─ $ git rev-parse HEAD; git branch --show-current; git diff -… · timeout 20s
 │    752cc0fb4d07cda18037d384f1cf9a86aa44be0e
 │    research/stage10-obs-to-operator-v2
 │    ?? research/stage14_open_signal/phase2_v2i_5seed_confirm_cpu_audit.py
 │    … +106 lines
 │    phase2_v2i_verify.py:335:def full_checks():
 │    phase2_v2i_verify.py:359:def main():

 ├─ 静态检查和首轮 37 项测试已通过，PeakPagefileUsage 为 810,696,704 字节。我还
 │  会补一个小型集成测试，让真实 au.banks 和 ambient_rows 在 4 页合成输入上走完
 │  一次，并在退出时覆盖旧存储，检查克隆是否真的独立。这个测试不启动审计或训
 │  练。

 ├─ $ cd research/stage14_open_signal; grep -n -A58 'class Spec… · timeout 10s
 │    263:class SpectralRows:
 │    264-    """Frozen CPU components; expand only the selected rows in refe…
 │    265-
 │    … +206 lines
 │    483-def _build_c5_templates(split: str) -> list[tuple[int, int, int, in…
 │    484-    """8 disjoint (on_1, off_1, on_2, off_2) pulse templates with g…

 ├─ $ set -e; cd research/stage14_open_signal; f=test… +42 lines · timeout 15s
 │    (no output)

 ├─ $ set -e; cd research/stage14_open_signal; f=phase2_v2i_scr… · timeout 15s
 │                        a, b = (row[view][k if view == "direct" else name(k…
 │                                ["scores"][split][q]["both_correct_count"] …
 │                        deltas[f"{ep}/{view}/{split}/{q}"] = b - a
 │    … +13 lines
 │                for seed in map(str, SEEDS[:2]):
 │    147:                diagnostic_decision="NO_GO" if failures else "PASS_…

 ├─ $ set -e; cd research/stage14_open_signal; f=tests/test_pha… · timeout 10s
 │    253:    dual = dict(kind="dual", db=10, arms={k: {q: dict(metrics=dict(…

 ├─ $ python -B -m research.stage14_open_signal.phase2_v2i_v… · timeout 1m 00s
 │    STATIC files=8 HYGIENE_HITS=0 SECRET_HITS=0 git_diff=empty partial=0 CP…
 │    verified torch_imported=False

 ├─ $ python -B -m research.stage14_open_signal.phase2_v2i_r… · timeout 3m 00s
 │    ......................................                                 …
 │    38 passed in 29.97s
 │    execution_audit {"exit_code": 0, "worker_pid": 13720, "wall_time_s": 33…

 ├─ $ git diff --name-only HEAD; git diff --quiet HEAD && echo … · timeout 20s
 │    TRACKED_DIFF_EMPTY
 │    752cc0fb4d07cda18037d384f1cf9a86aa44be0e
 │    research/stage10-obs-to-operator-v2
 │    … +7 lines
 │    ?? research/stage14_open_signal/tests/test_phase2_v2i_probe_and_audit.py
 │    8

 ├─ Phase 2 V2-I 实现完成。最终测试 38 passed，0 failed，0 skipped。 静态检查通
 │  过，全部测试均在指定的 Windows Job Object 内运行，原有跟踪文件零修改。
 │
 │  1. 新增文件
 │
 │  全部位于 research/stage14_open_signal/：
 │
 │  ┌────────────────────────────────────┬────────────────────────────────────┐
 │  │                文件                │              实现内容              │
 │  ├────────────────────────────────────┼────────────────────────────────────┤
 │  │ phase2_v2i_encoder.py              │ S3/S4 正交增益编码、功率反解、     │
 │  │                                    │ 116-token 前端                     │
 │  ├────────────────────────────────────┼────────────────────────────────────┤
 │  │ phase2_v2i_probe_protocol.py       │ 统一 S_absorb 协议、关联收缩训练、 │
 │  │                                    │ 校准与梯度对等验证                 │
 │  ├────────────────────────────────────┼────────────────────────────────────┤
 │  │ phase2_v2i_runtime.py              │ Windows Job Object、内存限制、进度 │
 │  │                                    │ 检查点、原子发布                   │
 │  ├────────────────────────────────────┼────────────────────────────────────┤
 │  │ phase2_v2i_screen_cpu_audit.py     │ 双臂筛选、Mixed-RF、P0、负控、四端 │
 │  │                                    │ 点评估与确定性筛选规则             │
 │  ├────────────────────────────────────┼────────────────────────────────────┤
 │  │ phase2_v2i_5seed_confirm_cpu_audi… │ 五种子合并、16 次新增拟合计划、历  │
 │  │                                    │ 史基线比较与诊断门禁               │
 │  ├────────────────────────────────────┼────────────────────────────────────┤
 │  │ phase2_v2i_verify.py               │ 无 Torch 静态验证及完整结果标量回  │
 │  │                                    │ 放                                 │
 │  ├────────────────────────────────────┼────────────────────────────────────┤
 │  │ tests/test_phase2_v2i_encoder.py   │ 编码器、逆映射、物理前端、负控与旁 │
 │  │                                    │ 路测试                             │
 │  ├────────────────────────────────────┼────────────────────────────────────┤
 │  │ tests/test_phase2_v2i_probe_and_a… │ 探针、梯度对等、统计、筛选规则与运 │
 │  │                                    │ 行约束测试                         │
 │  └────────────────────────────────────┴────────────────────────────────────┘
 │
 │  数量说明： 任务标题写的是 9 个文件，但逐项清单实际只指定了 6 个模块和 2 个
 │  测试文件。按照严格白名单要求，实际只创建这 8 个文件，没有自行添加第 9 个。
 │
 │  2. 最终验证结果
 │
 │  静态检查
 │
 │  指定的 --static-only 命令退出码为 0。
 │
 │  STATIC files=8 HYGIENE_HITS=0 SECRET_HITS=0 git_diff=empty partial=0
 │  CPU_ONLY=2.12.1+cpu threads=4 limit=2999984128
 │  verified torch_imported=False
 │
 │  Job Object 内的 pytest
 │
 │  指定的两份测试文件最终运行结果：
 │
 │  ...................................... [100%]
 │  38 passed in 29.97s
 │
 │  ┌────────────────────────────┬─────────────────────┐
 │  │          实测指标          │        结果         │
 │  ├────────────────────────────┼─────────────────────┤
 │  │ 退出码                     │                   0 │
 │  ├────────────────────────────┼─────────────────────┤
 │  │ Passed                     │                  38 │
 │  ├────────────────────────────┼─────────────────────┤
 │  │ Failed / Skipped           │               0 / 0 │
 │  ├────────────────────────────┼─────────────────────┤
 │  │ PeakPagefileUsage          │   850,268,160 bytes │
 │  ├────────────────────────────┼─────────────────────┤
 │  │ PeakWorkingSetSize         │   710,041,600 bytes │
 │  ├────────────────────────────┼─────────────────────┤
 │  │ PeakJobMemoryUsed          │   850,268,160 bytes │
 │  ├────────────────────────────┼─────────────────────┤
 │  │ Process / Job Commit Limit │ 2,999,984,128 bytes │
 │  ├────────────────────────────┼─────────────────────┤
 │  │ 峰值提交内存占限额         │              28.34% │
 │  ├────────────────────────────┼─────────────────────┤
 │  │ Worker 实际墙钟时间        │           33.8084 s │
 │  ├────────────────────────────┼─────────────────────┤
 │  │ attached_suspended         │                true │
 │  └────────────────────────────┴─────────────────────┘
 │
 │  线程和环境变量均符合指定配置，实际执行了 CREATE_SUSPENDED →
 │  AssignProcessToJobObject → ResumeThread。
 │
 │  3. 已实际验证的关键性质
 │
 │  - 编码器：Float64 逆映射、FP32 误差门限、全暗零输出、共轭奇偶性、U(1) 旋转
 │    不变性、Q/U/R 有限性和非负性。
 │  - 交换测试：S3/S4 均通过 [19,7] ↔ [7,19] 的 Q/U/R 检查。
 │  - 冻结前端：真实 Stage 14B 前缀 0:92 逐位一致，BF16 重建一致，全屏蔽保护有
 │    效。
 │  - 负控：两个候选臂均通过 power_only C5 和 metadata_only timing 各 16/16 对
 │    的完整 BF16 包逐位相等检查，编码器调用为零。
 │  - 纯文本旁路：现有 CausalToyHost 哨兵上的 logits 差值为 0.0，缓存一致。
 │  - 参数量：AMP 为 232193，C5、Timing、Frequency 为 232322。
 │  - 关联收缩：四端点均在合成 [4,116,2560] 输入上通过前向、梯度及训练校准对等
 │    门限。
 │  - 存储生命周期：四页小型集成测试实际经过 au.banks 和 ambient_rows，关闭模拟
 │    映射并覆盖旧存储后，克隆数据仍有效，重新合成的完整包逐位一致。
 │  - 统计逻辑：逐父对交集、单向 BF16 损失、五种子复用、默认 S3 与 S4 非退化否
 │    决规则均通过测试。
 │
 │  训练紧凑源张量的固定尺寸核算为 508,166,144 bytes，代码中已加入尺寸断言、独
 │  立 .clone()、第 92 槽活动掩码，以及逐臂释放和垃圾回收。
 │
 │  4. 两项仓库实际情况说明
 │
 │  核对固定 HEAD 后，发现任务描述与现有仓库有两处差异，已显式处理：
 │
 │  1. Mixed-RF 历史归档实际名为 phase2_v2f_mixed_rf_and_contracts_audit.json。
 │     实现使用该真实文件，并通过固定 Git blob、检查点 SHA256 和历史报表结构验
 │     证其来源。
 │  2. Frequency 历史探针原为单输出、232193 参数，且没有历史 ID 行。V2-I 按你的
 │     明确要求使用原生双输出、232322 参数探针，两个输出共同监督同一标量目标，
 │     保留原生频率解码的第 0 列读出。新增 ID 单独记录，不冒充历史复现。
 │
 │  没有引入额外任务专用头，也没有使用正反向结果合成测试预测。
 │
 │  5. Git 最终状态
 │
 │  - HEAD：752cc0fb4d07cda18037d384f1cf9a86aa44be0e
 │  - 分支：research/stage10-obs-to-operator-v2
 │  - git diff --name-only HEAD：完全为空
 │  - git diff --quiet HEAD：退出码 0
 │  - 排除指定保留目录后，未跟踪文件：恰好上述 8 个
 │  - research/stage11_pilot/：未操作
 │  - 未提交、未暂存，没有生成审计结果或 .partial.json。
 │
 │  6. 明确未执行的工作
 │
 │  严格遵守本轮授权边界，没有启动以下任务：
 │
 │  - screen
 │  - confirm5
 │  - 1000 页 P0 完整压力审计
 │  - 11 × 128 页完整 Mixed-RF 审计
 │  - 真实训练集 [128,116,2560] 启动对等审计
 │  - 完整结果 JSON 的后验验证
 │  - Fresh 数据生成或评估、Colab、Modal、Lean、GPU 任务
 │
 │  因此，当前通过的是实现、静态检查与快速测试，尚不能宣称完整 V2-I 科学实验通
 │  过，也没有产生实际 screen_winner。
 │
 │  所有审计入口仍锁定：
 │
 │  {
 │    "classification": "DIAGNOSTIC_HISTORY_ONLY",
 │    "selected_arm": null,
 │    "phase3a_admitted": false,
 │    "gpu_spend_usd": 0.0
 │  }
 │
 │  本轮交付完成，保持零 GPU 开销、零既有跟踪文件修改、零长审计启动。

gpt-6.3-astra · max · context 168.8K/272.0K (62%) · session in 3.7M (91% cached) out 60.3K · done · session <USER_HOME>\.freehand\sessions\20261212-222608-5ec01e
**Phase 2 V2-I 实现完成。最终测试 38 passed，0 failed，0 skipped。** 静态检查通过，全部测试均在指定的 Windows Job Object 内运行，原有跟踪文件零修改。

## 1. 新增文件

全部位于 `research/stage14_open_signal/`：

| 文件 | 实现内容 |
|---|---|
| `phase2_v2i_encoder.py` | S3/S4 正交增益编码、功率反解、116-token 前端 |
| `phase2_v2i_probe_protocol.py` | 统一 S_absorb 协议、关联收缩训练、校准与梯度对等验证 |
| `phase2_v2i_runtime.py` | Windows Job Object、内存限制、进度检查点、原子发布 |
| `phase2_v2i_screen_cpu_audit.py` | 双臂筛选、Mixed-RF、P0、负控、四端点评估与确定性筛选规则 |
| `phase2_v2i_5seed_confirm_cpu_audit.py` | 五种子合并、16 次新增拟合计划、历史基线比较与诊断门禁 |
| `phase2_v2i_verify.py` | 无 Torch 静态验证及完整结果标量回放 |
| `tests/test_phase2_v2i_encoder.py` | 编码器、逆映射、物理前端、负控与旁路测试 |
| `tests/test_phase2_v2i_probe_and_audit.py` | 探针、梯度对等、统计、筛选规则与运行约束测试 |

**数量说明：** 任务标题写的是 9 个文件，但逐项清单实际只指定了 6 个模块和 2 个测试文件。按照严格白名单要求，实际只创建这 8 个文件，没有自行添加第 9 个。

## 2. 最终验证结果

### 静态检查

指定的 `--static-only` 命令退出码为 **0**。

```text
STATIC files=8 HYGIENE_HITS=0 SECRET_HITS=0 git_diff=empty partial=0 CPU_ONLY=2.12.1+cpu threads=4 limit=2999984128
verified torch_imported=False
```

### Job Object 内的 pytest

指定的两份测试文件最终运行结果：

```text
...................................... [100%]
38 passed in 29.97s
```

| 实测指标 | 结果 |
|---|---:|
| 退出码 | **0** |
| Passed | **38** |
| Failed / Skipped | **0 / 0** |
| PeakPagefileUsage | **850,268,160 bytes** |
| PeakWorkingSetSize | 710,041,600 bytes |
| PeakJobMemoryUsed | 850,268,160 bytes |
| Process / Job Commit Limit | 2,999,984,128 bytes |
| 峰值提交内存占限额 | 28.34% |
| Worker 实际墙钟时间 | 33.8084 s |
| `attached_suspended` | `true` |

线程和环境变量均符合指定配置，实际执行了 `CREATE_SUSPENDED → AssignProcessToJobObject → ResumeThread`。

## 3. 已实际验证的关键性质

- **编码器**：Float64 逆映射、FP32 误差门限、全暗零输出、共轭奇偶性、U(1) 旋转不变性、Q/U/R 有限性和非负性。
- **交换测试**：S3/S4 均通过 `[19,7] ↔ [7,19]` 的 Q/U/R 检查。
- **冻结前端**：真实 Stage 14B 前缀 `0:92` 逐位一致，BF16 重建一致，全屏蔽保护有效。
- **负控**：两个候选臂均通过 `power_only` C5 和 `metadata_only` timing 各 16/16 对的完整 BF16 包逐位相等检查，编码器调用为零。
- **纯文本旁路**：现有 `CausalToyHost` 哨兵上的 logits 差值为 `0.0`，缓存一致。
- **参数量**：AMP 为 `232193`，C5、Timing、Frequency 为 `232322`。
- **关联收缩**：四端点均在合成 `[4,116,2560]` 输入上通过前向、梯度及训练校准对等门限。
- **存储生命周期**：四页小型集成测试实际经过 `au.banks` 和 `ambient_rows`，关闭模拟映射并覆盖旧存储后，克隆数据仍有效，重新合成的完整包逐位一致。
- **统计逻辑**：逐父对交集、单向 BF16 损失、五种子复用、默认 S3 与 S4 非退化否决规则均通过测试。

训练紧凑源张量的固定尺寸核算为 **508,166,144 bytes**，代码中已加入尺寸断言、独立 `.clone()`、第 92 槽活动掩码，以及逐臂释放和垃圾回收。

## 4. 两项仓库实际情况说明

核对固定 HEAD 后，发现任务描述与现有仓库有两处差异，已显式处理：

1. **Mixed-RF 历史归档**实际名为 `phase2_v2f_mixed_rf_and_contracts_audit.json`。实现使用该真实文件，并通过固定 Git blob、检查点 SHA256 和历史报表结构验证其来源。
2. **Frequency 历史探针**原为单输出、232193 参数，且没有历史 ID 行。V2-I 按你的明确要求使用原生双输出、232322 参数探针，两个输出共同监督同一标量目标，保留原生频率解码的第 0 列读出。新增 ID 单独记录，不冒充历史复现。

没有引入额外任务专用头，也没有使用正反向结果合成测试预测。

## 5. Git 最终状态

- HEAD：`752cc0fb4d07cda18037d384f1cf9a86aa44be0e`
- 分支：`research/stage10-obs-to-operator-v2`
- `git diff --name-only HEAD`：**完全为空**
- `git diff --quiet HEAD`：**退出码 0**
- 排除指定保留目录后，未跟踪文件：**恰好上述 8 个**
- `research/stage11_pilot/`：未操作
- 未提交、未暂存，没有生成审计结果或 `.partial.json`。

## 6. 明确未执行的工作

严格遵守本轮授权边界，**没有启动**以下任务：

- `screen`
- `confirm5`
- 1000 页 P0 完整压力审计
- 11 × 128 页完整 Mixed-RF 审计
- 真实训练集 `[128,116,2560]` 启动对等审计
- 完整结果 JSON 的后验验证
- Fresh 数据生成或评估、Colab、Modal、Lean、GPU 任务

因此，当前通过的是**实现、静态检查与快速测试**，尚不能宣称完整 V2-I 科学实验通过，也没有产生实际 `screen_winner`。

所有审计入口仍锁定：

```json
{
  "classification": "DIAGNOSTIC_HISTORY_ONLY",
  "selected_arm": null,
  "phase3a_admitted": false,
  "gpu_spend_usd": 0.0
}
```

**本轮交付完成，保持零 GPU 开销、零既有跟踪文件修改、零长审计启动。**
