# 冻结包、复现与分支交接

建议目标仓库为 `20171806011/EM-FloatFormer`，独立分支为 `research/reversible-clock-retention-v1`，分支内项目目录为 `research/reversible-clock/`。交付物是独立目录快照和文件摘要清单，适合由发布者导入分支。项目本身没有 Git 历史。本次没有提交、推送或打开 PR。

## 核对收到的包

交付消息中的 SHA-256 对应压缩文件本身。以下命令假定 GNU/Linux。用交付消息中的完整摘要与第一行输出比较。在新的目录中解包。

```bash
sha256sum reversible-clock-v1.tar.gz
unpack_dir=$(mktemp -d)
tar -xzf reversible-clock-v1.tar.gz -C "$unpack_dir"
cd "$unpack_dir/reversible-clock"
sha256sum --check MANIFEST.sha256
```

标准库检查用 `bash reproduce.sh --stdlib`。通用精确图求解的示例如下。

```bash
python3 -E -B exact/solve.py exact/unsupported.json --threshold 11/2 --clocks
```

完整复现命令如下。将以下占位路径改为本机实际路径；固定版本的准备命令见 [lean/README.md](lean/README.md)。

```bash
export MATHLIB_DIR=/path/to/mathlib4
export PATH="/path/to/lean-4.36.0/bin:$PATH"
bash reproduce.sh
```

最后一行应为 `PASS (all)`。入口会检查精确 SMT 用例并实际编译、内核重验三个 Lean 模块。归档中保留 CPU 输出与 Lean 公理列表，便于逐项比较。依赖通过独立的工具链和 mathlib 缓存提供，压缩包只含项目源文件、研究图和核验记录。

## 维护者重建归档

以下从同名项目目录 `reversible-clock/` 的上级目录执行。保留冻结版中的 `records/replay.txt` 可按字节复建原归档。若修改内容，则先用实际复现结果更新日志并记录新的摘要。在大小写敏感的 GNU/Linux 上使用 GNU tar、gzip、GNU coreutils。

```bash
(
  cd reversible-clock
  find . -type f ! -name MANIFEST.sha256 -print0 |
    LC_ALL=C sort -z | xargs -0 sha256sum > MANIFEST.sha256
  sha256sum --check MANIFEST.sha256
)
tar --format=gnu --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner \
  --mode='u+rwX,go+rX,go-w' -cf - reversible-clock | gzip -n -9 > reversible-clock-v1.tar.gz
sha256sum reversible-clock-v1.tar.gz
```

归档内清单覆盖除其自身之外的全部普通文件，归档外摘要同时覆盖清单。完整入口使用已有编译缓存实测。零缓存联网安装步骤记录供移植使用，该安装流程未在本轮另建全新系统验证。
