# 有限路径填充支配染色的阈值与最小阶

复现包 v1.0.0 已在 Zenodo 归档，版本 DOI 为 `10.5281/zenodo.24741836`。[Zenodo 归档](https://doi.org/10.5281/zenodo.24741836) · [GitHub Release](https://github.com/111jc/packing-domatic-path-threshold/releases/tag/v1.0.0)

[中文阅读稿](paper/zh.pdf) · [英文阅读稿](paper/en.pdf) · [本次运行日志](review/run.log)

阈值为 12。k 从 7 到 11 时，首次达到等号的路径阶数依次为 12、14、27、32、35。

## 复核结果与发表范围

11 组共同分划、83 个较小阶数及一个适用于全部 n ≥ 12 的 18 点窗口通过检查。排版表中 22 个词逐字符对应 JSON，手稿采用的类别从 1 编号。

此前 Brešar、Ferme 与 Hu 已证明 k ≥ 12 的障碍。本稿给出门槛以下的见证及最小阶数。原 README 的 `nge k` 和 `kge12` 是排版错误，分别读作 n ≥ k 和 k ≥ 12。 [原问题与定理 3.5](https://arxiv.org/html/2610.03477v1#S5)

仓库引用条目沿用稿内姓名梁家聪（Jiacong Liang），版本状态为作者审阅稿。[引用条目](CITATION.cff)

## 代码、原稿与证据

[模型和主定理](source/PathThreshold/Results.lean) · [语言共用见证表](source/manuscript/witness-table.tex) · [时间戳及验签入口](source/priority/README.md)

`source/` 保存核验时所用的原版工程和原稿相对路径。`paper/` 给出本次整理的阅读稿，原稿版本或本地校订号为 1.0。[文件摘要](FILES.sha256)

## 复现

需要Lean 4.19.0、Lake、Python 3.10+、OpenSSL。在整理总库根目录运行以下命令。脚本在临时目录中从源码构建，逐项核对 SHA-256 与原包清单，输出写到 `verification-run/`。

```sh
python research/verify.py path-threshold
```

单项导出包根目录的对应命令为 `python verify.py`。可用 `--lean-bin` 指定 Lean 与 Lake 的 bin 目录。[本项复核命令](checks.json)

## 引用与许可

作者为梁家聪（Jiacong Liang）。代码及 Lean 证明采用 MIT，论文和自制图表采用 CC BY 4.0，第三方材料沿用原许可。[引用信息](CITATION.cff) · [许可适用范围与全文](LICENSE)
