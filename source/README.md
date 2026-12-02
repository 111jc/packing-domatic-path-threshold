# 有限路径填充支配染色的阈值与最小阶

梁家聪（Jiacong Liang） · 作者审阅稿 v1.0 · 2026 年 12 月 2 日

中文稿与英文稿为同一篇四页研究论文。作者栏采用指定姓名。英文名按汉语拼音书写。LaTeX 源文件位于 `manuscript/`。

[中文论文](Liang-path-threshold-zh.pdf) · [英文论文](Liang-path-threshold-en.pdf) · [干净构建及内核复核日志](verification.txt) · [DigiCert 时间证据](priority/README.md)

## 结果

有限路径的填充 (k)-支配染色要求同半径发射点充分分离，且同一组类别标号能使每个类别都覆盖整条路径。使所有 (nge k) 都必须使用多于 (k) 色的最小正整数是 **12**。这是 Brešar、Ferme 与 Hu 的问题 1。原文定理 3.5 已证明所有 (kge12) 的普遍障碍。本稿补齐了门槛以下的正例，并求出下表的首次取等阶数。[问题原文](https://arxiv.org/html/2610.03477v1#S5)

| 类数 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 首次可恰用同样多种颜色的顶点数 | 1 | 2 | 3 | 5 | 8 | 10 | 12 | 14 | 27 | 32 | 35 |

论文第 2 页给出可直接验算的 11 组构造。顶点从 0 编号，论文的类别从 1 编号，JSON 和 Lean 的类别从 0 编号。半径在三者中均从 1 编号。

## 复现

在解压目录安装 `lean-toolchain` 指定的 Lean 4.19.0 与配套 Lake。Python 使用 3.10 以上版本，仅依赖标准库。执行下面一条命令即可在新建的临时目录中从头构建，打印主定理公理依赖，以全新内核环境重查证明，并复算有限搜索。正常复现使用包中证书即可。

```sh
python scripts/verify.py
```

若 Lean 未放在 PATH 中，可传入 `--bin` 指向该工具链的 bin 目录。可用 `--log verify-local.txt` 保存自己的输出。逐项手工复现所用命令如下。

```sh
lake build
lake env lean -t 0 PathThreshold.lean
lake env lean --run scripts/KernelReplay.lean
python scripts/independent.py
```

另可用配套 CaDiCaL 2.1.2 重新生成全部 84 个轨迹。传入一个新的输出目录。原始实例和 LRAT 中间文件只写在临时目录。

```sh
python scripts/make_traces.py --solver cadical --output rebuilt-traces
```

编译论文时，在 `manuscript/` 下分别对 `paper-en.tex`、`paper-zh.tex` 运行两次 XeLaTeX，或分别运行 `tectonic paper-en.tex` 和 `tectonic paper-zh.tex`。字体配置支持 Windows 中文字体及 TeX Live 的 Fandol 字体。实际编译器、字体和日期元数据可能影响重新排版所得 PDF 的字节。

## 证明与材料

| 文件或目录 | 内容 |
| --- | --- |
| `PathThreshold/Model.lean` | 原始的路径距离、半径函数、公共划分、用色可行性，以及端点饱和引理 |
| `PathThreshold/Endpoints.lean` | 双端点计数界。若 (ale k, 2a+1<n)，则 (nge k+a)，并推出 (2kle n+3) |
| `PathThreshold/Window.lean` | 任意实际解到必要条件窗口的投影，包括 12 类时对任意 (nge12) 的单个 18 位窗口 |
| `PathThreshold/Rules.lean` | 九类初始子句的逐项可靠性证明 |
| `PathThreshold/ReplayTrace.lean` 和 `certificates/` | 构造普通 Lean 证明项的程序及其输入。各项的类型由内核检查 |
| `PathThreshold/Witnesses.lean` 和 `witnesses.json` | 11 个显式半径与划分构造 |
| `PathThreshold/Results.lean` | 主结果 `first_jump`、`first_orders` 和 `twelve_obstruction` |
| `verification.txt` 和 `independent.log` | 从干净目录执行的验证记录及独立搜索输出 |
| `查新与署名.md`、`CITATION.bib`、`priority/` | 相关工作的归属、下一步候选问题、引用信息与本版本的时间证据 |

两个主定理的传递公理依赖为 `propext`、`Classical.choice` 和 `Quot.sound`。实际路径定义至最终断言的证明依赖中没有额外公理。数值复算采用候选半径分支，与构造逻辑证明时使用的 SAT 实现不同。新颖性、署名责任、公开日期及同行评议状态分别见查新与署名文件。

本次在不含项目编译缓存的临时目录重建后，从空白的 Init 与 Std 基础环境重放六个公开结论的完整数学依赖，共 57,548 项声明。84 份轨迹均以独立运行的生成程序重建并逐份比对，也用另一套 Python 搜索复算。两份最终 PDF 都逐页渲染过，PDF 中的 22 条标号序列逐条与 JSON 比对一致。完整发行包的逐文件摘要见 `SHA256SUMS.txt`，签名所绑定的科研材料摘要见 `priority/research-files.sha256`。
