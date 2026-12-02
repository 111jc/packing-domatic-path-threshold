# 梁家聪署名研究稿 v1.0 的时间证据

**已签发并验签。** DigiCert RFC 3161 时间戳的签发时刻为 **北京时间 2026 年 12 月 2 日 02:29:32**，即 UTC 2026 年 12 月 1 日 18:29:32。签名者为 DigiCert SHA256 RSA4096 Timestamp Responder 2026 1。凭证序列号为 `0x5B754CABD3B48C4FC1EF4CFDDED58A29`。[DigiCert 时间戳服务说明](https://knowledge.digicert.com/general-information/rfc3161-compliant-time-stamp-authority-server)

两份署名论文、LaTeX、Lean 工程、84 份轨迹和复核程序等共 117 个文件列入 `research-files.sha256`。该清单本身的 SHA-256 为 `61d1d335c01db9e7daddae9c6cce56bc5311f33986115048f4ceee3cf9cba9c6`。姓名、题名、核心定理、清单摘要和随机盐写入 `commitment.txt`。送往签发方的 `request.tsq` 只携带承诺文件的密码学摘要、协议参数和随机请求数。签发方返回的原始二进制凭证为 `response.tsr`。

验签时已将签名链连至独立的公共根证书库，又使用从该信任库提取的 DigiCert Trusted Root G4 单独验签。附带根证书的 SHA-256 指纹与 DigiCert 官网公布值相同。两个验证命令分别核对承诺文件的原始字节和带随机数的原始请求。[根证书与指纹](https://knowledge.digicert.com/general-information/digicert-trusted-root-authority-certificates) · [RFC 3161](https://www.rfc-editor.org/rfc/rfc3161)

在复现包根目录用以下命令复核证据。

```sh
python priority/check_evidence.py
```

脚本需要 Python 3.10 或更高版本及 OpenSSL。可传入 `--openssl` 指定可执行文件，或传入 `--ca-file` 指定自己信任的 CA 证书库。手动复核可使用下列命令。

```sh
openssl ts -reply -in priority/response.tsr -text
openssl ts -verify -data priority/commitment.txt -in priority/response.tsr -CAfile priority/DigiCert-Trusted-Root-G4.pem
openssl ts -verify -queryfile priority/request.tsq -in priority/response.tsr -CAfile priority/DigiCert-Trusted-Root-G4.pem
```

这条证据链说明，至迟在签发时刻，含该姓名与定理的特定版本所对应的数据已经存在。它并未验证持有人身份，也不会使论文自动公开、登记 DOI、获得同行评议或取得数学命题的独占权。作者身份与公开在先可以通过本人控制的账户、版本历史及后续同行引用进一步佐证。当前稿件处于私人审阅阶段。未来若有相似论文，须对照双方在先的实际公开内容及定理覆盖范围。[Zenodo 公开记录](https://help.zenodo.org/docs/deposit/about-records/) · [WIPO 对数学概念与表达的说明](https://www.wipo.int/en/web/copyright/protection)
