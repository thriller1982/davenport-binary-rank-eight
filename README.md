# 八维单零点傅里叶支撑与 Davenport 常数

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24894136.svg)](https://doi.org/10.5281/zenodo.24894136)

署名 thriller1982。已证明 $\nu(8)\ge27$，以及 $\mathsf D(C_3\oplus C_2^r)=r+8$ 对 $12\le r\le17$ 成立。$\nu(8)$ 是 27 还是 30 仍未决，因而 $r=18,19,20$ 的三个精确值仍待判定。

- 论文：[中文 PDF](paper-zh.pdf)、[英文 PDF](paper-en.pdf)。源文件为 `paper-zh.tex`、`paper-en.tex`，共同导言为 `paper-common.tex`，使用 `./build-papers.ps1` 从现有 XeLaTeX 环境编译。
- 证明与核验：[证明报告](证明报告.md)、[公开文献对比](文献核验.md)、[Lean 验收](Lean评估.md)、[反例测试日志](反例测试日志.txt)。`check.py` 使用 Python 标准库。
- 用 Lean 4.14.0 运行 `./verify.ps1 -Clean`。克隆独立仓库后，可用 `lean-toolchain` 交给 elan 选择版本，或将 Lean 4.14.0 放在 `PATH`。`Audit.lean` 列出公理依赖并检查六个具体秩。

两份论文都是 A4 四页，作者元数据为 `thriller1982`。最终八页均以 120 DPI 渲染逐页核对，所有文本边界均在页边距以内，字体均已嵌入。中文版的 XeCJK 提示本机 LaTeX 内核日期早于宏包所请求版本，最终日志没有缺字、溢出版心或引用未解析的记录。

代码采用 [MIT](LICENSE-MIT.txt)，论文及文档采用 [CC BY 4.0](LICENSE-CC-BY-4.0.md)。

## 引用

引用 v1.0.0 的代码和双语论文，请使用 Zenodo 版本 DOI [10.5281/zenodo.24894136](https://doi.org/10.5281/zenodo.24894136)。

## How to cite

**thriller1982** ([ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)). Cite the archived version via [DOI 10.5281/zenodo.24894136](https://doi.org/10.5281/zenodo.24894136) or use [CITATION.cff](CITATION.cff).
