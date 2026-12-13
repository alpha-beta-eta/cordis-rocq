## C. 已引用待补核与未解决的名字

核对方法：开放全文链接都实际下载过，PDF 用 pdftotext 抽首页，核对标题与作者；DOI 用 Crossref API (`api.crossref.org/works/<DOI>`) 核对标题、作者、出处。dl.acm.org、ieeexplore 对脚本返回 403/202 (Cloudflare 或 JS 页)，所以这些出版社页面只核对到 DOI 解析跳转到正确地址，加上 Crossref 元数据；页面正文没有读到。核对日期 2026-12-13。

- **1. Goguen, Meseguer 1982.** J. A. Goguen, J. Meseguer. *Security Policies and Security Models.* Proc. 1982 IEEE Symposium on Security and Privacy, Oakland, April 1982, pp. 11–20.
  - 开放全文：<https://www.cs.purdue.edu/homes/ninghui/readings/AccessControl/goguen_meseguer_82.pdf>（Purdue 李宁辉课程阅读材料里的扫描件，首页核对无误；OCR 文字层质量差，引原文措辞时要看图像）。
  - 官方：<https://doi.org/10.1109/SP.1982.10014> → <https://ieeexplore.ieee.org/document/6234468>（Crossref 核对无误）。
  - 访问：IEEE 付费；扫描件是第三方课程页托管的，不是作者主页。

- **2. Rushby 1992.** J. Rushby. *Noninterference, Transitivity, and Channel-Control Security Policies.* Technical Report CSL-92-02, Computer Science Laboratory, SRI International, December 1992.
  - 开放全文：<https://www.csl.sri.com/~rushby/papers/csl-92-2-long.pdf>（作者主页，含形式化附录的长版本，首页核对无误）。
  - 摘要页：<https://www.csl.sri.com/~rushby/abstracts/csl-92-2>（页面说明早先版本日期标错，也缺附录，应引这份长版本）。
  - 官方：技术报告，没有 DOI。
  - 访问：开放。

- **3. Korth, Levy, Silberschatz 1990.** H. F. Korth, E. Levy, A. Silberschatz. *A Formal Approach to Recovery by Compensating Transactions.* Proc. 16th Int. Conf. on Very Large Data Bases (VLDB 1990), Brisbane, pp. 95–106. Morgan Kaufmann.
  - 开放全文：<https://www.vldb.org/conf/1990/P095.PDF>（VLDB Endowment 官方存档，扫描件，12 页全文，首页核对无误）。
  - 官方：上面这份就是官方版本。VLDB 1990 没有 DOI；dblp 记录：<https://dblp.org/rec/conf/vldb/KorthLS90>。
  - 访问：开放（全文）。

- **4. Garcia-Molina 1983.** H. Garcia-Molina. *Using Semantic Knowledge for Transaction Processing in a Distributed Database.* ACM Transactions on Database Systems 8(2):186–213, June 1983.
  - 开放全文：**未找到**。（Princeton TR-009-85 同名，但那是 Ricardo Cordon 1985 年的学位论文，不是这一篇。）
  - 官方：<https://doi.org/10.1145/319983.319985>（Crossref 核对无误；ACM DL 页面对脚本 403，没读到正文）。
  - 访问：ACM 付费；ACM DL 对 1983 年的旧文可能已经开放，未能确认。

- **5. Shambaugh, Weiss, Guha 2016.** R. Shambaugh, A. Weiss, A. Guha. *Rehearsal: A Configuration Verification Tool for Puppet.* PLDI 2016, pp. 416–430.
  - 开放全文：<https://arxiv.org/pdf/1509.05100>（arXiv v3，2016-05-17，注明是 PLDI 2016 版本，首页核对无误）。作者页：<https://khoury.northeastern.edu/home/arjunguha/main/papers/2016-rehearsal.html>（搜索结果里出现，没有单独抓取）。
  - 官方：<https://doi.org/10.1145/2908080.2908083>（Crossref 核对无误）。
  - 访问：arXiv 开放；ACM 版本的访问状态没有核实。

- **6. Kobayashi 2006.** N. Kobayashi. *A New Type System for Deadlock-Free Processes.* CONCUR 2006, LNCS 4137, pp. 233–247. Springer.
  - 开放全文：<https://www-kb.is.s.u-tokyo.ac.jp/~koba/papers/concur2006.pdf>（作者实验室镜像，首页核对无误）。搜索结果给的东北大学地址 `https://www.kb.ecei.tohoku.ac.jp/~koba/papers/concur2006.pdf` 当前返回 403，没有用。
  - 官方：<https://doi.org/10.1007/11817949_16>（Crossref 核对无误）。
  - 访问：Springer 付费；作者版开放。

- **7. Padovani 2014.** L. Padovani. *Deadlock and Lock Freedom in the Linear π-Calculus.* CSL-LICS 2014, Vienna, Article 72, 10 pp. ACM.
  - 开放全文：HAL 记录 hal-00932356（v2）。HAL API 确认这条记录的标题、作者和 PDF 文件：<https://inria.hal.science/hal-00932356>，PDF <https://inria.hal.science/hal-00932356/document>。**PDF 本身没有抓取到**：HAL 用 Anubis 防爬，curl 和 WebFetch 都被拦。都灵大学 IRIS 副本 <https://iris.unito.it/retrieve/e27ce428-bc36-2581-e053-d805fe0acbaa/lics_2014.pdf> 也返回 403，同样未确认。
  - 官方：<https://doi.org/10.1145/2603088.2603116>（Crossref 核对无误）。
  - 访问：ACM 付费；HAL 开放（元数据核对过，文件未取到）。

- **8. Stoyle, Hicks, Bierman, Sewell, Neamtiu.** *Mutatis Mutandis: Safe and Predictable Dynamic Software Updating.*
  - 会议版：POPL 2005, pp. 183–194。开放全文：<https://www.cl.cam.ac.uk/~pes20/update-popl-2005.pdf>（Sewell 主页，首页核对无误，标题与 TOPLAS 版相同）。官方：<https://doi.org/10.1145/1040305.1040321>（Crossref 核对无误；SIGPLAN Notices 40(1) 的重印版是 10.1145/1047659.1040321）。
  - 期刊版：ACM TOPLAS 29(4), Article 22, August 2007。开放全文：<https://www.cs.umd.edu/~mwh/papers/mutatis-journal.pdf>（Hicks 主页）和 <https://gavinbierman.github.io/assets/pdf/toplas2007.pdf>（Bierman 主页），两份都核对过首页。官方：<https://doi.org/10.1145/1255450.1255455>（Crossref 核对无误）。
  - 访问：ACM 付费；作者版开放。

- **9. Acto 2023.** J. T. Gu, X. Sun, W. Zhang, Y. Jiang, C. Wang, M. Vaziri, O. Legunsen, T. Xu. *Acto: Automatic End-to-End Testing for Operation Correctness of Cloud System Management.* SOSP 2023, Koblenz.
  - 开放全文：<https://www.cs.cornell.edu/~legunsen/pubs/GuETAlActoSOSP23.pdf>（合作者 Legunsen 主页，首页核对无误）。NSF PAR 副本 <https://par.nsf.gov/servlets/purl/10467388> 抓取超时，未确认。
  - 官方：<https://doi.org/10.1145/3600006.3613161>（Crossref 核对无误，作者八人）。
  - 访问：作者版开放；ACM 版是否开放获取没有核实（ACM 页面对脚本 403）。

- **10. Kivi 2024.** B. Liu, G. Lim, R. Beckett, P. B. Godfrey. *Kivi: Verification for Cluster Management.* 2024 USENIX Annual Technical Conference (ATC '24), Santa Clara, pp. 509–527.
  - 开放全文（官方 PDF）：<https://www.usenix.org/system/files/atc24-liu-bingzhe.pdf>（首页核对无误）。
  - 官方页：<https://www.usenix.org/conference/atc24/presentation/liu-bingzhe>（已抓取）。USENIX 不发 DOI。预印本：<https://arxiv.org/abs/2311.02800>（标注 draft under submission，以 ATC 版为准）。
  - 访问：开放。

- **11. Dolstra 2006.** E. Dolstra. *The Purely Functional Software Deployment Model.* PhD thesis, Utrecht University, 2006（答辩 2006-01-18；ISBN 90-393-4130-3）。
  - 开放全文：<https://edolstra.github.io/pubs/phd-thesis.pdf>（作者主页，封面核对无误）。
  - 机构库：<https://dspace.library.uu.nl/handle/1874/7540>（页面元数据核对无误；页内 PDF 链接 <https://dspace.library.uu.nl/bitstreams/e822b69f-a7dd-46b0-bf8c-b16975e7ee9a/download> 是 JS 页，脚本拿到的是 HTML 外壳，没有确认 PDF 本身）。
  - 访问：开放（学位论文，没有 DOI）。

- **12. Shen, Bazzi 2015.** 发表过，确认。J. Shen, R. A. Bazzi. *A Formal Study of Backward Compatible Dynamic Software Updates.* SEFM 2015, LNCS 9276, pp. 231–248. Springer.（会议版标题用 "of"，arXiv 版用 "on"。）
  - 开放全文（预印本）：<https://arxiv.org/abs/1503.07235>，PDF <https://arxiv.org/pdf/1503.07235>（v2，2015-09-10，首页核对无误；arXiv 元数据里没有填 journal-ref）。
  - 官方：<https://doi.org/10.1007/978-3-319-22969-0_17>（Crossref 核对无误，出处 SEFM；跳转到 Springer 页，标题一致）。
  - 访问：Springer 付费；arXiv 开放。

- **13. Darwin ADL, ESEC 1995.** J. Magee, N. Dulay, S. Eisenbach, J. Kramer. *Specifying Distributed Software Architectures.* ESEC '95, Sitges, LNCS 989, pp. 137–153. Springer.
  - 正确 DOI：**10.1007/3-540-60406-5_12** → <https://doi.org/10.1007/3-540-60406-5_12>（Crossref 和 Springer 页都核对无误）。注意：搜索结果里出现的 10.1007/BFb0015251 是另一篇（*Formulations and formalisms in software architecture*，Computer Science Today），不要混用。
  - 开放全文：未找到。
  - 访问：Springer 付费。

- **14. Hammer, Neis, Chen, Acar 2011.** 猜测正确。M. A. Hammer, G. Neis, Y. Chen, U. A. Acar. *Self-Adjusting Stack Machines.* OOPSLA 2011 (SPLASH 2011, Portland), pp. 753–772.
  - 开放全文：<https://arxiv.org/pdf/1108.3265>（arXiv 全文版，附录有证明，首页核对无误）。
  - 官方：<https://doi.org/10.1145/2048066.2048124>（Crossref 核对无误）。
  - 访问：ACM 付费；arXiv 开放。

- **15. Cardelli 1997.** L. Cardelli. *Program Fragments, Linking, and Modularization.* POPL '97, Paris, pp. 266–277；另有 DEC SRC Research Report 144 (1997-02-15)。
  - 开放全文：<https://lucacardelli.name/Papers/Linking.A4.pdf>（作者主页，首页核对无误）；SRC RR-144 扫描件：<https://ftp.mirrorservice.org/sites/www.bitsavers.org/pdf/dec/tech_reports/SRC-RR-144.pdf>（核对无误）。MSR 页：<https://www.microsoft.com/en-us/research/publication/program-fragments-linking-and-modularization/>（已抓取）。
  - 官方：<https://doi.org/10.1145/263699.263735>（Crossref 核对无误）。
  - 访问：ACM 付费；作者版开放。

- **16. 未解决的名字**（简短检索的结果）
  - **"TOSTING"**：两轮检索都没找到这个名字的 DSU 系统或论文，判断为误记，不引用。拼写和用途最接近的是 Tedsuto：L. Pina, M. Hicks. *Tedsuto: A General Framework for Testing Dynamic Software Updates.* ICST 2016。PDF：<https://www.cs.umd.edu/~mwh/papers/tedsuto.pdf>（首页核对无误）。是不是笔记里原本指的那一篇，无法判断。
  - **"Mezghani"**：没找到署名 Mezghani、用 Coq 做组件重配置形式化的工作，不引用。同一方向上能核实的 Coq 工作有：F. Boyer, O. Gruber, D. Pous. *Robust Reconfigurations of Component Assemblies.* ICSE 2013。PDF：<https://lig-membres.imag.fr/boyer/html/Documents/research/publications-web/13-ICSE-ROBUST-RECONF.pdf>（首页核对无误）。此外搜索结果里出现过 Coqcots/Pycots（Buisson 等，JSS 2016，HAL hal-01235602）和 Mefresa（GCM 的 Coq 形式化），这两项没有抓取核对。
  - **"Kube-verify"**：没找到同名文献或工具，不引用。同一方向上能核实的有 Kivi（第 10 条）和 Anvil：X. Sun et al. *Anvil: Verifying Liveness of Cluster Management Controllers.* OSDI 2024，<https://www.usenix.org/conference/osdi24/presentation/sun-xudong>（已抓取）；代码 <https://github.com/xlab-uiuc/anvil>（旧地址 xlab-uiuc/verifiable-controllers 会重定向到这里）。
