# 待读文献的链接

整理日期 2026-12-13。对应 [literature-properties.md](literature-properties.md) 之后列出的三类待找文献：A、B 组是影响下一步定理陈述、要读原文的，C 组是已引用但只核到摘要或记忆的，D 组是还没检索过的系统。每条给出开放全文链接（若有）、出版社或 DOI 链接与获取方式。链接都实际打开核对过；打不开或被拦截的在条目里注明。

**找不到开放全文、要经图书馆或出版社获取的：** Mitchell POPL 1986；Koutavas–Wand POPL 2006；Sangiorgi MSCS 1998（只有 1994 技术报告）；Baldoni 等 CCPE 2005；Gupta–Jalote–Barua TSE 1996；Léger 等 CBSE 2010；Garcia-Molina TODS 1983；Darwin（Magee 等 ESEC 1995）；Cachin–Guerraoui–Rodrigues 的教科书。Hayden 等 VSTTE 2012 没有开放的会议版，但 UMD 的扩展技术报告 CS-TR-4997 开放，且多了证明附录。

**更正：**
- Shen–Bazzi 确实发表于 SEFM 2015（LNCS 9276），题目中 "on" 改为 "of"。
- Darwin 的 DOI 是 10.1007/3-540-60406-5_12；10.1007/BFb0015251 是另一篇论文。
- Hammer 等是 *Self-Adjusting Stack Machines*（OOPSLA 2011）。
- 早先笔记里的 "TOSTING"、"Mezghani"、"Kube-verify" 都查无此物，不引用；最接近的分别是 Tedsuto（ICST 2016）、Boyer–Gruber–Pous（ICSE 2013）、Kivi 与 Anvil。

## A. 无毛刺与可替换性的后续

核对方式: 开放全文链接都下载过, 首页标题与作者对得上; DOI 都经 Crossref API 核对 (标题, 作者, 卷期页码)。ACM DL 与 IEEE Xplore 的落地页对自动抓取返回 403/挑战页, 所以 ACM/IEEE 的 DOI 只核对到 Crossref 记录与 doi.org 跳转, 没有打开落地页正文。核对日期 2026-12-13。

- **[1]** Joscha Drechsler, Ragnar Mogk, Guido Salvaneschi, Mira Mezini. *Thread-Safe Reactive Programming*. Proceedings of the ACM on Programming Languages 2(OOPSLA), Article 107, 1–30, 2018.
  - 开放全文: https://www.st.informatik.tu-darmstadt.de/preprints/PREPRINT%20Thread-Safe%20Reactive%20Programming%20Camera-Ready.pdf (TU Darmstadt 组页面上的 camera-ready 版)
  - DOI: https://doi.org/10.1145/3276477
  - 访问: 开放 (PACMPL 是开放获取期刊, CC BY 4.0)。TUprints 也收了一份 (https://tuprints.ulb.tu-darmstadt.de/handle/tuda/6395), 但该站对自动抓取有反爬, 未能核对。

- **[2]** Iulian Neamtiu, Michael Hicks, Jeffrey S. Foster, Polyvios Pratikakis. *Contextual Effects for Version-Consistent Dynamic Software Updating and Safe Concurrent Programming*. POPL 2008, 37–49 (作者页记为 37–50).
  - 开放全文: https://www.cs.umd.edu/~mwh/papers/contexteffs.pdf (作者页上的会议版)
  - 扩展版 (含证明): UMD CS-TR-4920, https://www.cs.ucr.edu/~neamtiu/pubs/ctxeffs-tr.pdf
  - DOI: https://doi.org/10.1145/1328438.1328447
  - 访问: ACM 版付费; 作者版开放。

- **[3]** Rachid Guerraoui, Michał Kapałka. *On the Correctness of Transactional Memory*. PPoPP 2008, 175–184.
  - 开放全文: https://infoscience.epfl.ch/record/114303/files/opacity-ppopp08.pdf (EPFL Infoscience)
  - DOI: https://doi.org/10.1145/1345206.1345233
  - 访问: ACM 版付费; EPFL 仓库开放。opacity 的定义出自此文。

- **[4]** John C. Mitchell. *Representation Independence and Data Abstraction*. POPL 1986, 263–276.
  - 开放全文: 未找到可核实的开放全文。
  - DOI: https://doi.org/10.1145/512644.512669
  - 访问: 付费 (ACM DL)。

- **[5]** Martín Abadi. *Protection in Programming-Language Translations*. ICALP 1998, LNCS 1443, 868–883.
  - 开放全文: DEC SRC Research Report 154 (1998-04-17), https://ftp.mirrorservice.org/sites/www.bitsavers.org/pdf/dec/tech_reports/SRC-RR-154.pdf (bitsavers 镜像)
  - DOI: https://doi.org/10.1007/BFb0055109 (Springer 页: https://link.springer.com/chapter/10.1007/BFb0055109)
  - 访问: Springer 版付费; SRC 技术报告版开放, 内容即该会议论文。

- **[6]** Marco Patrignani, Amal Ahmed, Dave Clarke. *Formal Approaches to Secure Compilation: A Survey of Fully Abstract Compilation and Related Work*. ACM Computing Surveys 51(6), Article 125, 1–36, 2019.
  - 开放全文: https://theory.stanford.edu/~mp/mp/Publications_files/a125-patrignani.pdf (作者页上的 ACM 终版排版); 加长版 https://theory.stanford.edu/~mp/mp/Publications_files/main-full.pdf
  - DOI: https://doi.org/10.1145/3280984
  - 访问: ACM 版付费; 作者页开放。注: 搜索结果里的 people.mpi-sws.org/~marcopat/... 链接已 404。

- **[7]** Carmine Abate, Roberto Blanco, Deepak Garg, Cătălin Hriţcu, Marco Patrignani, Jérémy Thibault. *Journey Beyond Full Abstraction: Exploring Robust Property Preservation for Secure Compilation*. CSF 2019, 起始页 256 (Crossref 的终止页字段有误, 未另行核对).
  - 开放全文: arXiv:1807.04603, https://arxiv.org/abs/1807.04603; 全文含附录 https://people.mpi-sws.org/~dg/papers/csf2019-full.pdf
  - DOI: https://doi.org/10.1109/CSF.2019.00025
  - 访问: IEEE 版付费; arXiv 与作者页开放。

- **[8]** Christopher M. Hayden, Stephen Magill, Michael Hicks, Nate Foster, Jeffrey S. Foster. *Specifying and Verifying the Correctness of Dynamic Software Updates*. VSTTE 2012, LNCS 7152, 278–293.
  - 开放全文: 扩展技术报告 UMD CS-TR-4997, http://drum.lib.umd.edu/bitstream/1903/12167/1/CS-TR-4997.pdf (作者页 https://www.cs.umd.edu/~mwh/papers/hayden12dsucorrect.html 链向此处)
  - DOI: https://doi.org/10.1007/978-3-642-27705-4_22
  - 访问: Springer 会议版付费; 开放的是扩展技术报告 (多了附录证明), 未找到会议版本身的开放 PDF。

- **[9]** Dominique Devriese, Lars Birkedal, Frank Piessens. *Reasoning about Object Capabilities with Logical Relations and Effect Parametricity*. IEEE EuroS&P 2016, 147–162.
  - 开放全文: https://lirias.kuleuven.be/retrieve/368761 (KU Leuven LIRIAS)
  - DOI: https://doi.org/10.1109/EuroSP.2016.22
  - 访问: IEEE 版付费; LIRIAS 开放。附带技术报告 CW690 的旧链接 (lirias .../524074/1/CW690.pdf) 已 404。

- **[10] 关联不同形状程序的证明技术**

  - **[10a]** M. C. Browne, E. M. Clarke, O. Grumberg. *Characterizing Finite Kripke Structures in Propositional Temporal Logic*. Theoretical Computer Science 59(1–2), 115–131, 1988.
    - 开放全文: https://people.irisa.fr/Nicolas.Markey/PDF/Papers/tcs59(1-2)-BCG.pdf (第三方学者主页上的扫描件)
    - DOI: https://doi.org/10.1016/0304-3975(88)90098-9
    - 访问: Elsevier 版付费; 上述扫描件可下载。CMU 1987 技术报告 (DTIC ADA188620) 抓取时 DTIC 返回 503, 未核对。

  - **[10b]** Kedar S. Namjoshi. *A Simple Characterization of Stuttering Bisimulation*. FSTTCS 1997, LNCS 1346, 284–296.
    - 开放全文: https://kedar-namjoshi.github.io/papers/Namjoshi-FSTTCS-1997.pdf (作者主页)
    - DOI: https://doi.org/10.1007/BFb0058037
    - 访问: Springer 版付费; 作者版开放。用秩函数把"匹配一段 stutter"化为"匹配单步"。

  - **[10c]** Xavier Leroy. *A Formally Verified Compiler Back-end*. Journal of Automated Reasoning 43(4), 363–446, 2009.
    - 开放全文: https://xavierleroy.org/publi/compcert-backend.pdf (作者主页); arXiv:0902.2137, https://arxiv.org/abs/0902.2137
    - DOI: https://doi.org/10.1007/s10817-009-9155-4
    - 访问: Springer 版付费; 作者版与 arXiv 开放。

  - **[10d]** Chung-Kil Hur, Derek Dreyer, Georg Neis, Viktor Vafeiadis. *The Marriage of Bisimulations and Kripke Logical Relations*. POPL 2012, 59–72.
    - 开放全文: https://www.mpi-sws.org/~viktor/papers/popl2012-rts.pdf
    - DOI: https://doi.org/10.1145/2103656.2103666
    - 访问: ACM 版付费; 作者版开放。

  - **[10e]** Vasileios Koutavas, Mitchell Wand. *Small Bisimulations for Reasoning about Higher-Order Imperative Programs*. POPL 2006, 141–152.
    - 开放全文: 未能核实。Wand 主页 (https://www.khoury.northeastern.edu/home/wand/research/semantics.html) 指向 ftp://ftp.ccs.neu.edu/pub/people/wand/papers/popl-06.pdf, 该 FTP 已连不上; scispace/typeset.io 上的副本返回 403。
    - DOI: https://doi.org/10.1145/1111037.1111050
    - 访问: 付费 (ACM DL)。

  - **[10f]** Amal Ahmed, Derek Dreyer, Andreas Rossberg. *State-Dependent Representation Independence*. POPL 2009, 340–353.
    - 开放全文: https://home.ttic.edu/~amal/papers/sdri/main.pdf (作者页)
    - DOI: https://doi.org/10.1145/1480881.1480925
    - 访问: ACM 版付费; 作者版开放。

  补充的四篇 (各一句理由):

  - **[10g]** Martín Abadi, Leslie Lamport. *The Existence of Refinement Mappings*. Theoretical Computer Science 82(2), 253–284, 1991 (会议版 LICS 1988).
    - 理由: 实现与规格状态空间形状不同时, 靠加历史变量和预言变量总能造出 refinement mapping; 这是"不同形状的程序之间建映射"的经典完备性结果。
    - 开放全文: https://ilyasergey.net/CS6213/_static/04-refinement/mappings.pdf (课程页上的 SRC 版副本, 非作者自存)
    - DOI: https://doi.org/10.1016/0304-3975(91)90224-P
    - 访问: Elsevier 版付费; 课程副本可下载。

  - **[10h]** Nancy Lynch, Frits Vaandrager. *Forward and Backward Simulations, Part I: Untimed Systems*. Information and Computation 121(2), 214–233, 1995.
    - 理由: 系统整理前向/后向模拟及历史、预言关系, 并给出各自的可靠性与完备性; 选哪种模拟去证"新旧版本等价"时的参考。
    - 开放全文: https://pure.uva.nl/ws/files/977588/1153_12073y.pdf (UvA DARE 仓库, 记录页 https://dare.uva.nl/id/88895f5a-e3b8-40b0-8c06-d9c1c7871db1)
    - DOI: https://doi.org/10.1006/inco.1995.1134
    - 访问: 开放 (UvA 仓库)。

  - **[10i]** Davide Sangiorgi. *On the Bisimulation Proof Method*. Mathematical Structures in Computer Science 8(5), 447–479, 1998.
    - 理由: up-to 技术 (up to context, up to 等价等) 的一般理论, "bisimulation up to renaming" 这类简化手法的可靠性由它保证。
    - 开放全文: 期刊版未找到开放全文; 前身技术报告 ECS-LFCS-94-299 (1994) 在 https://www.lfcs.inf.ed.ac.uk/reports/94/ECS-LFCS-94-299 (PostScript: https://www.lfcs.inf.ed.ac.uk/reports/94/ECS-LFCS-94-299/ECS-LFCS-94-299.ps)
    - DOI: https://doi.org/10.1017/S0960129598002527
    - 访问: 期刊版付费; 技术报告开放 (与期刊版有出入)。

  - **[10j]** Eijiro Sumii, Benjamin C. Pierce. *A Bisimulation for Type Abstraction and Recursion*. POPL 2005, 63–74 (期刊版 JACM 54(5), 2007).
    - 理由: 环境双模拟的起点, 用来证明两个内部表示不同的模块在抽象类型下上下文等价; Koutavas–Wand 与后来的工作都从它出发。
    - 开放全文: https://www.kb.ecei.tohoku.ac.jp/~sumii/pub/infohide5.pdf (作者页, 为 JACM 期刊版)
    - DOI: https://doi.org/10.1145/1040305.1040311 (POPL 版); JACM 版 https://doi.org/10.1145/1284320.1284325
    - 访问: ACM 版付费; 作者页上的期刊版开放。

## B. 事件投递、跨重载状态、批次原子与权威

核对日期 2026-12-13。每个链接都实际取过；"已核"表示取回的页面或 PDF 首页与题目、作者对得上。DOI 的元数据经 Crossref API 核对。

- **[1] Cachin, Guerraoui, Rodrigues 2011.** Christian Cachin, Rachid Guerraoui, Luís Rodrigues. *Introduction to Reliable and Secure Distributed Programming*, 2nd ed. Springer, Berlin/Heidelberg, 2011. ISBN 978-3-642-15259-7（精装）。
  - 开放全文：无。作者维护的配套网站 <http://www.distributedprogramming.net/>（已核，有勘误与讲义，不含全书）。
  - 官方：<https://doi.org/10.1007/978-3-642-15260-3>（已核，跳到 Springer 图书页）。
  - 访问：书，付费。（perfect links 与 reliable broadcast 定义所在章节没有对着全书核过，引用时请自查。）

- **[2] Hadzilacos, Toueg 1994.** Vassos Hadzilacos, Sam Toueg. *A Modular Approach to Fault-Tolerant Broadcasts and Related Problems*. Technical Report TR94-1425, Dept. of Computer Science, Cornell University, May 1994.
  - 开放全文：Cornell eCommons 条目 <https://hdl.handle.net/1813/6207>（已核）；PDF 直链 <https://ecommons.cornell.edu/server/api/core/bitstreams/5c4f64e7-53d3-4098-a28b-341974cb86b2/content>（已核，扫描版 PDF，86 页，无文字层，可读但不可检索）。
  - 官方：技术报告，没有 DOI；eCommons handle 就是官方存档。
  - 访问：开放。

- **[3] Eugster et al. 2003.** Patrick Th. Eugster, Pascal A. Felber, Rachid Guerraoui, Anne-Marie Kermarrec. The Many Faces of Publish/Subscribe. *ACM Computing Surveys* 35(2):114–131, June 2003.
  - 开放全文：Princeton 课程页上的预印本 <https://www.cs.princeton.edu/courses/archive/spr17/cos598D/PublishSubscribe03.pdf>（已核；页眉是 "ACM Journal Name, March 2003"，属于定稿前版本，页码与正式版不同）。EPFL Infoscience 有存档 <https://infoscience.epfl.ch/record/165428>，但有人机验证，没能取到内容，**未核**。
  - 官方：<https://doi.org/10.1145/857076.857078>（Crossref 元数据已核；ACM DL 页面对脚本返回 Cloudflare 验证）。
  - 访问：ACM 正式版付费；预印本开放。

- **[4] Baldoni et al. 2005.** Roberto Baldoni, Roberto Beraldi, Sara Tucci Piergiovanni, Antonino Virgillito. On the Modelling of Publish/Subscribe Communication Systems. *Concurrency and Computation: Practice and Experience* 17(12):1471–1495, 2005.
  - 开放全文：**未找到可核的开放版本**。OpenAlex 标为 closed；Sapienza IRIS 条目文件受限；typeset.io/scispace 上的副本返回 403，**未核**。
  - 官方：<https://doi.org/10.1002/cpe.879>（Crossref 元数据已核；Wiley 页面对脚本返回 Cloudflare 验证）。
  - 访问：付费。

- **[5] Erlang/OTP Reference Manual：Processes → Signals → Delivery of Signals.** Ericsson AB, *Erlang/OTP System Documentation*, Reference Manual, "Processes" 一章，"Signals" 一节下的 "Delivery of Signals"（锚点 `#signal-delivery`）。原文："The only signal ordering guarantee given is the following: if an entity sends multiple signals to the same destination entity, the order is preserved ... `S1` is guaranteed not to arrive after `S2`. Note that `S1` may or may not have been lost."
  - 开放全文（文档源文件）：<https://github.com/erlang/otp/blob/master/system/doc/reference_manual/ref_man_processes.md>（已核，取的是 master 分支，第 495–512 行）。
  - 官方渲染页：<https://www.erlang.org/doc/system/ref_man_processes.html#signal-delivery>。**未核**：erlang.org 在本机 TLS 握手失败，WebFetch 报证书不匹配；URL 取自搜索结果和源文件里的交叉引用。
  - 访问：开放。旧版（OTP 17/18）同一保证写在 ERTS 的 "Communication in Erlang" 页里，搜索结果给出 <https://www.erlang.org/docs/18/apps/erts/communication.html>，同样**未核**。

- **[6] Gupta, Jalote, Barua 1996.** Deepak Gupta, Pankaj Jalote, Gautam Barua. A Formal Framework for On-line Software Version Change. *IEEE Transactions on Software Engineering* 22(2):120–131, Feb. 1996.
  - 开放全文：**未找到**（OpenAlex 标为 closed，搜索也没有作者自存的副本）。
  - 官方：<https://doi.org/10.1109/32.485222>（Crossref 元数据已核；跳到 IEEE Xplore document 485222）。
  - 访问：付费。

- **[7] Giuffrida et al. 2013.** Cristiano Giuffrida, Călin Iorgulescu, Anton Kuijsten, Andrew S. Tanenbaum. Back to the Future: Fault-tolerant Live Update with Time-traveling State Transfer. *27th Large Installation System Administration Conference (LISA '13)*, USENIX, pp. 89–104, Washington D.C., Nov. 2013.（Best Student Paper）
  - 开放全文：VUSec 组的 PDF <https://download.vusec.net/papers/lisa-2013.pdf>（已核，论文全文）。
  - 官方：USENIX 论文页 <https://www.usenix.org/conference/lisa13/technical-sessions/papers/giuffrida>（已核，跳到 presentation/giuffrida，页上有论文 PDF 和演讲）。USENIX 论文没有 DOI。
  - 访问：开放（USENIX open access）。

- **[8] Hayden et al. 2011.** Christopher M. Hayden, Edward K. Smith, Michael Hicks, Jeffrey S. Foster. State Transfer for Clear and Efficient Runtime Updates. *Workshop on Hot Topics in Software Upgrades (HotSWUp)*, pp. 179–184, April 2011（与 ICDE 2011 同址，收在 IEEE ICDE Workshops 论文集）。注：作者主页的条目写作 "...Runtime **Upgrades**"，PDF 首页写作 "...Runtime **Updates**"。
  - 开放全文：<https://www.cs.umd.edu/~mwh/papers/dsuxfer.pdf>（已核，PDF 首页题目、作者对上）；主页条目 <https://www.cs.umd.edu/~mwh/papers/hayden2011xfer.html>（已核）。
  - 官方：IEEE 版本的 DOI **未核**，没有找到可靠来源，这里不给。
  - 访问：作者版开放。

- **[9] Hayden et al. 2012.** Christopher M. Hayden, Edward K. Smith, Michail Denchev, Michael Hicks, Jeffrey S. Foster. Kitsune: Efficient, General-purpose Dynamic Software Updating for C. *OOPSLA 2012*, pp. 249–264.
  - 开放全文：<https://www.cs.umd.edu/~mwh/papers/kitsune.pdf>（已核）；主页条目 <https://www.cs.umd.edu/~mwh/papers/hayden12kitsune.html>（已核）。另有扩展的期刊版（ACM TOPLAS 36(4), 2014）<https://www.cs.umd.edu/~mwh/papers/kitsune-journal.pdf>（只出现在搜索结果里，未取）。
  - 官方：<https://doi.org/10.1145/2384616.2384635>（Crossref 元数据已核）。
  - 访问：ACM 付费；作者版开放。

- **[10] Pina, Veiga, Hicks 2014.** Luís Pina, Luís Veiga, Michael Hicks. Rubah: DSU for Java on a Stock JVM. *OOPSLA 2014*, pp. 103–119.
  - 开放全文：NOVA/FCT 的 Synergy-VM 项目页上的终版 <https://sites.fct.unl.pt/sites/default/files/synergy-vm/files/2014-oopsla-pina-core-a.pdf>（已核，带 artifact 徽章）；Veiga 主页上的录用版 <https://www.dpss.inesc-id.pt/~lveiga/papers/oopsla-2014-rubah-pina-accepted.pdf>（已核）。注意 `cs.umd.edu/~mwh/papers/rubah.pdf` 是另一篇较早的稿子，不是这篇。
  - 官方：<https://doi.org/10.1145/2660193.2660220>（Crossref 元数据已核）。
  - 访问：ACM 付费；作者版开放。

- **[11] Léger, Ledoux, Coupaye 2010.** Marc Léger, Thomas Ledoux, Thierry Coupaye. Reliable Dynamic Reconfigurations in a Reflective Component Model. *CBSE 2010*, LNCS 6092, pp. 74–92, Springer, 2010.
  - 开放全文：**未找到**。HAL 条目 <https://hal.science/hal-00474798>，HAL API 确认存在，但 `openAccess=false`，只有元数据没有全文文件（HAL 网页本身有反爬验证，没能直接打开）。
  - 官方：<https://doi.org/10.1007/978-3-642-13238-4_5>（已核，Springer 章节页）。
  - 访问：付费。

- **[12] Sewell et al. 2011.** Thomas Sewell, Simon Winwood, Peter Gammie, Toby Murray, June Andronick, Gerwin Klein. seL4 Enforces Integrity. *Interactive Theorem Proving (ITP 2011)*, LNCS 6898, pp. 325–340, Springer, 2011.
  - 开放全文：Trustworthy Systems 存档 <https://www.trustworthy.systems/publications/nicta_full_text/4709.pdf>（已核，首页题目、作者对上）；seL4 官网副本 <https://www.sel4.systems/Research/pdfs/sel4-enforces-integrity.pdf>（已核，内容与参考文献对上）。
  - 官方：<https://doi.org/10.1007/978-3-642-22863-6_24>（已核，Springer 章节页）。
  - 访问：Springer 付费；作者版开放。

- **[13] Murray et al. 2013.** Toby Murray, Daniel Matichuk, Matthew Brassil, Peter Gammie, Timothy Bourke, Sean Seefried, Corey Lewis, Xin Gao, Gerwin Klein. seL4: from General Purpose to a Proof of Information Flow Enforcement. *IEEE Symposium on Security and Privacy (S&P 2013)*, pp. 415–429.
  - 开放全文：<https://sel4.systems/Research/pdfs/sel4-from-general-purpose-to-proof-information-flow-enforcement.pdf>（已核）。
  - 官方：<https://doi.org/10.1109/SP.2013.35>（Crossref 元数据已核；跳到 IEEE Xplore document 6547124）。
  - 访问：IEEE 付费；作者版开放。

- **[14] Gomes et al. 2017.** Victor B. F. Gomes, Martin Kleppmann, Dominic P. Mulligan, Alastair R. Beresford. Verifying Strong Eventual Consistency in Distributed Systems. *Proc. ACM Program. Lang.* 1(OOPSLA), Article 109, 2017.
  - 开放全文：arXiv:1707.01747 <https://arxiv.org/abs/1707.01747>（已核，v3）；作者版 PDF <https://www.cl.cam.ac.uk/~arb33/papers/GomesEtAl-VerifyingSEC-OOPSLA2017.pdf>（已核）。
  - 官方：<https://doi.org/10.1145/3133933>（Crossref 元数据已核）。
  - 访问：开放（PACMPL 是开放获取期刊）。

- **[15] Miller 2006.** Mark Samuel Miller. *Robust Composition: Towards a Unified Approach to Access Control and Concurrency Control*. PhD dissertation, Johns Hopkins University, Baltimore, May 2006.
  - 开放全文：作者站点 <http://www.erights.org/talks/thesis/markm-thesis.pdf>（已核，PDF 首页对上）；Agoric 副本 <https://papers.agoric.com/assets/pdf/papers/robust-composition.pdf>（已核）。注意 `http://www.erights.org/talks/thesis/index.html` 现在返回 404。
  - 官方：博士论文，没有找到 DOI 或 JHU 机构库链接。
  - 访问：开放。按 PDF 目录：defensive consistency 在 §5.6（p. 32）；caretaker 在 §9.3 "Selective Revocation: Redell's Caretaker Pattern"（p. 68）；另见 §11.5.3 "Implications for Revocation"、第 19 章 "Delivering Messages in E-ORDER"。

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

## D. 尚未检索的系统

访问记号: [已抓取] 本次用 WebFetch/curl 打开过, 内容与条目相符; [仅搜索] 搜索结果确认存在, 但抓取被拒 (403/机器人拦截), 未能亲自打开; [源码] 线上页面对抓取返回 404, 改从官方 GitHub 源文件确认内容.

- **1. Swift 6 数据竞争安全**: 编译期静态排除数据竞争 (Swift 6 语言模式); SE-0414 用"区域"让非 Sendable 值在能证明调用方之后不再使用时跨隔离边界传递.
  - SE-0414 Region based Isolation (Implemented, Swift 6.0): https://github.com/swiftlang/swift-evolution/blob/main/proposals/0414-region-based-isolation.md [已抓取]
  - SE-0337 Incremental migration to concurrency checking (Swift 5.6): https://github.com/swiftlang/swift-evolution/blob/main/proposals/0337-support-incremental-migration-to-concurrency-checking.md [已抓取]
  - SE-0412 Strict concurrency for global variables: https://github.com/swiftlang/swift-evolution/blob/main/proposals/0412-strict-concurrency-for-global-variables.md [已抓取]
  - 迁移指南 "Data Race Safety" 源文件 (原文: "The Swift 6 language mode eliminates these problems by preventing data races at compile time"): https://github.com/swiftlang/swift-migration-guide/blob/main/Guide.docc/DataRaceSafety.md [已抓取]
  - 同页的 swift.org 渲染版: https://www.swift.org/migration/documentation/swift-6-concurrency-migration-guide/dataracesafety/ (能打开, 但为 JS 渲染, 抓取只得到标题 "Documentation"; 内容以上面 GitHub 源文件为准)

- **2. Jane Street Incremental**: OCaml 自调整计算库; `stabilize` 让所有"必要"节点取得正确值, 不算不必要节点; 节点的 cutoff 决定变化是否向上传播 (默认 phys_equal, 可用 `set_cutoff` 自定义).
  - 博客 "Introducing Incremental" (Yaron Minsky, 2015-07-18), 讲 stabilize, 不讲 cutoff: https://blog.janestreet.com/introducing-incremental/ [已抓取]
  - 接口文档 (stabilize 与 cutoff 的语义写在注释里, 是最直接的"保证"出处): https://github.com/janestreet/incremental/blob/master/src/incremental_intf.ml [已抓取]

- **3. Svelte 5 runes / SolidJS 响应式**:
  - Svelte `$effect`: 挂载后运行, 状态变化后在微任务中重跑, 同一时刻的多次修改合并为一次重跑; 返回的 teardown 在重跑前与销毁时执行: https://svelte.dev/docs/svelte/$effect [已抓取]
  - Svelte `$derived`: push-pull, 状态变化时标脏、下次读取时重算; 新值与旧值引用相同则跳过下游更新: https://svelte.dev/docs/svelte/$derived [已抓取]
  - Svelte "What are runes?": https://svelte.dev/docs/svelte/what-are-runes [已抓取]
  - Solid `batch` (下游计算推迟到批结束; 批内读过时的 memo 会按需先更新; async 只批到第一个 await): https://docs.solidjs.com/reference/reactive-utilities/batch [源码: https://github.com/solidjs/solid-docs/blob/main/src/routes/reference/reactive-utilities/batch.mdx]
  - Solid `onCleanup` (在当前响应式作用域被销毁或刷新时运行): https://docs.solidjs.com/reference/lifecycle/on-cleanup [源码: src/routes/reference/lifecycle/on-cleanup.mdx]
  - Solid "Fine-grained reactivity" (同步追踪): https://docs.solidjs.com/advanced-concepts/fine-grained-reactivity [源码: src/routes/(1)advanced-concepts/(0)fine-grained-reactivity.mdx]
  - Solid "Effects" 概念页: https://docs.solidjs.com/concepts/effects [源码路径 src/routes/(0)concepts/(3)effects.mdx 存在, 内容未细读]
  - 注: docs.solidjs.com 各页对 WebFetch 返回 404 (疑为站点对抓取的处理), URL 来自搜索结果与 GitHub 源码目录, 内容以源码为准. 两家文档都没有明说 "glitch-free" 一词; Solid 文档另有 v2 版本 (docs.solidjs.com/v2/...), 语义有变 (effect 分 compute/apply 两段), 引用时注明版本.

- **4. kpatch / kGraft / Linux livepatch 一致性模型**:
  - Linux livepatch 文档, "Consistency model" 一节: 按任务 (per-task) 切换, 是 kGraft 的按任务一致性与 kpatch 的栈检查的混合; 判定安全点靠睡眠任务栈检查、返回用户态时切换、idle 循环: https://docs.kernel.org/livepatch/livepatch.html [已抓取]
  - kpatch 仓库 README (函数粒度替换; 现在生成的是走内核 livepatch 的模块; 动态数据语义是否安全"由用户判断"): https://github.com/dynup/kpatch [已抓取]
  - kpatch Patch Author Guide ("kpatch provides some guarantees, but it does not guarantee that all patches are safe to apply"): https://github.com/dynup/kpatch/blob/master/doc/patch-author-guide.md [已抓取]
  - kGraft 没找到正式论文, 只有幻灯片: V. Pavlík, "kGraft: Live patching of the Linux kernel" (LF 活动, 2014): https://events.static.linuxfound.org/sites/events/files/slides/kGraft.pdf [已抓取]; Kosina, Mládek, Pavlík, Slaby, Kernel Recipes 2014 (Paris, 2014-09-25): https://archives.kernel-recipes.org/wp-content/uploads/2025/01/kr2014-kgraft-140928040426-phpapp02.pdf [已抓取]
  - SUSE SLES 12 kGraft 文档: https://documentation.suse.com/sles-12/html/SLES-all/cha-kgraft.html 会 301 到 SLES 12 SP5 版, 未继续打开 [未确认内容]

- **5. eBPF 程序替换**:
  - 内核 eBPF syscall 文档 (由 uapi bpf.h 生成), `BPF_LINK_UPDATE`: "Update the eBPF program in the specified link_fd to new_prog_fd": https://docs.kernel.org/userspace-api/ebpf/syscall.html [已抓取]. 该页未写 `BPF_F_REPLACE`/`old_prog_fd` 的比较交换语义; 这一语义见 Nakryiko 引入 bpf_link 程序替换的补丁 (libbpf 的 `bpf_link_update()` 是 cmpxchg 式, 指定期望的旧程序): SUSE 内核源码镜像中的补丁 https://code.opensuse.org/kernel/kernel-source/blob/0b62bdb4751d0cd6898a3176acfedaa5d21e9d3a/f/patches.suse/bpf-Implement-bpf_prog-replacement-for-an-active-bpf.patch [仅搜索]
  - freplace (`BPF_PROG_TYPE_EXT`, v5.6): 替换已加载 BPF 程序里的全局函数, 验证器按类型单独检查每个全局函数, 类型相同即可安全替换; 经 BPF link 挂接; 只允许一层: https://docs.ebpf.io/linux/program-type/BPF_PROG_TYPE_EXT/ [已抓取] (社区文档 docs.ebpf.io, 非 kernel.org; kernel.org 上没找到 freplace 专页)
  - libbpf `bpf_link_update`: https://docs.ebpf.io/ebpf-library/libbpf/userspace/bpf_link_update/ [已抓取; 页面未写 BPF_F_REPLACE]

- **6. OSTree / openSUSE transactional-update**:
  - OSTree "Atomic Upgrades": "If the system crashes or you pull the power, you will have either the old system, or the new one": https://ostreedev.github.io/ostree/atomic-upgrades/ [已抓取]; 首页 https://ostreedev.github.io/ostree/ [已抓取]
  - transactional-update 仓库 README: "Either fully applied, or not applied at all", "Update does not influence the running system", 可回滚: https://github.com/openSUSE/transactional-update [已抓取]
  - SUSE SLES 15 SP5 管理指南 "Transactional updates": "Transactional updates are atomic (all updates are applied only if all updates succeed)": https://documentation.suse.com/en-us/sles/15-SP5/html/SLES-all/cha-transactional-updates.html [已抓取]
  - openSUSE Kubic 的 Transactional Update Guide: https://kubic.opensuse.org/documentation/transactional-update-guide/transactional-update.html [已抓取, 但只是目录页, 未写保证]
  - openSUSE wiki "Packaging for transactional-updates" (讲先更新快照、无错才切换): https://en.opensuse.org/openSUSE:Packaging_for_transactional-updates [仅搜索; en.opensuse.org 的 openSUSE:Transactional_updates 页抓取得 403]

- **7. OPAM 求解器 / CUDF**:
  - P. Abate, R. Di Cosmo, R. Treinen, S. Zacchiroli, "A modular package manager architecture", Information and Software Technology 55(2):459–474, 2013. DOI 10.1016/j.infsof.2012.09.002: https://doi.org/10.1016/j.infsof.2012.09.002 [已抓取: 跳转到 Elsevier linkinghub, 正文付费]
  - 作者自存 PDF (已核对标题与作者): https://upsilon.cc/zack/research/publications/infsof2012-mpm.pdf [已抓取]; Di Cosmo 的出版物页: https://www.dicosmo.org/Publications/MPM2012ITS.html [已抓取]
  - opam "External solvers" (opam 是该文架构的实例; 前后端以 CUDF 交换; 2.0 起内置由 mccs 派生的求解器): https://opam.ocaml.org/doc/External_solvers.html [已抓取]

- **8. PubGrub**:
  - N. Weizenbaum, "PubGrub: Next-Generation Version Solving" (Medium, 2018-04-02): https://nex3.medium.com/pubgrub-next-generation-version-solving-2fb6470504f [仅搜索: Medium 对抓取返回 403]
  - Dart pub 的算法文档 solver.md (失败时由根 incompatibility 的推导图给出解释; 没有明说完备性): https://github.com/dart-lang/pub/blob/master/doc/solver.md [已抓取]
  - pubgrub-rs 指南 (pubgrub crate README 指向的官方 guide): https://pubgrub-rs-guide.pages.dev/ [已抓取]; 仓库: https://github.com/pubgrub-rs/pubgrub [已抓取]

- **9. CFEngine / 承诺理论 (promise theory)**:
  - M. Burgess, "An Approach to Understanding Policy Based on Autonomy and Voluntary Cooperation", DSOM 2005, LNCS 3775, pp. 97–108. DOI 10.1007/11568285_9: https://link.springer.com/chapter/10.1007/11568285_9 (章节页跳转到 Springer 登录) ; PDF https://link.springer.com/content/pdf/10.1007/11568285_9.pdf [已抓取, 可直接下载, 已核对标题与摘要]
  - J. A. Bergstra, M. Burgess, *Promise Theory: Principles and Applications* (χtAxis, 2014; 第二版 2019), 作者网站免费 PDF: https://markburgess.org/BookOfPromises.pdf [已抓取]; 书介绍页: https://markburgess.org/promises.html [已抓取]

- **10. CRDT 的撤销**: W. Yu, V. Elvinger, C.-L. Ignat, "A Generic Undo Support for State-Based CRDTs", OPODIS 2019, LIPIcs 153, 14:1–14:17. DOI 10.4230/LIPIcs.OPODIS.2019.14 (开放获取, CC-BY 3.0).
  - https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.OPODIS.2019.14 [已抓取]
  - PDF: https://drops.dagstuhl.de/storage/00lipics/lipics-vol153-opodis2019/LIPIcs.OPODIS.2019.14/LIPIcs.OPODIS.2019.14.pdf [已抓取]

- **11. Firefox WebExtensions 后台脚本 / Extism**:
  - MDN "Background scripts": 非持久后台脚本 (event page) 按需加载, 空闲几秒后卸载; 全局变量不可依赖, 状态要存 `storage.session`/`storage.local`; 监听器须在顶层同步注册; 崩溃时 `runtime.onSuspend` 不一定触发: https://developer.mozilla.org/en-US/docs/Mozilla/Add-ons/WebExtensions/Background_scripts [已抓取]
  - Extism "Plug-in System" (只有一般性的沙箱说法, 无形式保证): https://extism.org/docs/concepts/plug-in-system [已抓取]

- **12. WebAssembly Component Model**:
  - 官方仓库 Explainer, "Factoring out shared code" 一节: "the Component Model supports both shared-nothing (component) linking and shared-everything (module) linking"; "Component linking" 一节: 调用在调用方与被调方内存之间复制参数与结果: https://github.com/WebAssembly/component-model/blob/main/design/mvp/Explainer.md [已抓取]
  - 高层目标 Goals.md, Goal 3 "fine-grained sandboxing" (每个组件封装自己的内存与表): https://github.com/WebAssembly/component-model/blob/main/design/high-level/Goals.md [已抓取]
  - Bytecode Alliance 的组件模型书 "Why the Component Model?" ("a component may not export a memory"): https://component-model.bytecodealliance.org/design/why-component-model.html [已抓取]

- **13. Rust coherence 的形式化**:
  - Chalk book "Coherence" (orphan 检查与 overlap 检查写成逻辑规则, 用 `compatible` 模态处理上下游将来可能加的 impl; 页面自注"未核实"): https://rust-lang.github.io/chalk/book/clauses/coherence.html [已抓取]
  - rustc-dev-guide "Coherence" (overlap check 与 orphan check): https://rustc-dev-guide.rust-lang.org/coherence.html [已抓取]
  - 学术形式化: J. Milewski, "Formalizing Rust traits", UBC 硕士论文, 2015 (MiniRust 模型, 把 coherence 规则改编进模型并论证在库扩展下重载仍唯一确定): https://open.library.ubc.ca/collections/24/items/1.0220521 [仅搜索: UBC 站点拦截自动访问]
  - a-mir-formality (rust-lang 的 MIR 与类型/trait 系统可执行模型, 生成的测试页含 coherence/orphan 用例, 不是书面证明): https://github.com/rust-lang/a-mir-formality [已抓取; README 未提 coherence]
  - 相关但不是 Rust 形式化: D. Racordon, E. Flesselle, C. N. Pham, "On the State of Coherence in the Land of Type Classes", Programming 10(1), 2025 (Swift/Rust/Scala/Haskell 比较): https://arxiv.org/abs/2502.20546 [已抓取]
  - 没找到同行评审的、专门证明 Rust orphan 规则的论文.

- **14. BIP 构造正确性**:
  - A. Basu, S. Bensalem, M. Bozga, J. Combaz, M. Jaber, T.-H. Nguyen, J. Sifakis, "Rigorous Component-Based System Design Using the BIP Framework", IEEE Software 28(3):41–48, 2011. DOI 10.1109/MS.2011.27 (DOI 未直接打开). EPFL 自存 PDF: https://infoscience.epfl.ch/record/170496/files/ieee-software.pdf?version=1 [已抓取, 已核对标题与作者]; HAL: https://hal.univ-grenoble-alpes.fr/hal-00722395 [仅搜索: 机器人拦截]
  - G. Gössler, J. Sifakis, "Composition for Component-Based Modeling", Science of Computer Programming, 2005 (以交互与优先级组合, "flexible composition" 保持无死锁, 支持构造正确): https://infoscience.epfl.ch/record/185043/files/SCICO.pdf?version=1 [已抓取; 期刊卷期与 DOI 未核]
  - S. Bliudze, J. Sifakis, "A Notion of Glue Expressiveness for Component-Based Systems", CONCUR 2008 (glue 算子保持行为等价; BIP 的 glue 与 SOS 可定义 glue 强表达力相同): https://verimag.univ-grenoble-alpes.fr/PEOPLE/Joseph.Sifakis/express-concur08-final.pdf [已抓取]
  - S. Bliudze, J. Sifakis, "The Algebra of Connectors — Structuring Interaction in BIP" (EMSOFT 2007; 期刊版 IEEE Trans. Computers 2008): https://verimag.univ-grenoble-alpes.fr/PEOPLE/Joseph.Sifakis/connalg.pdf [已抓取, 为 EMSOFT 版式]
  - 注: Baranov & Bliudze 2016 指出"BIP 具有通用 glue 的表达力"一说依据的命题有误 (arXiv 1608.03125) [仅搜索]

- **15. Chrome 扩展权限模型的形式化**: 没找到对 Chrome 权限 (manifest permissions) 本身做模型检验的工作; 最接近的是对扩展特权分离架构的形式化:
  - S. Calzavara, M. Bugliesi, S. Crafa, E. Steffinlongo, "Fine-grained Detection of Privilege Escalation Attacks on Browser Extensions", ESOP 2015 (类 JS 形式语言 + flow logic, 证明可靠性, 原型分析器 CHEN 针对 Chrome 扩展): https://www.dais.unive.it/~calzavara/papers/esop15.pdf [已抓取, 已核对标题与作者]
  - A. Guha, M. Fredrikson, B. Livshits, N. Swamy, "Verified Security for Browser Extensions", IEEE S&P (Oakland) 2011 (IBEX: 扩展策略的形式语义与静态验证; 调查发现大量 Chrome 扩展权限过度): https://www.microsoft.com/en-us/research/?p=160969 [已抓取]; 作者 PDF https://people.cs.umass.edu/~arjun/main/papers/guha-oakland2011.pdf [抓取返回 404, 链接失效]
