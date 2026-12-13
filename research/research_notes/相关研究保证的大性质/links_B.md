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
