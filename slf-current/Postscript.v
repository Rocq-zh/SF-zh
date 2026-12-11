(** * Postscript: 结语与展望 *)

(* ################################################################# *)
(** * 本课程范围之外 *)

(** 本课程聚焦于顺序程序的【分离逻辑|Separation Logic】基础，
    并探讨了用于计算【最弱前置条件|Weakest Precondition】的工具搭建。

    分离逻辑还有诸多方面未在本课程中涵盖，包括：

    - 用于推理并发程序的【并发分离逻辑|Concurrent Separation Logic】。
    - 使用分离逻辑的自动推理，通常针对分离逻辑的某个受限片段。
    - 面向底层程序的分离逻辑，涵盖字节层面以及以【续延传递风格|Continuation-Passing Style】
      编写的汇编风格代码。
    - 面向对象程序的分离逻辑。
    - 关于 I/O、整数溢出、浮点算术等方面的推理。 *)

(* ################################################################# *)
(** * 运用分离逻辑的工具 *)

(** 分离逻辑的思想从多个角度对编程语言领域产生了深远影响。若想全面了解分离逻辑，
    可参阅 Peter O'Hearn 发表在 CACM 上的综述论文 [2019]：
    https://dl.acm.org/doi/10.1145/3211968（请务必同时下载页面底部的
    「supplementary material」补充材料链接。）

    以下不完全列举了若干运用分离逻辑的活跃项目。

    - 「Infer」工具将分离逻辑用于【静态分析|Static Analysis】，即通过全自动程序分析
      生成潜在缺陷列表。
      https://fbinfer.com/
      https://fbinfer.com/docs/separation-logic-and-bi-abduction/

    - 「Rust」编程语言拥有支持【借用|Borrow】的类型系统，这一概念直接受分离逻辑启发。

    - 「VeriFast」工具面向 C 和 Java 程序。
      https://people.cs.kuleuven.be/~bart.jacobs/verifast 与
      https://github.com/verifast/verifast

    - 来自 VST 项目的「Verifiable C」工具面向 C 代码验证，采用基于分离逻辑的
      交互式 Rocq 证明。
      https://vst.cs.princeton.edu/
      另见《软件基础》第 5 卷。

    - 「Viper」工具基于分离逻辑的一种变体，其前端支持多种语言，后端借助 SMT 求解器
      Z3；它还支持在代码中添加用户注解以引导证明。
      https://www.pm.inf.ethz.ch/research/viper.html

    - 「Isabelle Refinement Framework」在将单子式高阶逻辑定义精化为高效指令式代码的
      过程中运用了分离逻辑。它既可用于生成经过验证的 ML 代码，也可用于生成 LLVM IR
      代码。
      https://www21.in.tum.de/~lammich/pub/itp15_sepref.pdf

    - 「CFML」工具面向 OCaml 程序的验证。CFML 初版使用的【特征公式|Characteristic Formula】
      比本卷介绍的版本略为复杂。新版 CFML 2.0 则直接运用了本课程的全部思想，尤其是
      最弱前置条件风格的 [wpgen] 函数。

    - 经过验证的编译器「CakeML」实现了与 CFML 类似的技术，并借此验证其标准库和
      运行时中的组件。

    - Iris 项目开发了若干高级逻辑，用于借助分离逻辑推理并发程序。 *)

(* ################################################################# *)
(** * 相关课程 *)

(** 以下课程均聚焦于程序推理，相信读者会感兴趣：

    - 《可验证 C》（Verifiable C），《软件基础》第 5 卷，Andrew Appel 著。
      https://softwarefoundations.cis.upenn.edu/vc-current/index.html

    - 《程序形式化推理》（Formal Reasoning About Programs），Adam Chlipala 著。
      http://adam.chlipala.net/frap/

    - Iris 教程，由 Birkedal 与 Bizjak 撰写，介绍了 Iris 并发分离逻辑的核心思想。
      https://iris-project.org/tutorial-material.html

*)

(* ################################################################# *)
(** * 致谢 *)

(** 本卷主笔作者 Arthur Charguéraud 谨向以下人士致谢：

    - Benjamin Pierce，他展示了基于 Rocq 开展教学的益处，协调了《软件基础》
      系列丛书的编写，并鼓励我撰写本卷。
    - 《软件基础》（SF）社区，协助打磨课程材料与配套工具，并助力基于本教材的
      教学取得成功。
    - François Pottier，我与他共同开发了分离逻辑的多项扩展，并借此对这一逻辑
      获得了更深入的理解。
    - Jacques-Henri Jourdan，他向我介绍了 Iris 项目中使用的多项技术，并参与了
      [mkstruct] 的定义。
    - Xavier Leroy，我与他就机械化语义进行了诸多探讨。
    - Jean-Christophe Filliâtre，就程序验证进行了诸多探讨。
    - Andrew Appel、Lars Birkedal、Adam Chlipala、Magnus Myreen、Gerwin Klein、
      Peter Lammich 与 Zhong Shao，他们热情解答了相关工作方面的问题。
    - 众多协助修正排印错误的读者。

*)

(* 2026-12-11 18:05 *)
