(** * Postscript: 后记 *)

(** 恭喜：我们读到了结尾！ *)

(* ################################################################# *)
(** * 回顾 *)

(** 我们已经覆盖了大量内容。快速回顾一下从【《逻辑基础》】起
    走过的整条脉络……

   - 【函数式编程|Functional Programming】：
          - 「声明式」编程风格（在不可变数据结构上递归，
            而非在可变数组或指针结构上循环）
          - 高阶函数
          - 多态 *)

(**
     - 【逻辑|Logic】，软件工程的数学基础：

               逻辑                        微积分
        --------------------   ~   ----------------------------
        软件工程       机械/土木工程

          - 归纳定义的集合与关系
          - 归纳证明
          - 证明对象 *)

(**
     - 【Rocq】，工业级证明助手
          - 函数式核心语言
          - 核心策略
          - 自动化
*)

(**
     - 编程语言的基础

            - 记法与定义技术，用于精确刻画
                 - 【抽象语法|Abstract Syntax】
                 - 【操作语义|Operational Semantics】
                     - 大步风格
                     - 小步风格
                 - 类型系统

            - 程序等价

            - 霍尔逻辑

            - 类型系统的基本元理论

               - 可进性与保型性

            - 子类型理论
*)

(* ################################################################# *)
(** * 环顾四周 *)

(** 这些核心主题有大规模应用，随处可见。
    既在进行中的研究项目里，也在现实世界的软件系统中。
    下面给出几个近期示例，涉及对真实软硬件系统的
    【形式化|Formalized】机器检查验证，
    让人了解当今的研究与实践…… *)

(* ----------------------------------------------------------------- *)
(** *** CompCert

    _CompCert_ 是一个针对几乎整个 ISO C90 / ANSI C 语言的
    完全验证的优化编译器，为 x86、ARM 和 PowerPC 处理器生成代码。
    CompCert 的全部代码用 Gallina 编写，并利用 Rocq 的提取设施
    抽取为高效的 OCaml 程序。

    「CompCert 项目研究用于关键嵌入式软件的现实编译器的形式化
    验证。这类经验证的编译器附带一个数学化的、机器检查的证明，
    表明其生成的可执行代码的行为精确符合源程序语义的规定。
    通过排除编译器引入缺陷的可能性，
    经验证的编译器强化了将形式化方法应用于源程序所能获得的保障。」

    2011 年，CompCert 被纳入一项里程碑式研究：
    研究用 CSmith 工具对大量现实世界 C 编译器做模糊测试。
    CSmith 的作者写道：

      - 我们 CompCert 结果中引人注目的一点是：在所有其他编译器
        中发现的中端缺陷在它那里都不存在。截至 2011 年初，
        开发中的 CompCert 是我们测试过的、Csmith 无法找出
        错误代码缺陷的唯一编译器。这并非没有尝试：我们为这项
        任务投入了大约六个 CPU 年。CompCert 表面上的不可摧毁性
        有力地支持了这样一个论点：在证明框架内开发编译器优化
        （其中安全检查是显式且机器检查的）对编译器用户有
        切实的好处。

    {http://compcert.inria.fr} *)

(* ----------------------------------------------------------------- *)
(** *** seL4

    _seL4_ 是一个完全验证的微内核，被认为是世界上第一个对实现
    正确性与安全实施具有端到端证明的操作系统内核。它用 C 和
    ARM 汇编实现，并用 Isabelle 规格化与验证。其代码以开源
    形式提供。

    「seL4 已得到全面的形式化验证：一个严谨的过程在数学上证明
    其可执行代码在硬件上运行时，正确实现了规格允许的行为，
    而非任何其他行为。
    此外，我们还证明了规格具有所需的安全性质（完整性与保密性）……
    验证的代价显著低于传统的高保障开发方法，
    同时提供了传统方法无法提供的保障。」

    {https://sel4.systems}. *)

(* ----------------------------------------------------------------- *)
(** *** CertiKOS

    _CertiKOS_ 是一个从零开始设计、完全验证的虚拟机监控器
    （hypervisor），用 CompCert C 编写并在 Rocq 中验证。

    「CertiKOS 项目旨在开发一种新颖实用的编程基础设施，用于
    构建大规模的经认证系统软件。通过结合程序语言、操作系统与
    形式化方法的最新进展，我们希望攻克以下研究问题：
    （A）什么样的操作系统内核结构
    能为可扩展性、安全性和韧性提供最佳支持？
    （B）哪些语义模型与程序逻辑能最好地刻画这些抽象？（C）开发
    这类认证内核的合适编程语言与环境是什么？以及（D）如何构建
    自动化设施，使经认证的软件开发真正具备可扩展性？」

    {http://flint.cs.yale.edu/certikos/} *)

(* ----------------------------------------------------------------- *)
(** *** Ironclad

    _Ironclad Apps_ 是一组完全验证的 Web 应用，包括一个用于
    安全签署声明的「公证人」、一个密码散列器、一个多用户可信
    计数器，以及一个差分隐私数据库。

    该系统用面向验证的编程语言 Dafny 编写，并用基于霍尔逻辑的
    验证工具 Boogie 验证。

    「Ironclad App 让用户能安全地将数据传输到远程机器，并保证
    在该机器上执行的每一条指令都遵循该应用行为的形式化抽象
    规格。这不仅仅消除了缓冲区溢出、解析错误或数据泄露等实现
    漏洞；它还确切地告诉用户应用在所有时刻将如何行为。我们通过
    完整的底层软件验证提供这些保障，然后利用密码学与安全硬件，
    从经验证的软件到远程用户建立安全通道。」

    {https://github.com/Microsoft/Ironclad/tree/master/ironclad-apps} *)

(* ----------------------------------------------------------------- *)
(** *** Verdi

    _Verdi_ 是一个用于实现与形式化验证分布式系统的框架。

    「Verdi 支持从理想化到现实化的多种不同故障模型。Verdi 的
    经验证系统变换器（VST）封装了常见的容错技术。开发者可以在
    理想化的故障模型中验证一个应用，然后应用一个 VST，得到在
    更具对抗性的环境中保证具有类似性质的应用。Verdi 使用 Rocq
    证明助手开发，系统被抽取为 OCaml 执行。Verdi 系统（包括一个
    容错键值存储）取得了与未经验证的对应系统相当的性能。」

    {http://verdi.uwplse.org} *)

(* ----------------------------------------------------------------- *)
(** *** DeepSpec

    【深度规范科学|The Science of Deep Specification】是一项 NSF
    「远征」项目（2016 至 2020 年），聚焦软硬件完整功能正确性的
    规格化与验证。它还赞助讲习班与暑期学校。
      - 网站：{https://deepspec.org/}
      - 概况介绍：
          - {https://deepspec.org/page/About/}
          - {https://www.youtube.com/watch?v=IPNdsnRWBkk} *)

(* ----------------------------------------------------------------- *)
(** *** REMS

    _REMS_ 是一个关于主流系统严谨工程（Rigorous Engineering of
    Mainstream Systems）的欧洲项目。它为广泛的关键现实接口、
    协议与 API 产出了详细的形式化规格，包括 C 语言、ELF 链接器
    格式、ARM、Power、MIPS、CHERI 与 RISC-V 指令集、ARM 与
    Power 处理器的弱内存模型，以及 POSIX 文件系统。

    「本项目聚焦轻量级的严谨方法：精确的规格（事后与设计期间）
    以及针对规格的测试，仅在某些情况下做完全验证。项目强调构建
    有用（且可复用）的语义与工具。我们正在为一些关键的计算抽象
    （处理器架构、编程语言、并发 OS 接口与网络协议）建立精确的
    全尺度数学模型，研究这如何做到，并探究这类模型如何用于新的
    验证研究以及新的系统与程序语言研究。为支撑所有这些，我们还
    在研究新的规格工具及其基础。」

    {https://www.cl.cam.ac.uk/~pes20/rems/} *)

(* ----------------------------------------------------------------- *)
(** *** 其他 *)

(** 还有很多。其他值得一看的项目包括：
      - Vellvm（LLVM 优化遍的形式化规格与验证）
      - Zach Tatlock 的形式化认证浏览器
      - Tobias Nipkow 对大部分 Java 的形式化工作
      - CakeML 经验证的 ML 编译器
      - Greg Morrisett 对 x86 指令集的形式化规格，以及 RockSalt
        软件错误隔离（Software Fault Isolation）工具
        （Google Native Client 的更好、更快、更安全的版本）
      - Ur/Web，一种嵌入 Rocq 的、用于经验证 Web 应用的
        编程语言
      - 普林斯顿经验证软件工具链（Verified Software Toolchain）
*)

(* ################################################################# *)
(** * 展望 *)

(** 进一步学习的一些好去处……

       - 本书包含若干可选章节，涵盖你可能觉得有用的主题。查看
         目录 与
         章节依赖图 即可找到它们。

       - 关于霍尔逻辑与程序验证的更多内容：
            - The Formal Semantics of Programming Languages: An
              Introduction, by Glynn Winskel [Winskel 1993] (in Bib.v).
            - 许多实用验证工具，例如 Microsoft 的 Boogie 系统、
              Java 扩展静态检查等。

       - 关于编程语言基础的更多内容：
            - Concrete Semantics with Isabelle/HOL, by Tobias Nipkow
              and Gerwin Klein [Nipkow 2014] (in Bib.v)
            - Types and Programming Languages, by Benjamin C. Pierce
              [Pierce 2002] (in Bib.v).
            - Practical Foundations for Programming Languages, by
              Robert Harper [Harper 2016] (in Bib.v).
            - Foundations for Programming Languages, by John
              C. Mitchell [Mitchell 1996] (in Bib.v).

        - Iron Lambda (http://iron.ouroborus.net/) 是一个 Rocq
          形式化集合，涵盖复杂度递增的各种函数式语言。
          它填补了部分空白：介于软件基础课程的结尾与
          当前研究论文所呈现内容之间。
          该集合至少包含 STLC 与多态 lambda-演算
          （System F）若干变体的可进性与保型性定理。

       - 最后，以下是程序语言与形式化验证的一些主要会议：
            - Principles of Programming Langauges (POPL)
            - Programming Language Design and Implementation (PLDI)
            - International Conference on Functional Programming (ICFP)
            - Computer Aided Verification (CAV)
            - Interactive Theorem Proving (ITP)
            - Certified Programs and Proofs (CPP)
            - SPLASH/OOPSLA conferences
            - Principles in Practice workshop (PiP)
            - CoqPL workshop
*)

(** $Date$ *)

(* 2026-11-26 15:07 *)
