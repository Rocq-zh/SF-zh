(** * Postscript: 后记 *)

(* ################################################################# *)
(** * 回顾 *)

(** 以下是本卷所涵盖主题的简要回顾： *)

(** ** 非干扰性
- 纯函数、状态变换器与指令式程序的非干扰性定义
- 【终止不敏感非干扰性|Termination-Insensitive Noninterference】（TINI）
- 【终止敏感非干扰性|Termination-Sensitive Noninterference】（TSNI） *)

(** ** 安全多执行
- 可靠且透明的 TINI 动态强制执行机制 *)

(** ** 信息流控制类型系统
- 强制实施 TINI 与 TSNI 的类型检查器
- 面向带状态与输出的指令式程序 *)

(** ** 侧信道
- 【控制流安全性|Control Flow Security】及强制实施它的类型系统
- 【密码学常量时间|Cryptographic Constant-Time】安全性及强制实施它的类型系统 *)

(** ** 推测执行攻击
- 【推测常量时间|Speculative Constant-Time】安全性定义
- 实现该安全性的【推测加载加固|Speculative Load Hardening】（SLH）变换 *)

(* ################################################################# *)
(** * 环顾四周 *)

(** 上述主题已在系统安全领域得到实际应用。下面我们重点介绍若干包含机器检查证明的
    近期研究项目： *)

(* ================================================================= *)
(** ** 通过参数性证明非干扰性 *)

(** 尽管我们在 [StaticIFC] 中展示了如何为【非干扰性|Noninterference】构建专用
    类型系统，但研究表明，在具备强类型抽象机制的函数式编程语言中，
    【信息流控制|Information Flow Control】可以作为库来实现。近期研究指出，在此背景下，
    借助【参数性|Parametricity】理论即可构建简洁优雅的非干扰性证明，无论是静态强制
    执行的库 [Algehed and Bernardy 2019] (in Bib.v) 还是动态强制执行的库
    [Algehed et al 2021] (in Bib.v) 皆如此。这些非干扰性证明已在 Agda 中通过机器检查。 *)

(* ================================================================= *)
(** ** 保持常量时间性的 C 编译器形式化验证 *)

(** 该项工作 [Barthe et al 2020] (in Bib.v) 表明，经小幅修改的 CompCert 经验证 C 编译器
    能够保持密码学常量时间安全性。具体而言，作者在 Rocq 中证明了该编译器不会在
    控制流或内存访问中引入对机密数据的依赖。其 Rocq 形式化工作运用了新颖的常量
    时间保持证明技术，旨在最大限度地复用 CompCert 的正确性证明。 *)

(* ================================================================= *)
(** ** Jasmin 编程语言与编译器 *)

(** Jasmin 是一种用于实现高保证、高速密码算法的底层领域特定语言 [Jasmin] (in Bib.v)。
    通过将 Jasmin 程序翻译至 EasyCrypt 证明助手，可对其正确性、密码学安全性及抗
    【侧信道|Side Channel】能力进行验证 [Almeida et al 2020] (in Bib.v)。Jasmin 类型检查器
    既能强制实施密码学常量时间性 [Shivakumar et al 2022] (in Bib.v)，也能对经手动 SLH 加固的
    代码强制实施推测常量时间性 [Shivakumar et al 2023b] (in Bib.v)。Jasmin 编译器已在 Rocq
    中通过形式化验证，证明其具备正确性 [Almeida et al 2020] (in Bib.v)
    [Arranz-Olmos et al 2025b] (in Bib.v)、保持常量时间安全性 [Barthe et al 2021] (in Bib.v)，
    并在更新的工作中证明其同样保持密码学安全性 [Arranz-Olmos et al 2025b] (in Bib.v)。
    此外，近期还有研究在 Rocq 中证明了一个受 Jasmin 启发的核心编译器能够保持推测
    常量时间性 [Arranz-Olmos et al 2025] (in Bib.v)。 *)

(* ================================================================= *)
(** ** 机械化推测加载加固 *)

(** [SpecCT] 一章与上述两个项目均致力于保障密码学代码的安全性。然而，
    【Spectre（幽灵漏洞）|Spectre】攻击对非密码学代码同样构成严重威胁：若缺乏防护，
    攻击者便能构造「通用读取小工具」，从而泄漏敏感程序的全部内存。不过，SLH 的防护
    力度不足以保护不遵循常量时间规范的代码，由此催生了 Ultimate SLH
    [Zhang et al 2023] (in Bib.v)。它能为任意程序提供保护，但由于保守地假定所有数据均为
    机密，开销过大而难以普遍使用。更新的研究提出了 Flexible SLH
    [Baumann et al 2025] (in Bib.v)，通过泛化 [SpecCT] 中的选择性 SLH 变体与
    Ultimate SLH，兼顾了两者的优势。Baumann 等人在 Rocq 中证明，Flexible SLH 与
    Ultimate SLH 均满足一种【相对安全性|Relative Security】性质：任意经变换的程序在
    【推测执行|Speculative Execution】下的泄漏量不得超过源程序在顺序执行下的泄漏量。
    他们的 Rocq 形式化工作正是从 [SpecCT] 一章的简明开发扩展而来。另一项近期
    扩展将 Ultimate SLH 与针对推测控制流劫持攻击（Spectre BTB 与 RSB）的防护相结合，
    形成了一种名为 Triosecuris 的形式化安全防御方案 [Baumann et al 2026] (in Bib.v)。 *)

(* ================================================================= *)
(** ** 硬件安全飞地的强时间隔离 *)

(** 该项工作 [Lau et al 2024] (in Bib.v) 提出了一种 RISC-V 处理器设计，并在 Rocq 中形式化
    验证其能够为【安全飞地|Hardware Enclave】实现强【时间隔离|Timing Isolation】，该性质
    通过「物理隔离机器」的概念加以形式化。 *)

(* ################################################################# *)
(** * 展望未来 *)

(** 对于有志于从事研究的读者，以下是发表安全形式化基础相关论文的主要学术会议：
- Computer Security Foundations (CSF)
- Principles of Programming Languages (POPL)
- International Conference on Functional Programming (ICFP)
- Certified Programs and Proofs (CPP)
- Interactive Theorem Proving (ITP)
- Computer and Communications Security (CCS)
  - 形式化方法与编程语言专题（Formal Methods and Programming Languages track）
- IEEE Security and Privacy (SP)

该领域还有若干学术研讨会：
- Principles of Secure Compilation (PriSC)
- Programming Languages and Analysis for Security (PLAS)
- Foundations of Computer Security (FCS)

 *)

(* 2026-12-11 18:08 *)
