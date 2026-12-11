(** * Preface: 前言 *)

(* ################################################################# *)
(** * 欢迎 *)

(** 构建经形式化验证的正确软件，有一种好方法：
    - 用表达力强且具备良好【证明理论|Proof Theory】的语言
      编写程序（即嵌入 Rocq 逻辑中的 Gallina 语言）。
    - 在 Rocq 中证明程序正确。
    - 将其提取为 ML，再用优化 ML 编译器编译。

    遗憾的是，某些应用无法承受带垃圾回收的
    高阶函数式编程语言（如 Gallina 或 ML）的开销。
    也许你正在编写操作系统内核、位操作密码学原语，
    或函数式语言的运行时系统与垃圾回收器！
    此时你可能希望改用底层的指令式系统编程语言，
    例如 C。

    但你仍希望你的 OS、密码代码或 GC 正确无误！
    为此，应当在 Rocq 中使用经机器检查的【程序验证|Program Verification】。
    你可以借助【可验证 C|Verifiable C】，
    即一种面向 C 语言的【程序逻辑|Program Logic】与证明系统。

    什么是程序逻辑？【霍尔逻辑|Hoare Logic】便是一个例子，
    你已在本系列【《编程语言基础》】一卷中学过。
    （若尚未学习，请研读该卷的 Hoare 与 Hoare2 两章，
    并完成习题。）

    可验证 C 基于霍尔逻辑的一个 21 世纪版本，
    称为【高阶非直谓并发分离逻辑|Higher-Order Impredicative Concurrent Separation Logic】。
    早在 20 世纪，计算机科学家就发现霍尔逻辑不擅长验证
    带有【指针|Pointer】数据结构的程序，
    于是发展出了【分离逻辑|Separation Logic】。
    霍尔逻辑在验证【并发|Concurrent】程序时十分笨拙，
    于是发展出了【并发分离逻辑|Concurrent Separation Logic】。
    霍尔逻辑也无法处理高阶面向对象编程模式与函数闭包，
    于是发展出了【高阶非直谓程序逻辑|Higher-Order Impredicative Program Logic】。

    这本电子书是【《软件基础》】系列的第 5 卷，
    该系列阐述可靠软件的数学基础。
    【《软件基础》】的主要新意在于完全形式化并经机器检查：
    全书正文实际上就是一份 Rocq 脚本。
    建议你配合 Rocq 交互式会话阅读本书。
    正文的每一处细节都在 Rocq 中完全形式化，
    习题也旨在使用 Rocq 完成。

    在学习本卷之前，你应当能够熟练使用 Rocq：
    - 学习【《逻辑基础》】（【《软件基础》】第 1 卷），并完成习题！
    - 学习【《编程语言基础》】（【《软件基础》】第 2 卷）的
      Hoare 与 Hoare2 两章，并完成习题！
    - 学习【《经验证的函数式算法》】（【《软件基础》】第 3 卷）的
      Sort、SearchTree 与 ADT 三章，并完成习题！

    此外，你还需要具备 C 语言的实际使用经验。 *)

(* ################################################################# *)
(** * 实用事项 *)

(* ================================================================= *)
(** ** 系统需求 *)

(** Rocq 可在 Windows、Linux 与 OS X 上运行。
   第 1 卷前言介绍了所需的 Rocq 安装方式。
   本版本使用 Rocq 9.0.0 构建。

   你需要安装 VST 2.16。安装方式有两种：
   一是作为随各新版 Rocq 发布的标准「Rocq Platform」组件安装，
   二是通过 opam 安装（软件包名为 coq-vst）。
   本章末尾附有一项测试，用于检查所安装的 VST 版本是否正确。

   注意：截至 2026 年 1 月，尚无针对 Rocq 9 的
   Rocq Platform 发行版。请按如下说明使用 opam 安装。

   【若你使用 opam】，可按以下说明安装 Rocq 与 RocqIDE：
     https://rocq-prover.org/opam-using.html
   然后继续执行：
   - opam update   （【视需要】）
   - opam install coq-vst.2.16 （【耗时 30 分钟以上】）

   【无需安装 CompCert clightgen】也能完成本卷习题。
   但若想修改并重新解析 .c 文件，或验证自己的 C 程序，
   请安装经验证的优化 C 编译器 CompCert。
   可通过标准「Rocq Package」或 opam（软件包名为 coq-compcert）
   获取 CompCert。 *)

(* ================================================================= *)
(** ** 下载 Rocq 文件 *)

(** 本书「发行版」的完整源码（一组 Rocq 脚本与 HTML 文件）
    打包为 tar 文件，可在 {https://softwarefoundations.cis.upenn.edu} 获取。

    （若你将本书用于课程学习，授课教师可能会提供
    本地修改版文件；此时应当使用教师提供的版本，而非发行版。） *)

(* ================================================================= *)
(** ** 安装 *)

(** 将 tar 文件 [vc.tgz] 解压至 vc 目录，
    然后在该 [vc] 目录中运行 [make] 命令进行构建。 *)

(* ================================================================= *)
(** ** 习题 *)

(** 每章均包含习题，各题标有「星级」，含义如下：

       - 一星：简单习题，用于巩固正文要点，
         对多数读者而言只需一两分钟。
         请养成读到即做的习惯。

       - 两星：较为直接的习题（五到十分钟）。

       - 三星：需要一定思考的习题
         （十分钟到半小时）。

       - 四星与五星：难度较高的习题（半小时以上）。

    【请不要在任何公开场所发布习题解答】：
    《软件基础》广泛用于自学与大学课程。

    若习题解答唾手可得，本书对课程教学的效用便会大打折扣，
    因为课程通常设有计入成绩的课后作业。
    作者特别请求读者切勿将习题解答发布到
    任何可被搜索引擎检索到的地方。 *)

(* ================================================================= *)
(** ** 推荐的引用格式 *)

(** 若你想在自己的写作中引用本卷，请采用以下格式：

    @book            {Appel:SF5,
    author       =   {Andrew W. Appel, Lennart Beringer, and Qinxiang Cao},
    editor       =   {Benjamin C. Pierce},
    title        =   "可验证的 C",
    series       =   "Software Foundations",
    volume       =   "5",
    year         =   "2026",
    publisher    =   "Electronic textbook",
    note         =   {Version 2.1, \URL{http://softwarefoundations.cis.upenn.edu} },
    }
*)

(* ================================================================= *)
(** ** 面向授课教师与贡献者 *)

(** 若你打算在自己的课程中使用这些材料，
    多半会想对内容加以修改、改进或补充。
    欢迎贡献！具体说明请见【《逻辑基础》】中的
    [Preface]。 *)

(* ################################################################# *)
(** * 鸣谢 *)

(** 【《软件基础》】系列的部分开发工作
    获【国家科学基金会|National Science Foundation】的
    NSF 科研远征 1521523 号项目
    【深度规约科学|The Science of Deep Specification】资助。 *)

(*** Check that we have the right version of VST *)
Require Import Stdlib.Strings.String.
Open Scope string.
Definition release_needed := "2.17".
Require Import VST.veric.version.  (* If this line fails, it means
                                      you don't have a VST installed. *)
Goal release = release_needed \/ release="2.16" /\ release_needed="2.17".
Proof.
compute; auto ||
let need := constr:(release_needed) in let need := eval hnf in need in
let rel := constr:(release) in let rel := eval hnf in rel in
fail "The wrong version of VST is installed.
You have VST version"
rel "but this version of 'Software Foundations Volume 5: Verifiable C'"
"demands version" need ". If possible, install VST version" need
"using the Rocq Platform or using opam.  Or, if not From Stdlib Platform or opam,"
"for instructions about building VST from source and accessing that version,
see the README file in this directory."
"Or, instead of installing VST" need ","
"if you want to proceed using VST version" rel ","
"then edit the Definition release_needed in Preface.v".
Abort.

From Stdlib Require Import ZArith.
Local Open Scope Z_scope.

Require VC.stack.  (* If this line fails, do 'make stack.vo' *)
Goal VC.stack.Info.bitsize = VST.veric.version.bitsize.
reflexivity ||
let b1 := constr:(VST.veric.version.bitsize) in let b1 := eval compute in b1 in
let b2 := constr:(VC.stack.Info.bitsize) in let b2 := eval compute in b2 in
fail "Your installed VST is configured to verify C programs compiled with"
  b1 "bit pointers,"
 "but the .c files in the local directory have been clightgen'ed as if compiled with"
 b2 "bit pointers."
"You can fix this by executing the shell command,
"
"bash cfiles-bitsize" b1 "
to install the properly configured clightgen outputs."
"It is not necessary to have clightgen installed".
Abort.

(* 2026-12-11 18:10 *)
