(** * QuickChickTool: QuickChick 命令行工具 *)

Set Warnings "-notation-overridden,-parsing".
Set Warnings "-extraction-opaque-accessed,-extraction".
Set Warnings "-deprecated-dirpath-Coq".
Set Warnings "-notation-incompatible-prefix".

From QuickChick Require Import QuickChick Tactics.
Import QcDefaultNotation. Open Scope qc_scope.

From Stdlib Require Import Arith List. Import ListNotations.

Set Bullet Behavior "Strict Subproofs".

(* ################################################################# *)
(** * 概述 *)

(** 本章将介绍 QuickChick 命令行工具，它支持比此前所见示例规模更大的项目测试。
    该命令行工具提供了若干实用特性：
      - 测试的批处理、编译与执行
      - 【变异测试|Mutation Testing】
      - 测试与【变异体|Mutant】的分节管理

    由于涉及命令行工具，本章的阅读方式与《软件基础》中的大多数章节略有不同。
    本章讨论的代码是一个将高级表达式语言编译到底层栈机的简单编译器，位于
    QuickChick 仓库的 [stack-compiler] 目录中（可从此处获取：
    {https://github.com/QuickChick/QuickChick/tree/master/examples/stack-compiler}），
    分为两个文件：[Exp.v] 包含高级表达式语言，[Stack.v] 包含底层栈机与编译器。
    本章正文假设你已将该目录复制为 [qc] 的子目录，并会在需要时指示你在命令行中
    输入什么命令，或查看该子目录中的何处。

    作为开始，我们先试用一下这个工具并观察其输出！进入 [stack-compiler]
    子目录并运行以下命令：

    quickChick -color -top Stack
*)

(** [-color] 标志会为输出中的特定行着色，便于阅读。[-top] 标志控制编译时的
    命名空间，应与 [_CoqProject] 文件中的 [-R] 或 [-Q] 命令保持一致。
    运行此命令会在终端中产生不少输出。
 *)

(**

    输出包含四个部分，由（带颜色的）标题分隔，例如

    Testing base...

    或

    Testing mutant 2 (./Exp.v: line 20): Plus-copy-paste-error

    让我们仔细查看第一部分。

    Testing base...
    make -f Makefile.coq
    make[1]: Entering directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    COQDEP VFILES
    COQC Exp.v
    COQC Stack.v
    COQC QuickChickTop.v
    make[1]: Leaving directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    Checking Exp.optimize_correct_prop...
    +++ Passed 10000 tests (0 discards)
    Checking Stack.compiles_correctly...
    +++ Passed 10000 tests (0 discards)

    正如本章后文所述，[QuickChick] 命令行工具会从源码中收集 [QuickChick] 测试，
    并在单次高效提取中统一运行它们。为此，它会将所有文件（此处为 [Exp.v] 和
    [Stack.v]）复制到当前目录的一个「兄弟」子目录中（即运行 [quickChick] 的
    目录与该新目录同属一个父目录）。该新目录总是命名为 [_qc_<DIRNAME>.tmp]。
    [QuickChick] 还会生成一个新文件 [QuickChickTop.v]，其中包含所有待运行的
    测试及更多提取指令。

    从 [QuickChick] 命令行工具的输出可以看出，它所做的全部工作就是在
    [_qc_stack-compiler.tmp] 中编译所有文件，原样使用原项目的 [Makefile]，
    以及修改后包含新文件 [QuickChickTop.v] 的 [_CoqProject]。此次编译会将所有
    必需文件提取为【独立】的 OCaml 模块，继而用 [ocamlbuild] 编译并运行。
    将代码分别提取到不同的 OCaml 模块中，使我们能够在不同变异体以及对
    [quickChick] 的多次调用之间复用编译成果，因为工具可以识别新提取的模块是否
    确实发生了变化，并据此决定是否重新编译！

    其余三部分输出与此类似，主要区别在于它们并非在未改动的基准代码上运行测试，
    而是在【变异后的】代码上运行相同测试。我们将在本章稍后详细了解什么是变异
    测试。

    若一切顺利，最后一行应是一条令人安心的成功报告：

    All tests produced the expected results
*)

(* ################################################################# *)
(** * 算术表达式 *)

(** [stack-compiler] 子目录中的代码由两个模块组成：[Exp] 和 [Stack]，各自包含
    若干定义与性质。在顶部的一些 [Import] 之后，[Exp] 模块以一条
    【节声明|Section Declaration】开头：

    (*! Section arithmetic_expressions *)

   我们将在本章稍后解释什么是 quickChick 节以及如何使用它们。
*)

(** 接着，它定义了一个小型算术语言，包含自然数字面量、加法、减法和乘法。 *)
Inductive exp : Type :=
  | ANum : nat -> exp
  | APlus : exp -> exp -> exp
  | AMinus : exp -> exp -> exp
  | AMult : exp -> exp -> exp.

(** 由于 [exp] 是一个简单的数据类型，QuickChick 可以自动派生生成器、缩减器和
    打印器。 *)

QCDerive (Arbitrary, Show) for exp.

(** [eval] 函数将表达式求值为一个数。 *)
Fixpoint eval (e : exp) : nat :=
  match e with
  | ANum n => n
  | APlus e1 e2 => (eval e1) + (eval e2)
  | AMinus e1 e2  => (eval e1) - (eval e2)
  | AMult e1 e2 => (eval e1) * (eval e2)
  end.
(** （[Exp.v] 文件中的实际定义还在注释中包含了一些额外注解，用于定义一个
    【变异体|Mutant】。我们将在本章稍后讨论这些注解。） *)

(** 现在让我们编写一个简单的优化：每当遇到不必要的运算（加 0 或减 0）时，
    就将其优化掉。 *)
Fixpoint optimize (e : exp) : exp :=
  match e with
  | ANum n => ANum n
  | APlus e (ANum 0)  => optimize e
  | APlus (ANum 0) e  => optimize e
  | APlus e1 e2 => APlus (optimize e1) (optimize e2)
  | AMinus e (ANum 0) => optimize e
  | AMinus e1 e2 => AMinus (optimize e1) (optimize e2)
  | AMult e1 e2 => AMult (optimize e1) (optimize e2)
  end.

(** 同样，[Exp.v] 中的实际定义也在注释中包含了一些额外注解（另一条节注解和
    另一个变异体）。 *)

(** 现在我们可以为优化器编写一条简单的正确性性质：对优化后的表达式求值，
    所得数值与对原表达式求值相同。 *)

Definition optimize_correct_prop (e : exp) := eval (optimize e) = eval e?.

(**

    (*! QuickChick optimize_correct_prop. *)
*)
(**

    QuickChecking optimize_correct_prop
    +++ Passed 10000 tests (0 discards)
*)

(* ################################################################# *)
(** * QuickChick 测试注解 *)

(** 在前几章中，我们一直将 [QuickChick] 命令放在注释里，并请读者取消注释后
    执行。这样做是为了避免在编译整卷时逐一运行每项测试。若不注释 [QuickChick]
    命令，则每运行一项测试，都需要将截至该处的整卷内容提取出来、编译提取出的
    OCaml 代码、执行测试（默认在通过前最多运行 10000 次测试）并报告结果。
    这一流程对小型项目通常足够应付，但对于大型 Rocq 文件、多文件项目或需要
    测试大量性质的情形，很快就会变得难以承受。

    命令行工具的一大主要特性，就是收集所有 QuickChick 命令，仅执行【单次】
    提取与编译，然后报告所有测试的结果。这是通过特殊的 QuickChick 注解实现的。 *)

(** 请注意，这条 QuickChick 注释与文件中所有 QuickChick 专用注解一样，都以
    感叹号开头。【以感叹号开头的注释对 QuickChick 命令行工具的解析器具有特殊
    含义，用来标识一个测试、一个节或一个变异体】。

    上述注解定义了对性质 [optimize_correct_prop] 的测试。为简便起见，每条测试
    注解都要求使用【具名】性质，例如 [optimize_correct_prop]。也就是说，虽然
    行内可以直接成功执行下面这样的命令，但命令行工具要求测试注解中使用已定义的
    常量。

    QuickChick (fun e => eval (optimize e) = eval e?).
*)
(* ################################################################# *)
(** * 节 *)

(** 在大型开发过程中，将测试集中在当前正在积极修改的部分非常有用。例如，若你
    正在调整高级语言的优化器，把时间花在重复运行代码生成器那些（已通过的）测试
    上就不太理想。这正是 QuickChick 的节发挥作用的地方。

    节是模块内连续的代码块，且允许依赖于前面的节。它们包含对应于开发中某一特定
    方面、适合一并运行的一组测试（以及后文的变异体）。 *)

(** QuickChick 中有两种节声明。[Exp] 模块中的第一条节声明仅仅定义了一个新块的
    起点，可用名称「arithmetic_expressions」来标识。

      (*! Section arithmetic_expressions *)

    第二条还包含一个 [extends] 子句。

      (*! Section optimizations *)(*! extends arithmetic_expressions *)

   这表示这个新块（在此例中一直延续到文件末尾，因为后面没有其他节标题）也
   包含 [arithmetic_expressions] 节中的所有测试和变异体。
*)

(** 要查看分节的实际效果，请在 [stack-compiler] 目录下执行以下命令：

       quickChick -color -top Stack -s optimizations


    Testing base...
    make -f Makefile.coq
    make[1]: Entering directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    COQDEP VFILES
    COQC Exp.v
    COQC Stack.v
    COQC QuickChickTop.v
    make[1]: Leaving directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    Checking Exp.optimize_correct_prop...
    +++ Passed 10000 tests (0 discards)
    ... etc ...

    除标准参数（[-color]、[-top Stack]）外，我们还通过 [-s] 标志指定只关注
    [optimizations] 节。因此，这次在基准代码上运行测试时，仅执行了
    [optimizations] 中的那一项测试。
*)

(* ################################################################# *)
(** * 变异测试 *)

(** QuickChick 命令行工具的最后一项主要特性是【变异测试|Mutation Testing】。

    对软件制品进行【随机测试|Random Testing】时，自然会产生一个问题：这些测试
    真的足够好吗？我们的性质通过了 10000 次测试，是因为一切都正确，还是因为
    没有覆盖足够多的输入空间？多少测试才算足够？变异测试可用于回答这类问题：
    它有意在待测制品或性质中引入错误，然后检查测试能否发现这些错误。 *)

(** 以下是 [eval] 函数的一段节选，带有一条简单的变异体注解：

       (*! *)
         | APlus e1 e2 => (eval e1) + (eval e2)
       (*!! Plus-copy-paste-error *)
       (*! | APlus e1 e2 => (eval e1) + (eval e1) *)

    我们来逐部分拆解它。
*)

(** QuickChick 变异体由三部分组成。首先是标识变异体起始的注解，它总是相同的：

       (*! *)

    紧随其后的是正确的代码。在我们的示例中，是 [APlus e1 e2] 的求值。

    之后，我们可以为变异体添加一个可选（但推荐）的名称，它以两个感叹号开头，
    以便解析器识别。

       (*!! Plus-copy-paste-error *)

    最后，我们在 QuickChick 单感叹号注解中写入原代码的变异版本。变异代码应当
    能够原样替换原代码。此处是一个复制粘贴错误：将加法中的两个操作数都求值为
    [e1]。 *)

(** 类似地，在 [optimize] 函数中可以看到以下变异体。

       (*! *)
         | AMinus e (ANum 0) => optimize e
       (*!! Minus-Reverse *)
       (*!
         | AMinus (ANum 0) e => optimize e
       *)

    该错误把 [0-e] 优化为 [e]，而非把 [e-0] 优化为 [e]。 *)

(** 为观察这些变异体的实际效果，我们来看看刚才运行的那条 [quickChick] 命令的
    其余输出：

    quickChick -color -top Stack -s optimizations

    Testing mutant 0 (./Exp.v: line 35): Minus-Reverse
    make -f Makefile.coq
    make[1]: Entering directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    COQDEP VFILES
    COQC Exp.v
    COQC Stack.v
    COQC QuickChickTop.v
    make[1]: Leaving directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    AMinus (ANum 0) (ANum 1)
    Checking Exp.optimize_correct_prop...
    *** Failed after 13 tests and 4 shrinks. (0 discards)

    Testing mutant 1 (./Exp.v: line 20): Plus-copy-paste-error
    make -f Makefile.coq
    make[1]: Entering directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    COQDEP VFILES
    COQC Exp.v
    COQC Stack.v
    COQC QuickChickTop.v
    make[1]: Leaving directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    APlus (ANum 1) (ANum 0)
    Checking Exp.optimize_correct_prop...
    *** Failed after 5 tests and 3 shrinks. (0 discards)
    All tests produced the expected results

    在为 [base]（未变异的制品）运行完所有测试之后，[quickChick] 工具会针对它
    找到的每个变异体，继续运行 [optimizations] 节中的那一项测试。由于
    [optimizations] 节【扩展】了 [arithmetic_expressions] 节，两个节中的变异体
    都会被包含进来。不出所料，优化性质在两种情况下都失败了。 *)

(* ################################################################# *)
(** * 底层栈机 *)

(** 我们项目的第二个模块是 [Stack.v]，它描述了一个用于算术表达式的底层栈机。
    该模块只包含一个节 [stack_instructions]，它扩展了 [arithmetic_expressions]，
    但没有扩展 [optimizations]。这使得我们可以独立运行编译器或优化器的测试，
    而不必操心额外的测试或变异体。 *)

(** 我们首先定义一个底层栈机指令集，它与高级表达式语言紧密对应。 *)
Inductive sinstr : Type :=
| SPush : nat -> sinstr
| SPlus : sinstr
| SMinus : sinstr
| SMult : sinstr.

(** 接着我们描述如何执行该栈机。 *)

Fixpoint execute (stack : list nat) (prog : list sinstr) : list nat :=
  match (prog, stack) with
  | (nil,             _           ) => stack
  | (SPush n::prog',  _           ) => execute (n::stack) prog'
  | (SPlus::prog',    m::n::stack') => execute ((m+n)::stack') prog'
  | (SMinus::prog',   m::n::stack') => execute ((m-n)::stack') prog'
  | (SMult::prog',    m::n::stack') => execute ((m*n)::stack') prog'
  | (_::prog',        _           ) => execute stack prog'
  end.

(** 给定当前栈 [stack]（一个自然数列表）和待执行的程序 [prog]，该函数会产生
    一个结果栈。
      - 若 [prog] 为空，则返回当前 [stack]。
      - 要压入（[Push]）一个整数，就将其添加到列表头部，然后执行剩余程序。
      - 要执行算术运算，我们期望栈顶有两个整数，对它们运算后将结果压栈，
        再执行剩余程序。
      - 最后，若无法执行上述操作（即试图在栈中元素少于 2 个时执行二元运算），
        则忽略该指令并继续执行其余指令。 *)

(** 现在我们可以将表达式编译为对应的栈指令序列。 *)

Fixpoint compile (e : exp) : list sinstr :=
  match e with
  | ANum n => [SPush n]
  | APlus  e1 e2 => compile e1 ++ compile e2 ++ [SPlus]
  | AMinus e1 e2 => compile e1 ++ compile e2 ++ [SMinus]
  | AMult  e1 e2 => compile e1 ++ compile e2 ++ [SMult]
  end.

(** 上述编译过程中，我们犯了一个初学者写编译器时常犯的错误。（你能不运行
    QuickChick 就看出来吗？）

    我们期望成立的性质是：执行给定表达式 [e] 编译出的指令序列后，会得到一个
    仅含单个元素 [eval e] 的栈。 *)

Definition compiles_correctly (e : exp) := (execute [] (compile e)) = [eval e]?.

(*! QuickChick compiles_correctly. *)

(**

===>
    QuickChecking compiles_correctly
    AMinus (ANum 0) (ANum 1)
    *** Failed after 3 tests and 2 shrinks. (0 discards)

    问题在于减法不满足结合律，而我们以错误的顺序编译了两个操作数！现在我们
    可以在项目中记录该变异体，如 [Stack] 模块所示。

    Fixpoint compile (e : exp) : list sinstr :=
      match e with
      | ANum n => [SPush n]
    (*! *)
    | APlus  e1 e2 => compile e2 ++ compile e1 ++ [SPlus]
      | AMinus e1 e2 => compile e2 ++ compile e1 ++ [SMinus]
      | AMult  e1 e2 => compile e2 ++ compile e1 ++ [SMult]
    (*!! Wrong associativity *)
    (*!
      | APlus  e1 e2 => compile e1 ++ compile e2 ++ [SPlus]
      | AMinus e1 e2 => compile e1 ++ compile e2 ++ [SMinus]
      | AMult  e1 e2 => compile e1 ++ compile e2 ++ [SMult]
    *)
      end.

    现在我们可以运行另一条命令来测试 [compiles_correctly]，使用 [-s stack]
    只检查 [stack] 节。

    quickChick -color -top Stack -s stack

    Testing base...
    make -f Makefile.coq
    make[1]: Entering directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    COQDEP VFILES
    COQC Exp.v
    COQC Stack.v
    COQC QuickChickTop.v
    make[1]: Leaving directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    Checking Stack.compiles_correctly...
    +++ Passed 10000 tests (0 discards)

    Testing mutant 0 (./Stack.v: line 33): Wrong associativity
    make -f Makefile.coq
    make[1]: Entering directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    COQDEP VFILES
    COQC Stack.v
    COQC QuickChickTop.v
    make[1]: Leaving directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    AMinus (ANum 0) (ANum 1)
    Checking Stack.compiles_correctly...
    *** Failed after 5 tests and 6 shrinks. (0 discards)

    Testing mutant 1 (./Exp.v: line 20): Plus-copy-paste-error
    make -f Makefile.coq
    make[1]: Entering directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    COQDEP VFILES
    COQC Exp.v
    COQC Stack.v
    COQC QuickChickTop.v
    make[1]: Leaving directory '/home/lemonidas/sfdev/qc/_qc_stack-compiler.tmp'
    APlus (ANum 0) (ANum 1)
    Checking Stack.compiles_correctly...
    *** Failed after 5 tests and 2 shrinks. (0 discards)
    All tests produced the expected results

    可以看到，主性质通过了测试，而两个变异体（因扩展而包含进来的
    [arithmetic_expressions] 中的变异体，以及 [stack] 中的变异体）均未通过。 *)

(* ################################################################# *)
(** * QuickChick 命令行工具标志 *)

(** 有关该工具各标志的更多信息，请参阅 [QuickChickInterface] 中的参考手册。
*)

(* 2026-12-11 18:12 *)
