(** * Extraction: 从 Rocq 中提取 OCaml *)

(* ################################################################# *)
(** * 基本提取 *)

(** 在最简单的情形下，从 Rocq 编写的程序中提取高效程序十分直接。

    首先要指定提取到哪种语言。可选项包括 OCaml（最成熟）、
    Haskell（基本可用）和 Scheme（略显过时）。 *)

From Stdlib Require Extraction.
Set Extraction Output Directory ".".
Extraction Language OCaml.

(** 现在我们向 Rocq 环境中加载一些定义，既可以直接编写，
    也可以从其他模块导入。 *)

Set Warnings "-notation-overridden,-notation-incompatible-prefix".
From Stdlib Require Import Arith.
From Stdlib Require Import Init.Nat.
From Stdlib Require Import EqNat.
From LF Require Import ImpCEvalFun.

(** 最后，我们告诉 Rocq 要提取哪个定义，以及把提取出的代码
    写入哪个文件。 *)

Extraction "imp1.ml" ceval_step.

(** Rocq 处理这条命令时，会生成文件 [imp1.ml]，其中包含 [ceval_step]
    的提取版本，以及它递归依赖的所有内容。现在编译本 [.v] 文件，
    然后看看 [imp1.ml]。 *)

(* ################################################################# *)
(** * 控制特定类型的提取 *)

(** 我们可以告诉 Rocq 把某些 [Inductive] 定义提取为特定的 OCaml 类型。
    对每一种类型，都必须说明：
      - 该 Rocq 类型本身在 OCaml 中应如何表示，以及
      - 每个构造子应如何翻译。 *)

Extract Inductive bool => "bool" [ "true" "false" ].

(** 此外，对于非枚举类型（即构造子带有参数的类型），还需给出一个 OCaml
    表达式，用作该类型元素上的【递归器|Recursor】。
    （想想【邱奇数|Church Numerals】。） *)

Extract Inductive nat => "int"
  [ "0" "(fun x -> x + 1)" ]
  "(fun zero succ n ->
      if n=0 then zero () else succ (n-1))".

(** 我们也可以把已定义的常量提取为特定的 OCaml 项或运算符。 *)

Extract Constant plus => "( + )".
Extract Constant mult => "( * )".
Extract Constant eqb => "( = )".

(** 重要：确保你给出的翻译合理有效，完全是【你的责任】。
    例如，你可能很想加上下面这条：

      Extract Constant minus => "( - )".

    但这样做会导致严重的混乱！（为什么？） *)

Extraction "imp2.ml" ceval_step.

(** 看看文件 [imp2.ml]。注意基本定义相比 [imp1.ml] 有哪些变化。 *)

(* ################################################################# *)
(** * 一个完整示例 *)

(** 要用提取出的求值器运行 Imp 程序，只需再加一个很小的驱动程序，
    由它调用求值器并打印结果。

    为简单起见，我们通过输出终止状态中前四个内存位置的值来打印结果。

    另外，为便于输入示例，我们从 Rocq 模块 [ImpParser] 中提取一个解析器。
    为此，首先需要正确建立 Rocq 字符串与 OCaml 字符列表之间的对应关系。 *)

From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ExtrOcamlString.

(** 我们还需要布尔值的另一个变体。 *)

Extract Inductive sumbool => "bool" ["true" "false"].

(** 提取方式与之前相同。 *)

From LF Require Import Imp.
From LF Require Import ImpParser.

From LF Require Import Maps.
Extraction "imp.ml" empty_st ceval_step parse.

(** 现在运行生成的 Imp 求值器。先看看 [impdriver.ml]。
    （这是手写的，并非提取所得。）

    接下来，将驱动程序与提取出的代码一起编译并执行：

        ocamlc -w -20 -w -26 -o impdriver imp.mli imp.ml impdriver.ml
        ./impdriver

    （[ocamlc] 的 [-w] 标志只是为了抑制若干误报警告。） *)

(* ################################################################# *)
(** * 讨论 *)

(** 既然我们已证明 [ceval_step] 函数在适当的意义下与 [ceval] 关系
    行为相同，提取出的程序就可视为【经验证的|Certified】Imp 解释器。
    当然，我们使用的解析器并未经过验证，因为我们没有对它做任何证明！ *)

(* ################################################################# *)
(** * 更进一步 *)

(** 关于提取的更多细节，见《经验证的函数式算法》
    （《软件基础》第 3 卷）中的 Extract 一章。 *)

(* 2026-12-06 05:43 *)
