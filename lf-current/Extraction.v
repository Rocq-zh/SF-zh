(** * Extraction: 从 Rocq 中提取 OCaml *)

(* ################################################################# *)
(** * 基本提取 *)

(** 在最简单的形式下，从用 Rocq 写成的程序中提取高效程序，
    完全是件直截了当的事。

    首先要说明想提取到哪种语言。可选的有 OCaml（最成熟）、
    Haskell（大体能用）和 Scheme（略显过时）。 *)

From Stdlib Require Extraction.
Set Extraction Output Directory ".".
Extraction Language OCaml.

(** 现在我们把一些定义加载进 Rocq 环境：既可以直接写出，
    也可以从其他模块导入。 *)

Set Warnings "-notation-overridden,-notation-incompatible-prefix".
From Stdlib Require Import Arith.
From Stdlib Require Import Init.Nat.
From Stdlib Require Import EqNat.
From LF Require Import ImpCEvalFun.

(** 最后，我们告诉 Rocq 要提取哪个定义，以及把提取出的代码
    放进哪个文件。 *)

Extraction "imp1.ml" ceval_step.

(** Rocq 处理这条命令时，会生成文件 [imp1.ml]，其中含有 [ceval_step]
    的提取版本，以及它递归依赖的所有内容。现在编译本 [.v] 文件，
    然后看看 [imp1.ml]。 *)

(* ################################################################# *)
(** * 控制特定类型的提取 *)

(** 我们可以告诉 Rocq 把某些 [Inductive] 定义提取成特定的 OCaml 类型。
    对每一种类型，都必须说明
      - 该 Rocq 类型本身在 OCaml 中应如何表示，以及
      - 每个构造子应如何翻译。 *)

Extract Inductive bool => "bool" [ "true" "false" ].

(** 此外，对非枚举类型（即构造子带参数的类型），我们给出一个 OCaml
    表达式，可用作该类型元素上的【递归器|Recursor】。
    （想想【邱奇数|Church Numerals】。） *)

Extract Inductive nat => "int"
  [ "0" "(fun x -> x + 1)" ]
  "(fun zero succ n ->
      if n=0 then zero () else succ (n-1))".

(** 我们也可以把已定义的常量提取为特定的 OCaml 项或运算符。 *)

Extract Constant plus => "( + )".
Extract Constant mult => "( * )".
Extract Constant eqb => "( = )".

(** 重要：你所做的翻译是否讲得通，完全是【你的责任】。
    例如，把下面这条加进来也许很诱人

      Extract Constant minus => "( - )".

    但那样做会导致严重的混乱！（为什么？） *)

Extraction "imp2.ml" ceval_step.

(** 看看文件 [imp2.ml]。注意基本定义相对 [imp1.ml] 有哪些变化。 *)

(* ################################################################# *)
(** * 一个完整示例 *)

(** 要用提取出的求值器运行 Imp 程序，只需再加一个很小的驱动程序，
    由它调用求值器并打印结果。

    为简单起见，我们通过输出最终状态中前四个内存位置来打印结果。

    另外，为便于输入示例，我们从 [ImpParser] Rocq 模块提取一个解析器。
    为此，首先要正确建立 Rocq 字符串与 OCaml 字符列表之间的对应。 *)

From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ExtrOcamlString.

(** 我们还需要布尔值的另一个变体。 *)

Extract Inductive sumbool => "bool" ["true" "false"].

(** 提取与往常一样。 *)

From LF Require Import Imp.
From LF Require Import ImpParser.

From LF Require Import Maps.
Extraction "imp.ml" empty_st ceval_step parse.

(** 现在运行生成的 Imp 求值器。先看看 [impdriver.ml]。
    （这是手写的，并非提取所得。）

    接下来，把驱动程序与提取出的代码一起编译并执行，如下：

        ocamlc -w -20 -w -26 -o impdriver imp.mli imp.ml impdriver.ml
        ./impdriver

    （[ocamlc] 的 [-w] 标志只是为了抑制若干误报警告。） *)

(* ################################################################# *)
(** * 讨论 *)

(** 既然我们已证明 [ceval_step] 函数在适当的意义下与 [ceval] 关系
    行为相同，提取出的程序就可视为【经验证的|Certified】Imp 解释器。
    当然，我们使用的解析器并未经验证，因为我们没对它证明任何东西！ *)

(* ################################################################# *)
(** * 更进一步 *)

(** 关于提取的更多细节，见《经验证的函数式算法》
    （《软件基础》第 3 卷）中的 Extract 一章。 *)

(* 2026-12-03 20:26 *)
