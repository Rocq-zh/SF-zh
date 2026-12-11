(** * Introduction: 引言 *)

Set Warnings "-extraction-opaque-accessed,-extraction".
Set Warnings "-notation-overridden,-parsing".

From QuickChick Require Import QuickChick.
From Stdlib Require Import List ZArith. Import ListNotations.

(* ################################################################# *)
(** * 初尝测试 *)

(** 考虑下面关于函数 [remove] 的定义，它接受一个自然数 [x] 和一个自然数列表
    [l]，并从列表中移除 [x]。 *)

Fixpoint remove (x : nat) (l : list nat) : list nat :=
  match l with
    | []   => []
    | h::t => if h =? x then t else h :: remove x t
  end.

(** [remove] 的一种可能规约可以是以下性质…… *)

Conjecture removeP : forall x l,  ~ (In x (remove x l)).

(** ……该性质表示，对于任意 [x] 和 [l]，[x] 绝不会出现在 [remove x l] 的结果
    中。（[Conjecture foo...] 与 [Theorem foo... Admitted.] 含义相同。形式上，
    [foo] 被视作一条公理。） *)

(** 遗憾的是，这条性质并不成立，若尝试证明它，我们（终究）会发现这一点。 *)

(** 另一种（或许高效得多）发现定义与规约之间差异的方法是【测试】它： *)

(* QuickChick removeP. *)

(** （尝试取消上一行的注释并求值。） *)

(** [QuickChick] 命令接受一条「可执行」性质（稍后我们会了解它的确切含义），
    并尝试通过在大量随机生成的输入上运行它来证伪该性质，输出结果如下：

       0
       [0, 0]
       Failed! After 17 tests and 12 shrinks

    这意味着，若令 [x] 为 [0]、[l] 为包含两个零的二元列表并运行 [remove]，
    则性质 [removeP] 失败。 *)

(** 有了这个例子，我们就能看出 [remove] 的 [then] 分支漏掉了递归调用，
    导致只会删掉一个 [x]。输出最后一行记录了找出引发错误的输入共进行了 17 次
    测试，并经过 12 次「缩减」将其化简为最小反例。 *)

(** **** 练习： 1 star，标准 (insertP)

    下面是一个用于向已排序数字列表插入新元素的函数定义，它存在一些错误： *)

Fixpoint insert x l :=
  match l with
  | [] => [x]
  | y::t => if y <? x then insert x t else y::t
  end.

(** 编写一条性质，表达「将数字 [x] 插入列表 [l] 总是会得到一个包含 [x] 的
    列表」，并确保 QuickChick 能找到一个反例。 *)

(* 在这里填写

    [] *)

(** **** 练习： 2 stars，标准 (insertP2)

    将如下断言翻译为一条 [Conjecture]（用 [In] 表示列表成员关系）：「对于
    任意数字 [x]、[y] 和列表 [l]，若 [y] 在 [l] 中，则它也位于将 [x] 插入
    [l] 所得的列表中」（即 [insert] 保留 [l] 中原有的所有元素）。请确保
    QuickChick 能找到一个反例。 *)

(* 在这里填写

    [] *)

(* ################################################################# *)
(** * 概述 *)

(** 【基于性质的随机测试|Property-Based Random Testing】包含四个基本要素：

    - 类似 [removeP] 的【可执行性质|Executable Property】，
    - 为性质的输入类型（此处为数字及数字列表）生成随机元素的
      【生成器|Generator】，
    - 在报告反例时将数字、列表等数据结构转换为字符串的【打印器|Printer】，
      以及
    - 用于最小化反例的【缩减器|Shrinker】。 *)

(** 稍后我们会逐一深入探讨这些组件，但在此之前，我们需要先插叙一下 Rocq 对
    【类型类|Typeclass】的支持。QuickChick 在内部实现和面向用户的编程接口中
    都广泛使用了类型类，相关内容见 [Typeclasses] 一章。

    在 [QC] 一章中，我们将介绍 QuickChick 本身的核心概念与特性。

    [TImp] 一章围绕 Imp 语言的一个带类型变体展开小型案例研究。

    [QuickChickTool] 一章介绍命令行工具 _quickChick_，它支持更大规模的
    项目以及【变异测试|Mutation Testing】。

    [QuickChickInterface] 一章是 QuickChick 的完整参考手册。

    最后，[Postscript] 一章提供了一些延伸阅读建议。 *)

(* 2026-12-11 18:12 *)
