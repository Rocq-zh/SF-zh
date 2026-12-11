(** * Extract: 在 OCaml 中运行 Coq 程序 *)

(** Coq 的 [Extraction]（【提取|Extraction】）功能允许你在 Coq 中编写函数式程序，
    利用 Coq 的逻辑证明其若干正确性性质，再将其翻译为可用优化 OCaml 编译器编译的
    OCaml 程序。它同样支持 Haskell。 *)

(** 【《逻辑基础》】的 [Extraction] 一章包含 Coq 程序提取功能的简单示例，
    但并非必读内容。本章将从头开始并做更深入的介绍。 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From VFA Require Import Perm.
Require Extraction.
#[global]
Set Extraction Output Directory ".".

(* ################################################################# *)
(** * 提取 *)

(** 作为示例，我们来提取在 [Sort] 一章中实现的【插入排序|Insertion Sort】。 *)

Fixpoint ins (i : nat) (l : list nat) :=
  match l with
  | [] => [i]
  | h :: t => if i <=? h then i :: h :: t else h :: ins i t
  end.

Fixpoint sort (l : list nat) : list nat :=
  match l with
  | [] => []
  | h :: t => ins h (sort t)
  end.

(** [Extraction] 命令可将函数打印为 OCaml 代码。 *)

Extraction sort.

(** 你可以在 IDE 中查看 [sort] 从 Rocq 翻译到 OCaml 的结果。
    仔细观察其中的异同。若要获取整个程序，我们需要使用 [Recursive Extraction]： *)

Recursive Extraction sort.

(** 首先映入眼帘的是对 [bool] 类型的重新定义。但 OCaml 已有归纳结构与之同构的
    [bool] 类型。我们希望提取出的函数能够与普通 OCaml 代码兼容，即能被其调用。
    因此，我们希望用 OCaml 对 [bool] 的标准定义取代 Coq 的归纳定义 [bool]。
    列表也存在同样的问题。以下指令会让 Coq 在提取出的代码中使用 OCaml 对 [bool]
    和 [list] 的定义： *)

Extract Inductive bool => "bool" [ "true" "false" ].
Extract Inductive list => "list" [ "[]" "(::)" ].
Recursive Extraction sort.

(** 但该程序仍使用自然数的【一元表示|Unary Representation】：数字 7 实际上是
    [(S (S (S (S (S (S (S O)))))))]，在 OCaml 中会成为深度为七层指针的数据结构。
    [leb] 函数耗时为线性时间，与 [n] 和 [m] 的差值成正比。 *)

(** 我们也可以改用 Coq 的 [Z]，它采用整数的【二进制表示|Binary Representation】。
    但它的耗时是对数时间，而非常数时间。 *)

From Stdlib Require Import ZArith.
Open Scope Z_scope.

Fixpoint insZ (i : Z) (l : list Z) :=
  match l with
  | [] => [i]
  | h :: t => if i <=? h then i :: h :: t else h :: insZ i t
  end.

Fixpoint sortZ (l : list Z) : list Z :=
  match l with
  | [] => []
  | h :: t => insZ h (sortZ t)
  end.

Recursive Extraction sortZ.

(** 当然，要让这次提取有意义，我们还需要证明 [sortZ] 是一个排序算法。 *)

(** 其他备选方案包括：

    - 将 [nat] 直接提取为 OCaml 的 [int]。但 [int] 是有限的（现代实现中为 2^63），
      因此在 Coq 中可证的某些定理在 OCaml 中并不成立。

    - 使用 Coq 的 [Int63] 来忠实建模 63 位循环算术，并直接提取为 OCaml 的 [int]。
      但这用起来很痛苦。

    - 定义并公理化我们自己的轻量级自然数抽象类型，再将其提取为 OCaml 的 [int]。
      但这很危险！若公理不一致，我们就能证明任何命题；若公理与 OCaml 不一致，
      我们的证明就会毫无意义。 *)

(* ################################################################# *)
(** * 轻量级提取至 [int] *)

(** 首先，我们假定一个 Coq 类型 [int]，它将被提取为 OCaml 的 [int]： *)

Parameter int : Type.
Extract Inlined Constant int => "int".

(** 我们将 OCaml 的 [int] 抽象为 Coq 的 [Z]。每个 [int] 都有对应的 [Z] 表示，
    但反之则不成立。 *)

Parameter Abs : int -> Z.
Axiom Abs_inj: forall (n m : int), Abs n = Abs m -> n = m.

(** 目前关于 [int] 我们还一无所知。下面添加小于运算符，并将其提取为 OCaml
    的对应运算符： *)

Parameter ltb: int -> int -> bool.
Extract Inlined Constant ltb => "( < )".
Axiom ltb_lt : forall (n m : int), ltb n m = true <-> Abs n < Abs m.

Parameter leb: int -> int -> bool.
Extract Inlined Constant leb => "( <= )".
Axiom leb_le : forall (n m : int), leb n m = true <-> Abs n <= Abs m.

(** 这些公理是可靠的：在任意 [int] 上，OCaml 的 [<] 和 [<=] 都与 Coq 的一致。
    请注意，我们没有为 [Abs]、[ltb_lt] 或 [leb_le] 提供提取指令。它们不会出现在程序中，
    只会出现在无需提取的证明里。 *)

(** 你或许会想到用同样的方式处理 [( + )]，但那是错误的：

      Parameter ocaml_plus : int -> int -> int.
      Extract Inlined Constant ocaml_plus => "( + )".
      Axiom ocaml_plus_plus: forall a b c: int,
        ocaml_plus a b = c <-> Abs a + Abs b = Abs c.

    前两行没有问题：OCaml 中确实存在 [+] 函数，且其类型也确实是 [int -> int -> int]。

    但 [ocaml_plus_plus] 不可靠。据此你可以证明：

      Abs max_int + Abs max_int = Abs (ocaml_plus max_int max_int)

    这在 OCaml 中因【溢出|Overflow】而并不成立。

*)

(** 在 [Perm] 一章中，我们证明了若干定理，表明布尔运算符能够反映在命题中。
    下面我们对 [int] 和 [Z] 的比较运算也做同样的处理。 *)

Lemma int_ltb_reflect : forall x y, reflect (Abs x < Abs y) (ltb x y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. apply ltb_lt.
Qed.

Lemma int_leb_reflect : forall x y, reflect (Abs x <= Abs y) (leb x y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. apply leb_le.
Qed.

Lemma Z_eqb_reflect : forall x y, reflect (x = y) (Z.eqb x y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. apply Z.eqb_eq.
Qed.

Lemma Z_ltb_reflect : forall x y, reflect (x < y) (Z.ltb x y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. apply Z.ltb_lt.
Qed.

Lemma Z_leb_reflect : forall x y, reflect (x <= y) (Z.leb x y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. apply Z.leb_le.
Qed.

Lemma Z_gtb_reflect : forall x y, reflect (x > y) (Z.gtb x y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. rewrite Z.gtb_ltb. rewrite Z.gt_lt_iff. apply Z.ltb_lt.
Qed.

Lemma Z_geb_reflect : forall x y, reflect (x >= y) (Z.geb x y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. rewrite Z.geb_leb. rewrite Z.ge_le_iff. apply Z.leb_le.
Qed.

(** 现在我们升级 [bdall]，使其支持 [Z] 和 [int]。 *)

Hint Resolve
     int_ltb_reflect int_leb_reflect
     Z_eqb_reflect Z_ltb_reflect Z_leb_reflect Z_gtb_reflect Z_geb_reflect
  : bdestruct.

Ltac bdestruct_guard:=
  match goal with
  | |- context [ if Nat.eqb ?X ?Y then _ else _] => bdestruct (Nat.eqb X Y)
  | |- context [ if Nat.ltb ?X ?Y then _ else _] => bdestruct (Nat.ltb X Y)
  | |- context [ if Nat.leb ?X ?Y then _ else _] => bdestruct (Nat.leb X Y)
  | |- context [ if Z.eqb ?X ?Y then _ else _] => bdestruct (Z.eqb X Y)
  | |- context [ if Z.ltb ?X ?Y then _ else _] => bdestruct (Z.ltb X Y)
  | |- context [ if Z.leb ?X ?Y then _ else _] => bdestruct (Z.leb X Y)
  | |- context [ if Z.gtb ?X ?Y then _ else _] => bdestruct (Z.gtb X Y)
  | |- context [ if Z.geb ?X ?Y then _ else _] => bdestruct (Z.geb X Y)
  | |- context [ if ltb ?X ?Y then _ else _] => bdestruct (ltb X Y)
  | |- context [ if leb ?X ?Y then _ else _] => bdestruct (leb X Y)
  end.

Ltac bdall :=
  repeat (simpl; bdestruct_guard; try lia; auto).

(* ################################################################# *)
(** * 提取后的插入排序 *)

(** 现在我们可以用 [int] 编写插入排序并将其提取出来了： *)

Fixpoint ins_int (i : int) (l : list int) :=
  match l with
  | [] => [i]
  | h :: t => if leb i h then i :: h :: t else h :: ins_int i t
  end.

Fixpoint sort_int (l : list int) : list int :=
  match l with
  | [] => []
  | h :: t => ins_int h (sort_int t)
  end.

Recursive Extraction sort_int.

(** 同样，要让这次提取有意义，我们需要证明 [sort_int] 是一个排序算法。
    我们可以沿用 [Sort] 一章中的技术。特别地，[lia] 支持 [Z]，
    因此我们无需为 [int] 公理化并证明多余的引理，就能直接享受自动化带来的便利。 *)

Inductive sorted : list int -> Prop :=
| sorted_nil:
    sorted []
| sorted_1: forall x,
    sorted [x]
| sorted_cons: forall x y l,
    Abs x <= Abs y -> sorted (y :: l) -> sorted (x :: y :: l).

Hint Constructors sorted : core.

(** **** 练习： 3 stars，标准 (sort_int_correct) *)

(** 请改写你在 [Sort] 一章中对 [insertion_sort_correct] 的解答，以证明
    [sort_int] 的正确性。注意，诸如 [<=?] 的记法指代 [nat] 的比较运算，
    因此在证明中你可能需要做相应调整。 *)

Theorem sort_int_correct : forall (al : list int),
    Permutation al (sort_int al) /\ sorted (sort_int al).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 提取后的二叉搜索树 *)

(** 我们可以用 [int] 类型的键重新实现【二叉搜索树|Binary Search Tree】（BST）。 *)

Definition key := int.

Inductive tree (V : Type) : Type :=
  | E : tree V
  | T : tree V -> key -> V -> tree V -> tree V.

Arguments E {V}.
Arguments T {V}.

Definition empty_tree {V : Type} : tree V := E.

Fixpoint lookup {V : Type} (default : V) (x : key) (t : tree V) : V :=
  match t with
  | E => default
  | T l k v r => if ltb x k then lookup default x l
                else if ltb k x then lookup default x r
                     else v
  end.

Fixpoint insert {V : Type} (x : key) (v : V) (t : tree V) : tree V :=
  match t with
  | E => T E x v E
  | T l y v' r => if ltb x y then T (insert x v l) y v' r
                 else if ltb y x then T l y v' (insert x v r)
                      else T l x v r
  end.

Fixpoint elements_aux {V : Type}
         (t : tree V) (acc : list (key * V)) : list (key * V) :=
  match t with
  | E => acc
  | T l k v r => elements_aux l ((k, v) :: elements_aux r acc)
  end.

Definition elements {V : Type} (t : tree V) : list (key * V) :=
  elements_aux t [].

Theorem lookup_empty : forall (V : Type) (default : V) (k : key),
    lookup default k empty_tree = default.
Proof. auto. Qed.

(** **** 练习： 1 star，标准 (lookup_insert_eq) *)
Theorem lookup_insert_eq :
  forall (V : Type) (default : V) (t : tree V) (k : key) (v : V),
    lookup default k (insert k v t) = v.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (lookup_insert_neq) *)
Theorem lookup_insert_neq :
  forall (V : Type) (default : V) (t : tree V) (k k' : key) (v : V),
    k <> k' -> lookup default k' (insert k v t) = lookup default k' t.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，标准，可选 (int_elements) *)

(** 将 [BST] 的定义移植到以 [int] 为键的树上，并重新证明 [elements] 的各项性质。
    欢迎将你的解答发给我们，以便收入本书！ *)

(** [] *)

(** 现在请在 IDE 中查看提取结果： *)

Extract Inductive prod => "( * )"  [ "( , )" ]. (* 原生提取二元组 *)
Recursive Extraction empty_tree insert lookup elements.

(* ################################################################# *)
(** * 性能测试 *)

(** 下面我们来测试二叉搜索树的性能。首先，将其提取到一个 OCaml 文件中： *)

Extraction "searchtree.ml" empty_tree insert lookup elements.

(** 其次，在与本文件（[Extract.v]）相同的目录下，你可以找到文件 [test_searchtree.ml]。
    可以使用以下命令在 OCaml 交互式顶层（toplevel）中运行它：

# #use "searchtree.ml";;
# #use "test_searchtree.ml";;

在一台配备 2.9 GHz Intel Core i9 的现代机器上，输出如下：

Insert and lookup 1000000 random integers in .889566 seconds.
Insert and lookup 20000 random integers in 0.009918 seconds.
Insert and lookup 20000 consecutive integers in 2.777335 seconds.

上述执行使用的是【字节码解释器|Bytecode Interpreter】。使用【原生编译器|Native Compiler】
可以获得更好的性能：

$ ocamlopt -c searchtree.mli searchtree.ml
$ ocamlopt searchtree.cmx -open Searchtree test_searchtree.ml -o test_searchtree
$ ./test_searchtree

在同一台机器上，输出如下：

Insert and lookup 1000000 random integers in 0.488973 seconds.
Insert and lookup 20000 random integers in 0.003237 seconds.
Insert and lookup 20000 consecutive integers in 0.387535 seconds.
*)

(** 当然，连续整数下性能大幅下降的原因在于，二叉搜索树在此类负载下会退化到最坏情况：
    耗时从对数时间变为线性时间。我们需要【平衡搜索树|Balanced Search Tree】
    来实现对数时间。[Redblack] 一章将完成这一工作。 *)

(* 2026-12-11 18:07 *)
