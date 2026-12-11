(** * Multiset: 用多重集验证插入排序 *)

(** 我们在 [Sort] 中为 [sorted] 给出的【规约|Specification】部分基于
    【排列|Permutation】，这使我们能够表达「排序只重排列表元素，不增删任何元素」
    这一想法。

    另一种表达方式是使用多重集，又称【口袋|Bag】。【集合|Set】类似于列表，
    但元素顺序无关紧要，且不允许出现重复元素。也就是说，一个元素要么【在】
    集合中，要么不在，但不能在集合中出现多次。【多重集|Multiset】放宽了这一限制：
    同一个元素可以在多重集中出现多次。元素在多重集中出现的次数称为该元素的
    【重数|Multiplicity】。 *)

(** 例如：

    - [{1, 2}] 是一个集合，与集合 [{2, 1}] 相同。

    - [[1; 1; 2]] 是一个列表，与列表 [[2; 1; 1]] 不同。

    - [{1, 1, 2}] 是一个多重集，与多重集 [{2, 1, 1}] 相同。

    在本章中，我们将探讨如何用多重集来规约有序性。 *)

From Stdlib Require Import Strings.String.  (* 用于人工评分 *)
From Stdlib Require Import FunctionalExtensionality.
From VFA Require Import Perm.
From VFA Require Import Sort.

(* ################################################################# *)
(** * 多重集 *)

(** 我们将多重集表示为函数：若 [m] 是一个多重集，则 [m n] 表示 [n] 在 [m]
    中的重数。由于我们排序的是自然数列表，多重集的类型应为 [nat -> nat]，
    输入是值，输出是其重数。为避免混淆 [nat] 的这两种用途，我们引入一个同义词
    [value]。 *)

Definition value := nat.

Definition multiset := value -> nat.

(** 空多重集 [empty] 对每个值的重数均为 [0]。 *)

Definition empty : multiset :=
  fun x => 0.

(** 多重集 [singleton v] 仅包含 [v]，且恰出现一次。 *)

Definition singleton (v: value) : multiset :=
  fun x => if x =? v then 1 else 0.

(** 两个多重集的【并集|Union】是它们的【逐点|Pointwise】之和。 *)

Definition union (a b : multiset) : multiset :=
  fun x => a x + b x.

(** **** 练习： 1 star，标准 (union_assoc) *)

(** 证明多重集的并集满足结合律。

    要证明两个多重集相等，需使用 [Logic] 中介绍的【函数外延性|Functional Extensionality】
    公理。在下面的证明开头，我们使用 Coq 的 [extensionality] 策略来应用该公理。 *)

Lemma union_assoc: forall a b c : multiset,
   union a (union b c) = union (union a b) c.
Proof.
  intros.
  extensionality x.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (union_comm) *)

(** 证明多重集的并集满足交换律。 *)

Lemma union_comm: forall a b : multiset,
   union a b = union b a.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (union_swap) *)

(** 证明嵌套并集中的多重集可以交换位置。
    若使用前两条引理，则无需用到 [extensionality]。 *)

Lemma union_swap : forall a b c : multiset,
    union a (union b c) = union b (union a c).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 注意，这并非多重集的高效实现，我们不会将其用于对性能要求较高的程序。
    但此处使用多重集是为了编写规约，而非编写程序。我们不打算构造庞大的多重集，
    只需借助它们来验证【插入排序|Insertion Sort】等算法。因此，这种低效并不是问题。 *)

(* ################################################################# *)
(** * 排序的规约 *)

(** 排序算法必须将元素重排为一个全序列表。借助多重集，这一要求可以重新表述为：
    算法必须生成一个【具有相同值多重集】的列表，且该列表必须是全序的。
    我们来形式化这一想法。 *)

(** 列表的【内容|Contents】是指它所包含的元素，不考虑顺序。函数 [contents]
    将列表的内容提取为一个多重集。 *)

Fixpoint contents (al: list value) : multiset :=
  match al with
  | [] => empty
  | a :: bl => union (singleton a) (contents bl)
  end.

(** [Sort] 中的插入排序程序 [sort] 保持列表的内容不变。下面是一个例子： *)

Example sort_pi_same_contents:
  contents (sort [3;1;4;1;5;9;2;6;5;3;5]) = contents [3;1;4;1;5;9;2;6;5;3;5].
Proof.
  extensionality x.
  repeat (destruct x; try reflexivity).
  (* 为什么这样可行？请去掉 [repeat]，逐步执行试试。 *)
Qed.

(** 排序算法必须保持内容不变，并使列表按全序排列。 *)

Definition is_a_sorting_algorithm' (f: list nat -> list nat) := forall al,
    contents al = contents (f al) /\ sorted (f al).

(** 该定义与 [Sort] 中的 [is_a_sorting_algorithm] 类似，只是这里用
    [contents] 替代了 [Permutation]。 *)

(* ################################################################# *)
(** * 插入排序的验证 *)

(** 接下来的一系列练习将引导你使用多重集验证插入排序。 *)

(** **** 练习： 3 stars，标准 (insert_contents) *)

(** 证明插入排序的 [insert] 函数生成的内容，与直接将待插入元素添加到表头所得的内容相同。

    请使用归纳法。若利用前面关于 [union] 的引理，则无需使用 [extensionality]。 *)

Lemma insert_contents: forall x l,
     contents (insert x l) = contents (x :: l).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (sort_contents) *)

(** 证明插入排序保持内容不变。请使用归纳法，并利用 [insert_contents]。 *)

Theorem sort_contents: forall l,
    contents l = contents (sort l).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (insertion_sort_correct) *)

(** 完成正确性证明！ *)

Theorem insertion_sort_correct :
  is_a_sorting_algorithm' sort.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (permutations_vs_multiset)

    比较你对 [insert_perm, sort_perm] 的证明与对 [insert_contents, sort_contents]
    的证明。哪组证明更简单？

      - [ ] 使用排列更简单
      - [ ] 使用多重集更简单
      - [ ] 差不多

   抛开「难度」不论，你更偏好哪种方式，或觉得哪种更容易思考？
      - [ ] 排列
      - [ ] 多重集

   请在每个列表的一个方框中填入 X。 *)

(* 不要修改下面这行： *)
Definition manual_grade_for_permutations_vs_multiset : option (nat*string) := None.

(** [] *)

(* ################################################################# *)
(** * 排列规约与多重集规约的等价性 *)

(** 我们已经给出了两种排序规约：一种基于排列（[is_a_sorting_algorithm]），
    另一种基于多重集（[is_a_sorting_algorithm']）。这两种规约实际上是等价的，
    这也将是本章的最终定理。

    它们之所以等价，原因之一在于排列与多重集密切相关。我们将首先证明：

        Permutation al bl <-> contents al = contents bl

    正向证明相对容易，但反向证明却出乎意料地困难。
 *)

(* ================================================================= *)
(** ** 正向证明 *)

(** **** 练习： 3 stars，标准 (perm_contents) *)

(** 正向证明较为容易。请对 [Permutation al bl] 的【证据|Evidence】施归纳： *)

Lemma perm_contents: forall al bl : list nat,
    Permutation al bl -> contents al = contents bl.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 反向证明（进阶） *)

(** 反向证明出乎意料地困难。此证明思路归功于 Zhong Sheng Hu。
    前三条引理用于证明第四条。别忘了必须显式展开 [union]、[singleton] 和 [empty]
    才能访问它们的定义。 *)

(** **** 练习： 2 stars，高级 (contents_nil_inv) *)
Lemma contents_nil_inv : forall l, (forall x, 0 = contents l x) -> l = nil.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级 (contents_cons_inv) *)
Lemma contents_cons_inv : forall l x n,
    S n = contents l x ->
    exists l1 l2,
      l = l1 ++ x :: l2
      /\ contents (l1 ++ l2) x = n.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，高级 (contents_insert_other) *)
Lemma contents_insert_other : forall l1 l2 x y,
    y <> x -> contents (l1 ++ x :: l2) y = contents (l1 ++ l2) y.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级 (contents_perm) *)
Lemma contents_perm: forall al bl,
    contents al = contents bl -> Permutation al bl.
Proof.
  intros al bl H0.
  assert (H: forall x, contents al x = contents bl x).
  { rewrite H0. auto. }
  clear H0.
  generalize dependent bl.
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 主定理 *)

(** 两个方向均已证毕，我们现在可以确立多重集与排列之间的对应关系。 *)

(** **** 练习： 1 star，标准 (same_contents_iff_perm) *)

(** 利用 [contents_perm]（即便你尚未证明它）和 [perm_contents]，
    快速证明下一条定理。 *)

Theorem same_contents_iff_perm: forall al bl,
    contents al = contents bl <-> Permutation al bl.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 因此，这两种规约是等价的。 *)

(** **** 练习： 2 stars，标准 (sort_specifications_equivalent) *)

Theorem sort_specifications_equivalent: forall sort,
    is_a_sorting_algorithm sort <-> is_a_sorting_algorithm' sort.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 这意味着我们可以根据便利程度，自由选择排列或多重集来验证排序算法。 *)

(* 2026-12-11 18:07 *)
