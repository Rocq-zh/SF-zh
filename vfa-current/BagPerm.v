(** * BagPerm:  使用口袋的插入排序 *)

(** 我们已经见过如何使用 [Permutation] 为排序算法等针对「容器」的算法给出规约。
    除了使用【排列|Permutation】，另一种规约这类算法的方式是使用我们在
    [Lists] 中引入的【口袋|Bag】（也称【多重集|Multiset】）。
    由值组成的【集合|Set】就像一个不含重复元素且不计顺序的列表。
    而【多重集】则像一个可以包含重复元素且不计顺序的列表。
    对于集合，最主要的查询是某个给定元素是否出现在其中；而对于口袋，
    最主要的查询则是某个给定元素在其中出现了【多少】次。 *)

From Stdlib Require Import Strings.String. (* 用于人工评分 *)
From Stdlib Require Import Setoid Morphisms.
From VFA Require Import Perm.
From VFA Require Import Sort.

(** 为了使本章更加自洽完整，我们重述 [Lists] 中的关键定义。 *)
Definition bag := list nat.

Fixpoint count (v:nat) (s:bag) : nat :=
  match s with
  | nil => 0
  | h :: t =>
      (if h =? v then 1 else 0) + count v t
  end.

(** 若两个口袋中每个可能元素的副本数量都相同，则称它们是【等价|Equivalent】的。 *)

Definition bag_eqv (b1 b2: bag) : Prop :=
  forall n, count n b1 = count n b2.

(** **** 练习： 2 stars，标准 (bag_eqv_properties) *)

(* 很容易证明 [bag_eqv] 是一个等价关系。 *)

Lemma bag_eqv_refl : forall b, bag_eqv b b.
Proof.
(* 在这里填写 *) Admitted.

Lemma bag_eqv_sym: forall b1 b2, bag_eqv b1 b2 -> bag_eqv b2 b1.
Proof.
(* 在这里填写 *) Admitted.

Lemma bag_eqv_trans: forall b1 b2 b3, bag_eqv b1 b2 -> bag_eqv b2 b3 -> bag_eqv b1 b3.
Proof.
(* 在这里填写 *) Admitted.

(** 下面这个小引理在几处地方会很有用。 *)

Lemma bag_eqv_cons : forall x b1 b2, bag_eqv b1 b2 -> bag_eqv (x::b1) (x::b2).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 正确性 *)

(** 排序算法必须将元素重新排列为一个全序列表。不过，让我们换一种说法：
    该算法必须生成一个【包含相同值多重集】的列表，且该列表必须是全序的。 *)

Definition is_a_sorting_algorithm' (f: list nat -> list nat) :=
  forall al, bag_eqv al (f al) /\ sorted (f al).

(** **** 练习： 3 stars，标准 (insert_bag)

    首先，证明辅助引理 [insert_bag]，它在下方证明 [sort_bag] 时会派上用场。
    你需要通过归纳法来完成证明。 *)

Lemma insert_bag: forall x l, bag_eqv (x::l) (insert x l).
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (sort_bag)

    现在证明排序操作保持口袋内容不变。 *)
Theorem sort_bag: forall l, bag_eqv l (sort l).
(* 在这里填写 *) Admitted.
(** [] *)

(** 现在我们将它们整合起来。 *)

Theorem insertion_sort_correct:
  is_a_sorting_algorithm' sort.
Proof.
split. apply sort_bag. apply sort_sorted.
Qed.

(** **** 练习： 1 star，标准 (permutations_vs_multiset)

    将你对 [insert_perm, sort_perm] 的证明与对 [insert_bag, sort_bag]
    的证明进行比较。哪组证明更简单？

      - [ ] 使用排列更简单，
      - [ ] 使用多重集更简单，
      - [ ] 差不多。

   抛开「难度」不谈，你更喜欢哪一种，或者觉得哪一种更容易思考？
      - [ ] 排列，或者
      - [ ] 多重集。

   请在每个列表中勾选一个方框（在方框内填入 X）。 *)
(* 不要修改下面这行： *)
Definition manual_grade_for_permutations_vs_multiset : option (nat*string) := None.
(** [] *)

(* ################################################################# *)
(** * 排列与多重集 *)

(** 【插入排序|Insertion Sort】的这两种规约是等价的。
    原因之一在于排列和多重集紧密相关。我们将要证明：

       [Permutation al bl <-> bag_eqv al bl.] *)

(** **** 练习： 3 stars，标准 (perm_bag)

    正向的证明非常直接，只需对 [Permutation] 的证据进行归纳： *)
Lemma perm_bag:
  forall al bl : list nat,
   Permutation al bl -> bag_eqv al bl.
(* 在这里填写 *) Admitted.
(** [] *)

(** 另一方向 [bag_eqv al bl -> Permutation al bl] 的证明则出人意料地困难。
    此处的证明思路归功于 Zhong Sheng Hu。
    前三个引理将用于证明第四个引理。 *)

(** **** 练习： 2 stars，高级 (bag_nil_inv) *)
Lemma bag_nil_inv : forall b, bag_eqv [] b -> b = [].
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级 (bag_cons_inv) *)
Lemma bag_cons_inv : forall l x n,
    S n = count x l ->
    exists l1 l2,
      l = l1 ++ x :: l2
      /\ count x (l1 ++ l2) = n.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，高级 (count_insert_other) *)
Lemma count_insert_other : forall l1 l2 x y,
    y <> x -> count y (l1 ++ x :: l2) = count y (l1 ++ l2).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级 (bag_perm) *)
Lemma bag_perm:
  forall al bl, bag_eqv al bl -> Permutation al bl.
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 主定理：多重集与排列的等价性 *)
Theorem bag_eqv_iff_perm:
  forall al bl, bag_eqv al bl <-> Permutation al bl.
Proof.
  intros. split. apply bag_perm. apply perm_bag.
Qed.

(** 因此，无论你采用排列法还是多重集法来证明排序算法，结果都是等价的。 *)

Corollary sort_specifications_equivalent:
    forall sort, is_a_sorting_algorithm sort <->  is_a_sorting_algorithm' sort.
Proof.
  unfold is_a_sorting_algorithm, is_a_sorting_algorithm'.
  split; intros;
  destruct (H al); split; auto;
  apply bag_eqv_iff_perm; auto.
Qed.

(** $Date$ *)

(* 2026-12-11 18:07 *)
