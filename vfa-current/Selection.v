(** * Selection: 选择排序 *)

(** 若你记不清【选择排序|Selection Sort】或已经很久没见过它，可以查阅维基百科或任意
    标准教材；[Sort] 中给出了一些参考书目。 *)

(** 我们在 [Sort] 中为排序算法制定的规约同样可以用于验证选择排序。选择排序程序本身也很
    有趣：在 Coq 中编写它，会促使我们探索一种让 Coq 确信函数能够终止的新技术。 *)

(** 关于效率的两点说明：

    - 与插入排序类似，选择排序的运行时间为二次时间。但选择排序通常比插入排序执行多得多的
      比较操作，因此对于小规模输入，插入排序往往更胜一筹。若交换元素的代价远高于比较元素
      的代价，选择排序可能会优于插入排序，但这并不适用于函数式列表。

    - 你真正绝对不该使用的是【冒泡排序|Bubble Sort】。「用冒泡排序就走错路了。」人人都该知道
      这一点！请看这段权威表态的视频：
        {https://www.youtube.com/watch?v=k4RRi_ntQc8&t=34} *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From VFA Require Import Perm.
Hint Constructors Permutation : core.
From Stdlib Require Export List.  (* 用于涉及 [List.length] 的练习 *)

(* ################################################################# *)
(** * 选择排序程序 *)

(** 在 Coq 中为列表编写选择排序比插入排序更具挑战性。首先，我们编写一个辅助函数来选出最小的
    元素。 *)

(* [select x l] 的结果为 [(y, l')]，其中 [y] 是 [x :: l] 中的最小元素，
   而 [l'] 是 [x :: l] 中所有剩余的元素。 *)
Fixpoint select (x: nat) (l: list nat) : nat * list nat :=
  match l with
  | [] => (x, [])
  | h :: t =>
    if x <=? h
    then let (j, l') := select x t
         in (j, h :: l')
    else let (j, l') := select h t
         in (j, x :: l')
  end.

(** 选择排序应当反复提取最小元素，并将结果组成一个列表。但下面尝试给出的定义会失败： *)

Fail Fixpoint selsort (l : list nat) : list nat :=
  match l with
  | [] => []
  | x :: r => let (y, r') := select x r
            in y :: selsort r'
  end.

(** Coq 拒绝了 [selsort]，因为它不满足 Coq 的终止性要求。问题在于 [selsort] 中的递归
    调用并非【结构递减|Structurally Decreasing】：调用处的实参 [r'] 未必是原始输入 [l] 的更小
    组成部分。事实上，[select] 返回的列表可能并非如此。例如，[select 1 [0; 2]] 的结果是
    [(0, [1; 2])]，但 [[1; 2]] 并不是 [[0; 2]] 的一部分。 *)

(** 解决这个问题有多种方法。一种编程模式是提供【燃料|Fuel】：即一个在算法中仅用于限制
    递归深度的额外参数。下面的参数 [n] 就是燃料。当它减到 [0] 时，递归便会终止。 *)

Fixpoint selsort (l : list nat) (n : nat) : list nat :=
  match l, n with
  | _, O => []  (* 燃料耗尽 *)
  | [], _ => []
  | x :: r, S n' => let (y, r') := select x r
                  in y :: selsort r' n'
end.

(** 若燃料耗尽，就会得到错误的输出。 *)

Example out_of_fuel: selsort [3;1;4;1;5] 3 <> [1;1;3;4;5].
Proof.
  simpl. intro. discriminate.
Qed.

(** 不过多给一些燃料并没有问题。 *)

Example extra_fuel: selsort [3;1;4;1;5] 10 = [1;1;3;4;5].
Proof.
  simpl. reflexivity.
Qed.

(** 恰好够用的燃料量就是输入列表的长度。因此我们如此定义 [selection_sort]： *)

Definition selection_sort (l : list nat) : list nat :=
  selsort l (length l).

Example sort_pi :
  selection_sort [3;1;4;1;5;9;2;6;5;3;5] = [1;1;2;3;3;4;5;5;5;6;9].
Proof.
  unfold selection_sort.
  simpl. reflexivity.
Qed.

(* ################################################################# *)
(** * 正确性证明 *)

(** 我们首先复述 [Sort] 中关于正确排序算法的规约：它将元素重排为一个全序列表。 *)

Inductive sorted: list nat -> Prop :=
 | sorted_nil: sorted []
 | sorted_1: forall i, sorted [i]
 | sorted_cons: forall i j l, i <= j -> sorted (j :: l) -> sorted (i :: j :: l).

Hint Constructors sorted : core.

Definition is_a_sorting_algorithm (f: list nat -> list nat) := forall al,
    Permutation al (f al) /\ sorted (f al).

(** 在下面的练习中，你将证明选择排序是一个正确的排序算法。你不妨记录下已经证明的引理，以便
    在后续步骤中发现可以使用它们的地方。 *)

(** 根据你在【《软件基础》】中的学习路径，你可能已经有一段时间没有处理过二元组了。下面简要
    回顾如何用 [destruct] 将二元组拆分为各个分量。后续的许多证明中都需要用到类似技巧。 *)
Example pairs_example : forall (a c x : nat) (b d l : list nat),
    (a, b) = (let (c, d) := select x l in (c, d)) ->
    (a, b) = select x l.
Proof.
  intros. destruct (select x l) as [c' d'] eqn:E. auto.
Qed.

(** **** 练习： 2 stars，标准 (select_perm) *)

(** 证明 [select] 返回其输入的一个排列。请对 [l] 进行归纳。在 [Perm] 末尾定义的 [inv]
    策略会派上用场，[eauto] 策略则有助于为 [perm_trans] 寻找实例化。 *)

Lemma select_perm: forall x l y r,
    select x l = (y, r) -> Permutation (x :: l) (y :: r).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (select_rest_length) *)

(** 证明 [select] 返回的列表具有正确的长度。若利用 [select_perm]，则无需归纳即可完成
    证明。 *)

Lemma select_rest_length : forall x l y r,
    select x l = (y, r) -> length l = length r.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (selsort_perm) *)

(** 证明若提供足够的燃料，[selsort] 会产生一个排列。请对 [n] 进行归纳。 *)

Lemma selsort_perm: forall n l,
    length l = n -> Permutation l (selsort l n).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (selection_sort_perm) *)

(** 证明 [selection_sort] 会产生一个排列。 *)

Lemma selection_sort_perm: forall l,
    Permutation l (selection_sort l).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (select_fst_leq) *)

(** 证明 [select x _] 的第一个分量不大于 [x]。请对 [al] 进行归纳。 *)

Lemma select_fst_leq: forall al bl x y,
    select x al = (y, bl) ->
    y <= x.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 为了表示将一个数与整个列表进行比较的概念，我们引入一个新记法： *)

Definition le_all x xs := Forall (fun y => x <= y) xs.
Hint Unfold le_all : core.
Infix "<=*" := le_all (at level 70, no associativity).

(** **** 练习： 1 star，标准 (le_all__le_one) *)

(** 证明若 [y] 不大于 [lst] 中的任何元素，且 [n] 在 [lst] 中，则 [y] 不大于 [n]。提示：
    标准库中关于 [Forall] 和 [In] 的定理会让证明变得很简单。 *)

Lemma le_all__le_one : forall lst y n,
    y <=* lst -> In n lst -> y <= n.
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (select_smallest) *)

(** 证明 [select _ _] 的第一个分量不大于第二个分量中的任何元素。请对 [al] 进行归纳。 *)

Lemma select_smallest: forall al bl x y,
    select x al = (y, bl) ->
    y <=* bl.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (select_in) *)

(** 证明 [select] 返回的元素必为其输入中的某个元素。请对 [al] 进行归纳。 *)

Lemma select_in : forall al bl x y,
    select x al = (y, bl) ->
    In y (x :: al).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (cons_of_small_maintains_sort) *)

(** 证明只要待添加元素足够小且提供的燃料足够多，将该元素添加到经选择排序后的列表头部，仍能
    保持有序性。此处无需归纳。 *)

Lemma cons_of_small_maintains_sort: forall bl y n,
    n = length bl ->
    y <=* bl ->
    sorted (selsort bl n) ->
    sorted (y :: selsort bl n).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (selsort_sorted) *)

(** 证明当提供足够燃料时，[selsort] 会产生一个有序列表。请对 [n] 进行归纳。此证明会用到
    前面的几个引理。 *)

Lemma selsort_sorted : forall n al,
    length al = n -> sorted (selsort al n).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (selection_sort_sorted) *)

(** 证明 [selection_sort] 会产生一个有序列表。 *)

Lemma selection_sort_sorted : forall al,
    sorted (selection_sort al).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (selection_sort_is_correct) *)

(** 完成正确性证明！ *)

Theorem selection_sort_is_correct :
  is_a_sorting_algorithm selection_sort.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 非结构递归函数 *)

(** 上文我们通过燃料构造了一个结构上递归的 [selsort] 版本，使 Coq 认可其终止性。燃料
    在每次调用时递减，直至归零。由于燃料参数是结构递减的，Coq 接受了这个定义，但这使得
    [selsort] 的实现及关于它的证明变得复杂。

    Coq 提供了 [Function] 命令，它实现了与燃料类似的思想，但不要求函数定义是结构上递归的。
    相反，该函数会被注解上一个在每次递归调用时递减的【度量|Measure】。为了启用此类注解，我们
    需要加载一个库。 *)

From Stdlib Require Import Recdef.  (* 使用 [measure] 特性所需 *)

(** 现在我们可以在 [selsort] 的定义上添加 [measure] 注解，告诉 Coq 每次递归调用都会
    减小 [l] 的长度： *)

Function selsort' l {measure length l} :=
  match l with
  | [] => []
  | x :: r => let (y, r') := select x r
            in y :: selsort' r'
end.

(** [measure] 注解接受两个形参：一个度量函数和一个参数名。上例中，函数是 [length]，
    参数是 [l]。该函数应用于参数时必须返回 [nat]。随后，Coq 会要求我们证明在每次递归调用中，
    将 [length] 应用于 [l] 所得的值确实在递减。 *)

Proof.
  intros l x r HL y r' Hsel.
  apply select_rest_length in Hsel. inv Hsel. simpl. lia.
Defined.

(** 该证明必须以 [Defined] 而非 [Qed] 结尾，从而确保函数体能够用于计算。例如，下面的
    单元测试可以通过；但若把 [Defined] 改成 [Qed]，你会看到它卡住了。 *)

Example selsort'_example : selsort' [3;1;4;1;5;9;2;6;5] = [1;1;2;3;4;5;5;6;9].
Proof. reflexivity. Qed.

(** [Function] 命令借助自动生成的辅助函数 [selsort'_terminate] 完成了 [selsort'] 的定义。
    在证明中展开它们中的任何一个都没有用处： *)

Print selsort'.
Print selsort'_terminate.

(** 相反，无论何时想要展开或化简 [selsort']，现在都应当使用 [Function] 命令自动定义的
    [selsort'_equation] 进行改写： *)

Check selsort'_equation.

(** **** 练习： 1 star，标准 (selsort'_perm) *)

(** 提示：采用与 [selsort_perm] 相同的概略。在我们的解答中，只需改动一行。 *)

Lemma selsort'_perm : forall n l,
    length l = n -> Permutation l (selsort' l).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (cons_of_small_maintains_sort') *)

(** 提示：采用与 [cons_of_small_maintains_sort'] 相同的概略。在我们的解答中，只需改动
    一行。 *)

Lemma cons_of_small_maintains_sort': forall bl y,
    y <=* bl ->
    sorted (selsort' bl) ->
    sorted (y :: selsort' bl).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (selsort'_sorted) *)

(** 提示：采用与 [selsort_sorted] 相同的概略。在我们的解答中，只需做三处小改动。 *)

Lemma selsort'_sorted : forall n al,
    length al = n -> sorted (selsort' al).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (selsort'_is_correct) *)

(** 完成正确性证明！ *)

Theorem selsort'_is_correct :
  is_a_sorting_algorithm selsort'.
Proof. (* 在这里填写 *) Admitted.

(** [] *)


(* ################################################################# *)
(** * 使用多重集的选择排序（选读） *)

(** 本节依赖于 [Multiset]。 *)

From VFA Require Import Multiset.

(** 让我们用多重集而非排列来证明 [selection_sort] 的正确性。以下练习及其证明由 William Ma
    贡献。 *)

(** **** 练习： 3 stars，标准，可选 (select_contents) *)

Lemma select_contents : forall al bl x y,
  select x al = (y, bl) ->
  union (singleton x) (contents al) = union (singleton y) (contents bl).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准，可选 (selection_sort_contents) *)

Lemma selection_sort_contents : forall n l,
  length l = n ->
  contents l = contents (selection_sort l).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，可选 (sorted_iff_sorted) *)

Lemma sorted_iff_sorted : forall l, sorted l <-> Sort.sorted l.
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准，可选 (selection_sort_correct') *)

Theorem selection_sort_correct' :
  is_a_sorting_algorithm' selection_sort.
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(* 2026-12-11 18:07 *)
