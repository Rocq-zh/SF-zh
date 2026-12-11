(** * Sort: 插入排序 *)

(** 多种算法（【快速排序|Quicksort】、【归并排序|Mergesort】、【堆排序|Heapsort】等）
    均可在期望 O(N log N) 时间内完成排序。但对于较小规模的输入，像【插入排序|Insertion Sort】
    这样简单的二次时间算法实际上可能更快。它不仅更易于实现，也更易于验证。 *)

(** 若你已记不清插入排序，或很久未曾接触，可查阅维基百科或任意标准教材，例如：

    - Sedgewick 与 Wayne 所著【《算法（第 4 版）》】（Addison Wesley，2011）
      第 2.0 节与第 2.1 节；或

    - Cormen、Leiserson 与 Rivest 所著【《算法导论（第 3 版）》】（MIT Press，2009）
      第 2.1 节。 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From VFA Require Import Perm.

(* ################################################################# *)
(** * 插入排序程序 *)

(** 插入排序通常以操作数组的【指令式|Imperative】程序呈现，但将其写成操作
    【链表|Linked List】的函数式程序同样可行。 *)

(* [insert i l] 将 [i] 插入到列表 [l] 中有序的位置。
   【前置条件|Precondition】：[l] 是有序的。 *)
Fixpoint insert (i : nat) (l : list nat) :=
  match l with
  | [] => [i]
  | h :: t => if i <=? h then i :: h :: t else h :: insert i t
  end.

Fixpoint sort (l : list nat) : list nat :=
  match l with
  | [] => []
  | h :: t => insert h (sort t)
  end.

Example sort_pi :
  sort [3;1;4;1;5;9;2;6;5;3;5]
  = [1;1;2;3;3;4;5;5;5;6;9].
Proof. simpl. reflexivity. Qed.

(** Sedgewick/Wayne 与 Cormen/Leiserson/Rivest 未曾提及的是，基于数组与交换的
    排序模型并非世间唯一的选择。我们编写的是【函数式程序|Functional Program】，
    其中序列（通常）表示为链表，且我们【不会】以破坏性方式向链表中拼接元素。 *)

(** 与函数式列表一贯的特性相同，[sort] 的输出可能与输入共享内存。例如： *)

Compute insert 7 [1; 3; 4; 8; 12; 14; 18].
(* = [1; 3; 4; 7; 8; 12; 14; 18] *)

(** 该列表的【表尾|Tail】 [12 :: 14 :: 18 :: []] 未被 [insert] 算法改动或重建。
    【表头|Head】 [1 :: 3 :: 4 :: 7 :: ...] 包含由 [insert] 构造的新节点。
    若没有其他数据结构仍指向旧列表的前三个节点 [1 :: 3 :: 4 :: ...]，它们很可能会被
    【垃圾回收|Garbage Collection】。因此，在这一典型情形下：

     - 时间开销 = 4X

     - 空间开销 = (4-3)Y = Y

    其中 X 与 Y 为常数，与表尾长度无关。Y 表示单个列表节点所占字节数：通常为 2 至
    4 个字，具体取决于实现如何处理【构造子|Constructor】标签。我们写作 (4-3)，
    意指构造了四个列表节点，同时有三个旧列表节点进入可垃圾回收状态。

    我们不会证明这类关于时间与空间开销的性质，但它们确实成立，且应当始终铭记于心。 *)

(* ################################################################# *)
(** * 正确性规约 *)

(** 排序算法必须将元素重新排列为一个【全序|Totally Ordered】的列表。在 Coq 中，
    有多种方式可以形式化表达这一思想。其中一种是使用【归纳定义的|Inductively Defined】
    关系，其含义如下： *)

(**
    - 空列表是有序的。

    - 任意单元素列表都是有序的。

    - 任意两个相邻元素必须处于正确的顺序。 *)

Inductive sorted : list nat -> Prop :=
| sorted_nil :
    sorted []
| sorted_1 : forall x,
    sorted [x]
| sorted_cons : forall x y l,
    x <= y -> sorted (y :: l) -> sorted (x :: y :: l).

Hint Constructors sorted : core.

(** 上述定义或许并非最直观的。另一种可能更熟悉的定义是：列表中任意两个元素
    （无论是否相邻）都应处于正确的顺序。我们来尝试将其形式化。

    我们可以从列表 [lst] 的【索引|Index】角度出发，规定：对任意有效索引 [i] 与 [j]，
    若 [i < j]，则 [index lst i <= index lst j]，其中 [index lst n] 表示 [lst] 中
    索引为 [n] 的元素。遗憾的是，这一思路的形式化过程颇为繁琐，因为 Coq 中实现
    [index] 的函数必须是【全函数|Total Function】：即使索引超出列表范围，也必须返回
    某个结果。Coq 【标准库|Standard Library】提供了两个此类函数： *)

Check nth : forall A : Type, nat -> list A -> A -> A.
Check nth_error : forall A : Type, list A -> nat -> option A.

(** 这两个函数以不同方式确保全函数性：

    - [nth] 额外接受一个类型为 [A] 的【实参|Argument】（即【默认|Default】值），
      在索引越界时返回该值；而

    - [nth_error] 在索引位于范围内时返回 [Some v]，否则返回 [None]（表示错误）。

    若使用 [nth]，我们必须保证索引位于范围内： *)

Definition sorted'' (al : list nat) := forall i j,
    i < j < length al ->
    nth i al 0 <= nth j al 0.

(** 此处默认值（这里是 0）的选取无关紧要，因为对我们传入的 [i] 与 [j] 而言，
    它永远不会被返回。

    若使用 [nth_error]，我们必须添加额外的【前件|Antecedent】： *)

Definition sorted' (al : list nat) := forall i j iv jv,
    i < j ->
    nth_error al i = Some iv ->
    nth_error al j = Some jv ->
    iv <= jv.

(** 此处，每次调用 [nth_error] 均返回 [Some] 结果这一事实，已隐含了 [i] 与
    [j] 的有效性。 *)

(** 这三种【有序性|Sortedness】定义都很合理。在实践中，[sorted'] 比 [sorted'']
    更易于使用，因为它无需提及 [length] 函数；而 [sorted] 最为简便，因为它完全无需
    涉及索引。 *)

(** 借助 [sorted]，我们来规定正确排序算法的【规约|Specification】： *)

Definition is_a_sorting_algorithm (f: list nat -> list nat) := forall al,
    Permutation al (f al) /\ sorted (f al).

(** 若 [f al] 满足 [sorted]，且是其输入的【排列|Permutation】，则函数 [f]
    是一个正确的排序算法。 *)

(* ################################################################# *)
(** * 正确性证明 *)

(** 在以下练习中，你将证明插入排序的正确性。 *)

(** **** 练习： 3 stars，标准 (insert_sorted) *)

(* 证明插入操作保持有序性。请使用 [Perm] 中定义的【策略|Tactic】
   [bdestruct]。 *)

Lemma insert_sorted:
  forall a l, sorted l -> sorted (insert a l).
Proof.
  intros a l S. induction S; simpl.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (sort_sorted) *)

(** 使用 [insert_sorted]，证明插入排序会使列表有序。 *)

Theorem sort_sorted: forall l, sorted (sort l).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (insert_perm) *)

(** 以下引理很快会作为【辅助引理|Helper Lemma】派上用场。请充分利用
    [Permutation] 库中的有用定理。 *)

Lemma insert_perm: forall x l,
    Permutation (x :: l) (insert x l).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (sort_perm) *)

(** 使用 [insert_perm]，证明 [sort] 是输入的一个排列。 *)

Theorem sort_perm: forall l, Permutation l (sort l).
Proof.
(* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (insertion_sort_correct) *)

(** 完成正确性证明！ *)

Theorem insertion_sort_correct:
    is_a_sorting_algorithm sort.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 验证规约（进阶） *)

(** 你可以证明程序满足某份规约，但如何证明你写下的规约本身是正确的呢？事实上，
    你无法做到这一点。规约存在于你的脑海中，是一项非形式化的需求。正如 Alan Perlis
    所调侃的：「人无法通过形式化手段从非形式化走向形式化。」

    不过，增强对规约信心的一种方式，是以两种不同方式表述规约，再证明二者等价。 *)

(** **** 练习： 4 stars，高级 (sorted_sorted') *)
Lemma sorted_sorted': forall al, sorted al -> sorted' al.

(** 提示：不要对列表 [al] 做归纳，而是对 [al] 的有序性做归纳。该证明颇具技巧，
    你可能需要思考如何切入，并尝试一两种不同的思路。 *)
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级 (sorted'_sorted) *)
Lemma sorted'_sorted : forall al, sorted' al -> sorted al.
Proof.
(** 这里无法对列表的有序性做归纳，因为 [sorted'] 并非【归纳谓词|Inductive Predicate】。
    但这一证明的技巧性不如上一个。 *)
(* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 从替代规约证明正确性（选做） *)

(** 根据程序规约写法不同，正确性证明的难度可能会大相径庭。我们已经看到谓词 [sorted]
    与 [sorted'] 是等价的。然而，直接从 [sorted'] 证明插入排序的正确性要困难得多。

    不妨一试！我们所知的最佳证明核心依赖于辅助引理 [nth_error_insert]，因此你可以
    先证明它，并且可能还需要其他辅助引理。也许你能找到更简洁的方法！

    在这些证明中，请勿使用 [sorted_sorted']、[sorted'_sorted]、[insert_sorted]
    或 [sort_sorted]。否则就违背了本练习的初衷！ *)

(** **** 练习： 5 stars，标准，可选 (insert_sorted') *)

Lemma nth_error_insert : forall l a i iv,
    nth_error (insert a l) i = Some iv ->
    a = iv \/ exists i', nth_error l i' = Some iv.
Proof.
(* 在这里填写 *) Admitted.

Lemma insert_sorted':
  forall a l, sorted' l -> sorted' (insert a l).
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

Theorem sort_sorted': forall l, sorted' (sort l).
Proof.
  induction l.
  - unfold sorted'. intros. destruct i; inv H0.
  - simpl. apply insert_sorted'. auto.
Qed.

(** 若你完成了上述证明，便会注意到：尽管 [sorted al <-> sorted' al]，但 [insert_sorted]
    的证明相比 [insert_sorted'] 要轻松得多。因此，假设有人要求你证明 [sort_sorted']，
    与其直接证明，不如先设计谓词 [sorted]，再分别证明 [sort_sorted] 与 [sorted_sorted']，
    这样会容易得多。

    由此可得的启示是：【函数规约的不同表述方式，会导致正确性证明的难度产生巨大差异】。 *)


(* 2026-12-11 18:07 *)
