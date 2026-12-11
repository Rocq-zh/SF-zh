(** * Priqueue: 优先队列 *)

(** 【优先队列|Priority Queue】是一种【抽象数据类型|Abstract Data Type】，提供以下操作：

  - [ empty: priqueue ]
  - [ insert: key -> priqueue -> priqueue ]
  - [ delete_max: priqueue -> option (key * priqueue) ]

  其核心思想是能够找出（并移除）优先级最高的元素。优先队列在以下领域均有应用：
  - 离散事件模拟：优先级最高的事件是预定时间最早的事件。模拟一个事件会在未来调度新的事件。
  - 排序：【堆排序|Heap Sort】将所有元素放入优先队列，再逐一取出。
  - 计算几何：【凸包|Convex Hull】等算法会用到优先队列。
  - 图算法：求最短路径的 Dijkstra 算法使用优先队列。

  我们将讨论【可合并|Mergeable】优先队列，它多了一个操作：

  - [ merge: priqueue -> priqueue -> priqueue ]

  优先队列的经典数据结构是「【堆|Heap】」，即一种平衡二叉树，其中任意节点的键都
  【大于】其下方所有节点的键。使用堆时，[empty] 为常数时间，[insert] 和
  [delete_max] 为 logN 时间。但 [merge] 需要 NlogN 时间，因为必须将一个队列中
  的所有元素取出，再逐个插入另一个队列。

  实现优先队列的另一种方式是使用【平衡二叉搜索树|Balanced Binary Search Tree】
  （如【红黑树|Red-Black Tree】）；同样，[empty] 为常数时间，[insert] 和
  [delete_max] 为 logN 时间，而 [merge] 需要 NlogN 时间，因为必须将一个队列中
  的所有元素取出并插入另一个队列。

  在【Binom】章中，我们将探讨一种算法，其中 [empty] 为常数时间，[insert]、
  [delete_max] 和 [merge] 均为 logN 时间。

  而在【本】章中，我们将考虑一种简单得多（也慢得多）的实现，它使用无序列表，其中：
   - [empty] 为常数时间
   - [insert] 为常数时间
   - [delete_max] 为线性时间
   - [merge] 为线性时间

*)

(* ################################################################# *)
(** * 模块签名

    这是一个键为自然数的正确优先队列实现的「【签名|Signature】」。用 [nat] 作为键类型
 有点愚蠢，因为比较函数 Nat.ltb 的耗时与数值大小呈线性关系！但你已经在 [Extract]
 一章中见过如何在支持高效比较的键类型上定义这类算法，因此在本章（以及 [Binom] 一章）
 中，我们暂不考虑单次比较的耗时。 *)

From VFA Require Import Perm.

Module Type PRIQUEUE.
  Parameter priqueue: Type.
  Definition key := nat.

  Parameter empty: priqueue.
  Parameter insert: key -> priqueue -> priqueue.
  Parameter delete_max: priqueue -> option (key * priqueue).
  Parameter merge: priqueue -> priqueue -> priqueue.

  Parameter priq: priqueue -> Prop.
  Parameter Abs: priqueue -> list key -> Prop.
  Axiom can_relate:  forall p, priq p -> exists al, Abs p al.
  Axiom abs_perm: forall p al bl,
   priq p -> Abs p al -> Abs p bl -> Permutation al bl.
  Axiom  empty_priq: priq empty.
  Axiom empty_relate:  Abs empty nil.
  Axiom insert_priq: forall k p, priq p -> priq (insert k p).
  Axiom insert_relate:
        forall p al k, priq p -> Abs p al -> Abs (insert k p) (k::al).
  Axiom delete_max_None_relate:
        forall p, priq p -> (Abs p nil <-> delete_max p = None).
  Axiom delete_max_Some_priq:
      forall p q k, priq p -> delete_max p = Some(k,q) -> priq q.
  Axiom delete_max_Some_relate:
  forall (p q: priqueue) k (pl ql: list key), priq p ->
   Abs p pl ->
   delete_max p = Some (k,q) ->
   Abs q ql ->
   Permutation pl (k::ql) /\ Forall (ge k) ql.
  Axiom merge_priq: forall p q, priq p -> priq q -> priq (merge p q).
  Axiom merge_relate:
    forall p q pl ql al,
       priq p -> priq q ->
       Abs p pl -> Abs q ql -> Abs (merge p q) al ->
       Permutation al (pl++ql).
End PRIQUEUE.

(** 请花些时间思考这是否是正确的【规约|Specification】！一如既往，若规约本身有误，
    则「正确性」证明也就没有多大用处。
*)

(* ################################################################# *)
(** * 实现 *)

Module List_Priqueue <: PRIQUEUE.

(** 现在我们需要为所有这些 [Parameters] 提供 [Definitions]，并为所有这些 [Axioms]
  证明 [Theorems]，使 [Module] 中的值与 [Module Type] 中的类型匹配。若在提供完
  所有内容之前就尝试执行 [End List_Priqueue]，就会报错。取消下面一行的注释试试看！
*)

(* End List_Priqueue. *)

(* ================================================================= *)
(** ** 预备工作 *)

(** 这是 Selection.v 中 [select] 函数的副本，只不过取出的是最大元素而非最小元素： *)

Fixpoint select (i: nat) (l: list nat) : nat * list nat :=
match l with
|  nil => (i, nil)
|  h::t => if i >=? h
               then let (j, l') := select i t in (j, h::l')
               else let (j,l') := select h t in (j, i::l')
end.

(** **** 练习： 3 stars，标准 (select_perm_and_friends) *)

Lemma select_perm: forall i l,
  let (j,r) := select i l in
   Permutation (i::l) (j::r).
Proof. (* 复制你在 Selection.v 中的证明，并修改一个字符。 *)
intros i l; revert i.
induction l; intros; simpl in *.
(* 在这里填写 *) Admitted.

Lemma select_biggest_aux:
  forall i al j bl,
    Forall (fun x => j >= x) bl ->
    select i al = (j,bl) ->
    j >= i.
Proof. (* 复制你在 Selection.v 中 [select_smallest_aux] 的证明并加以修改。 *)
(* 在这里填写 *) Admitted.

Theorem select_biggest:
  forall i al j bl, select i al = (j,bl) ->
     Forall (fun x => j >= x) bl.
Proof. (* 复制你在 Selection.v 中 [select_smallest] 的证明并加以修改。 *)
intros i al; revert i; induction al; intros; simpl in *.
(* 在这里填写 *) admit.
bdestruct (i >=? a).
*
destruct (select i al) eqn:?H.
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 程序 *)

Definition key := nat.

Definition priqueue := list key.

Definition empty : priqueue := nil.
Definition insert  (k: key)(p: priqueue) := k::p.
Definition delete_max (p: priqueue) :=
  match p with
  | i::p' => Some (select i p')
  | nil => None
  end.
Definition merge (p q: priqueue) : priqueue := p++q.

(* ################################################################# *)
(** * 优先队列上的谓词 *)

(* ================================================================= *)
(** ** 表示不变式 *)

(** 在这种以无序列表实现的优先队列中，【表示不变式|Representation Invariant】是平凡的。 *)

Definition priq (p: priqueue) := True.

(** 【抽象关系|Abstraction Relation】同样是平凡的。 *)

Inductive Abs':  priqueue -> list key -> Prop :=
Abs_intro: forall p, Abs' p p.

Definition Abs := Abs'.

(* ================================================================= *)
(** ** 抽象关系的合理性检查 *)

Lemma can_relate : forall p, priq p -> exists al, Abs p al.
Proof.
  intros. exists p; constructor.
Qed.

(** 当 [Abs] 关系断言「优先队列 [p] 包含元素 [al]」时，它可以按任意顺序列出这些元素。
   它甚至可以将 [p] 关联到两个不同的列表 [al] 和 [bl]，只要其中一个是另一个的
   【排列|Permutation】即可。 *)

Lemma abs_perm: forall p al bl,
   priq p -> Abs p al -> Abs p bl -> Permutation al bl.
Proof.
intros.
inv H0. inv H1. apply Permutation_refl.
Qed.

(* ================================================================= *)
(** ** 队列操作的刻画 *)

Lemma empty_priq: priq empty.
Proof. constructor. Qed.

Lemma empty_relate:  Abs empty nil.
Proof. constructor. Qed.

Lemma insert_priq: forall k p, priq p -> priq (insert k p).
Proof. intros; constructor. Qed.

Lemma insert_relate:
    forall p al k, priq p -> Abs p al -> Abs (insert k p) (k::al).
Proof. intros. unfold insert. inv H0. constructor. Qed.

Lemma delete_max_Some_priq:
      forall p q k, priq p -> delete_max p = Some(k,q) -> priq q.
Proof. constructor. Qed.

(** **** 练习： 2 stars，标准 (simple_priq_proofs) *)

Lemma delete_max_None_relate:
  forall p, priq p ->
      (Abs p nil <-> delete_max p = None).
Proof.
(* 在这里填写 *) Admitted.

Lemma delete_max_Some_relate:
  forall (p q: priqueue) k (pl ql: list key), priq p ->
   Abs p pl ->
   delete_max p = Some (k,q) ->
   Abs q ql ->
   Permutation pl (k::ql) /\ Forall (ge k) ql.
Proof.
(* 在这里填写 *) Admitted.

Lemma merge_priq:
  forall p q, priq p -> priq q -> priq (merge p q).
Proof. intros. constructor. Qed.

Lemma merge_relate:
    forall p q pl ql al,
       priq p -> priq q ->
       Abs p pl -> Abs q ql -> Abs (merge p q) al ->
       Permutation al (pl++ql).
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

End List_Priqueue.

(* 2026-12-11 18:07 *)
