(** * Maps: 全映射与偏映射 *)

(** 本章篇幅简短，定义了两种映射：【全映射|Total Map】包含一个【默认|Default】
    元素，当查找的键不存在时返回该元素；【偏映射|Partial Map】则返回一个 [option]
    来表示查找成功或失败。后续章节将使用映射来验证其他数据结构。 *)

From Stdlib Require Import Bool.
From Stdlib Require Import FunctionalExtensionality.
From VFA Require Import Perm.

(* ################################################################# *)
(** * 全映射 *)

(** 第一卷的 [Lists] 一章曾使用键值对列表来实现映射。在这里，我们改用
    函数来实现映射。函数支持对映射进行【外延|Extensional】处理：若两个映射将各键对应到
    相同的值，则它们相等。我们不必担心列表带来的问题，例如重复的键或列表中键值对的顺序等，
    因此涉及映射的证明会更加简单。

    直观上，类型 [A] 上的全映射【就是】一个函数，可用于查找键并产生类型 [A] 的值。
    为简单起见，我们映射中的键采用自然数。 *)

Definition total_map (A : Type) : Type := nat -> A.

(** 给定一个默认元素，函数 [t_empty] 产生一个空全映射；无论将该映射应用于
    哪个标识符，它都返回该默认元素。 *)

Definition t_empty {A : Type} (v : A) : total_map A :=
  (fun _ => v).

(** 更有趣的是 [update] 函数。与之前一样，它接受一个映射 [m]、一个键 [x]
    和一个值 [v]，返回一个新映射，将 [x] 对应到 [v]，而将其他所有键保持与 [m] 相同的
    对应结果。 *)

Definition t_update {A : Type}
           (m : total_map A) (x : nat) (v : A) : total_map A :=
  fun x' => if x =? x' then v else m x'.

(** 这个定义是高阶编程的一个好例子。[t_update] 函数接受一个【函数|Function】[m]，
    并产生一个新函数 [fun x' => ...]，其行为与所需的映射一致。

    例如，我们可以按如下方式构造一个将 [id] 映射到 [bool] 的映射，其中 [Id 3] 映射到
    [true]，其他所有键映射到 [false]： *)

Definition examplemap :=
  t_update (t_update (t_empty false) 1 false) 3 true.

(** 至此全映射的定义就完成了。注意，我们无需定义 [find] 操作，因为它就是函数应用！ *)

Example update_example1 : examplemap 0 = false.
Proof. reflexivity. Qed.

Example update_example2 : examplemap 1 = false.
Proof. reflexivity. Qed.

Example update_example3 : examplemap 2 = false.
Proof. reflexivity. Qed.

Example update_example4 : examplemap 3 = true.
Proof. reflexivity. Qed.

(** 为了在后续章节中使用映射，我们需要若干关于映射行为的基本事实。即使不做
    以下习题，也请务必透彻理解这些引理的陈述！（部分证明需要用到
    [functional_extensionality] 公理，该公理在 [Logic] 一章中有讨论。） *)

(** **** 练习： 1 star，标准 (t_apply_empty)

    空映射对所有键都返回其默认元素： *)
Lemma t_apply_empty:  forall A x v, @t_empty A v x = v.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准 (t_update_eq)

    若我们将映射 [m] 中键 [x] 的值更新为新值 [v]，再在更新后的映射中查找 [x]，
    则会得到 [v]： *)

Lemma t_update_eq : forall A (m: total_map A) x v,
  (t_update m x v) x = v.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (t_update_neq)

    若我们更新映射 [m] 中键 [x1] 的值，再在所得映射中查找一个【不同的】键 [x2]，
    则会得到与在 [m] 中查找相同的结果： *)

Theorem t_update_neq : forall (X:Type) v x1 x2
                         (m : total_map X),
  x1 <> x2 ->
  (t_update m x1 v) x2 = m x2.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准 (t_update_shadow)

    若我们先将映射 [m] 中键 [x] 的值更新为 [v1]，再用同一键 [x] 和另一个值 [v2]
    再次更新，则所得映射的行为（应用于任意键时给出的结果）与仅对 [m] 执行第二次
    [update] 得到的更简单映射完全相同： *)

Lemma t_update_shadow : forall A (m: total_map A) v1 v2 x,
    t_update (t_update m x v1) x v2
  = t_update m x v2.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准 (t_update_same)

    若更新映射时为键 [x] 赋予其在 [m] 中已有的相同值，则结果等于 [m]： *)

Theorem t_update_same : forall X x (m : total_map X),
  t_update m x (m x) = m.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准 (t_update_permute)

    若对映射 [m] 中的两个不同键执行更新，则更新的先后顺序无关紧要。 *)

Theorem t_update_permute : forall (X:Type) v1 v2 x1 x2
                             (m : total_map X),
  x2 <> x1 ->
    (t_update (t_update m x2 v2) x1 v1)
  = (t_update (t_update m x1 v1) x2 v2).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 偏映射 *)

(** 元素类型为 [A] 的偏映射就是元素类型为 [option A]、默认元素为 [None] 的全映射。 *)

Definition partial_map (A : Type) := total_map (option A).

Definition empty {A : Type} : partial_map A :=
  t_empty None.

Definition update {A : Type}
           (m : partial_map A) (x : nat) (v : A) : partial_map A :=
  t_update m x (Some v).

(** 我们可以轻松地将关于全映射的所有基本引理提升到偏映射上。 *)

Lemma apply_empty : forall A x, @empty A x = None.
Proof.
  intros. unfold empty. rewrite t_apply_empty.
  reflexivity.
Qed.

Lemma update_eq : forall A (m: partial_map A) x v,
  (update m x v) x = Some v.
Proof.
  intros. unfold update. rewrite t_update_eq.
  reflexivity.
Qed.

Theorem update_neq : forall (X:Type) v x1 x2
                       (m : partial_map X),
  x2 <> x1 ->
  (update m x2 v) x1 = m x1.
Proof.
  intros X v x1 x2 m H.
  unfold update. rewrite t_update_neq; auto.
Qed.

Lemma update_shadow : forall A (m: partial_map A) v1 v2 x,
  update (update m x v1) x v2 = update m x v2.
Proof.
  intros A m v1 v2 x1. unfold update. rewrite t_update_shadow.
  reflexivity.
Qed.

Theorem update_same : forall X v x (m : partial_map X),
  m x = Some v ->
  update m x v = m.
Proof.
  intros X v x m H. unfold update. rewrite <- H.
  apply t_update_same.
Qed.

Theorem update_permute : forall (X:Type) v1 v2 x1 x2
                                (m : partial_map X),
  x2 <> x1 ->
    (update (update m x2 v2) x1 v1)
  = (update (update m x1 v1) x2 v2).
Proof.
  intros X v1 v2 x1 x2 m. unfold update.
  apply t_update_permute.
Qed.

(* 2026-12-11 18:07 *)
