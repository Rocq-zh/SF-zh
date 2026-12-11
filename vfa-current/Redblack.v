(** * Redblack: 红黑树 *)

(** 【红黑树|Red-Black Tree】是一种【平衡|Balanced】【二叉搜索树|Binary Search Tree】
    （BST）。保持树的平衡能确保各操作的最坏情况运行时间为对数级，而非线性级。 *)

(** 本章采用 Okasaki 的红黑树算法。若你不记得或已有一段时间未接触该算法，
    可阅读以下任一文献：

    - Red-Black Trees in a Functional Setting，作者 Chris Okasaki。
      《Journal of Functional Programming》，9(4):471-477，1999 年 7 月。
      获取地址：{https://doi.org/10.1017/S0956796899003494}。
      归档地址：
      {https://web.archive.org/web/20070926220746/http://www.eecs.usma.edu/webs/people/okasaki/jfp99.ps}。

    - 《Purely Functional Data Structures》，作者 Chris Okasaki，第 3.3 节，
      Cambridge University Press，1998 年。

    你也可以查阅维基百科或其他标准教材，但它们往往采用不同的【指令式|Imperative】实现。 *)

(** 本章基于 Coq 标准库模块 [MSetRBT]，其文档位于
    [https://coq.inria.fr/distrib/current/stdlib/Coq.MSets.MSetRBT.html]。
    该模块的设计决策详见以下论文：

    - Efficient Verified Red-Black Trees，作者 Andrew W. Appel，
      2011 年 9 月。获取地址：
      {http://www.cs.princeton.edu/~appel/papers/redblack.pdf}。 *)

Set Warnings "-undo-batch-mode".
From Stdlib Require Import String.
From Stdlib Require Import FunctionalExtensionality.
From Stdlib Require Import ZArith.
From VFA Require Import Perm.
From VFA Require Import Extract.
Open Scope Z_scope.

(* ################################################################# *)
(** * 实现 *)

(** 我们使用在 [Extract] 中公理化的 [int] 类型作为键类型。 *)
Definition key := int.

Inductive color := Red | Black.

Inductive tree (V : Type) : Type :=
| E : tree V
| T : color -> tree V -> key -> V -> tree V -> tree V.

Arguments E {V}.
Arguments T {V}.

Definition empty_tree (V : Type) : tree V :=
  E.

(** 红黑树的 [lookup] 实现与 BST 的 [lookup] 完全相同，
    只是构造子 [T] 多了一个被忽略的 [color] 分量。 *)

Fixpoint lookup {V : Type} (d : V) (x: key) (t : tree V) : V :=
  match t with
  | E => d
  | T _ tl k v tr => if ltb x k then lookup d x tl
                    else if ltb k x then lookup d x tr
                         else v
  end.

(** 这里不再解释 [insert] 算法；若想了解细节，请阅读 Okasaki 的著作。
    事实上，你几乎无需理解该算法本身，也能跟上下面的验证过程。它使用了
    [balance] 和 [ins] 两个辅助函数：

    - [ins] 沿树向下递归寻找插入位置，与 BST 的 [insert] 算法大体相同。

    - [balance] 在回溯途中负责重新平衡这棵树。 *)

Definition balance
           {V : Type} (c : color) (t1 : tree V) (k : key) (vk : V)
           (t2 : tree V) : tree V :=
  match c with
  | Red => T Red t1 k vk t2
  | _ => match t1 with
        | T Red (T Red a x vx b) y vy c =>
            T Red (T Black a x vx b) y vy (T Black c k vk t2)
        | T Red a x vx (T Red b y vy c) =>
            T Red (T Black a x vx b) y vy (T Black c k vk t2)
        | _ => match t2 with
              | T Red (T Red b y vy c) z vz d =>
	          T Red (T Black t1 k vk b) y vy (T Black c z vz d)
              | T Red b y vy (T Red c z vz d)  =>
	          T Red (T Black t1 k vk b) y vy (T Black c z vz d)
              | _ => T Black t1 k vk t2
              end
        end
  end.

Fixpoint ins {V : Type} (x : key) (vx : V) (t : tree V) : tree V :=
  match t with
  | E => T Red E x vx E
  | T c a y vy b => if ltb x y then balance c (ins x vx a) y vy b
                   else if ltb y x then balance c a y vy (ins x vx b)
                        else T c a x vx b
  end.

Definition make_black {V : Type} (t : tree V) : tree V :=
  match t with
  | E => E
  | T _ a x vx b => T Black a x vx b
  end.

Definition insert {V : Type} (x : key) (vx : V) (t : tree V) :=
  make_black (ins x vx t).

(** [elements] 的实现与 BST 相同，只是忽略颜色。 *)

Fixpoint elements_aux {V : Type} (t : tree V) (acc: list (key * V))
  : list (key * V) :=
  match t with
  | E => acc
  | T _ l k v r => elements_aux l ((k, v) :: elements_aux r acc)
  end.

Definition elements {V : Type} (t : tree V) : list (key * V) :=
  elements_aux t [].

(** Sedgewick 提出了【左倾红黑树|Left-Leaning Red-Black Tree】，
    其 [balance] 函数更简单，但【表示不变式|Representation Invariant】更复杂。
    他这样设计是为了简化正确性证明：[balance] 函数中的情况更少，
    因此证明 [balance] 正确性时【分类讨论|Case Analysis】的情况也更少。
    但正如你即将看到的，我们关于 [balance] 的证明将采用自动化分类讨论，
    所以根本不在乎有多少种情况！ *)

(* ################################################################# *)
(** * 分类讨论自动化 *)

(** 在验证红黑树实现的正确性之前，我们先热身一下，
    证明任意 [insert] 的结果都是一棵非空树。 *)

Lemma ins_not_E : forall (V : Type) (x : key) (vx : V) (t : tree V),
    ins x vx t <> E.
Proof.
  intros. destruct t; simpl.
  discriminate.

  (* 我们对最顶层的情况 [ltb x k] 执行 [destruct]。这里可以用
     [destruct] 而非 [bdestruct]，因为我们不需要知道 [x < k] 还是 [x >= k]。 *)

  destruct (ltb x k).
  unfold balance.

  (* 好大一个目标！这个目标的证明从对颜色做模式匹配开始。 *)

  destruct c.
  discriminate.

  (* 又一个 [match]，这次是对树匹配。 *)

  destruct (ins x vx t1).

  (* 再一个对树的 [match]。 *)

  destruct t2.
  discriminate.

  (* 还是一个 [match]。这种模式值得自动化。下面这条策略会在当前目标是
     对颜色或树的 [match] 时自动应用 [destruct]。 *)

  match goal with
  | |- match ?c with Red => _ | Black => _  end <> _ => destruct c
  | |- match ?t with E => _ | T _ _ _ _ _ => _ end  <> _=> destruct t
  end.

  (* 让我们重复应用该策略。 *)

  repeat
    match goal with
    | |- match ?c with Red => _ | Black => _  end <> _ => destruct c
    | |- match ?t with E => _ | T _ _ _ _ _ => _ end  <> _=> destruct t
    end.

  (* 现在化简到了一个基本情况。 *)

  discriminate.

  (* 又一个基本情况。我们同样可以匹配这类目标。 *)

  match goal with
  | |- T _ _ _ _ _ <> E => discriminate
  end.

  (* 让我们重新开始证明，将上述自动化纳入其中。 *)

Abort.

Lemma ins_not_E : forall (V : Type) (x : key) (vx : V) (t : tree V),
    ins x vx t <> E.
Proof.
  intros. destruct t; simpl.
  - discriminate.
  - unfold balance.
    repeat
      match goal with
      | |- (if ?x then _ else _) <> _ => destruct x
      | |- match ?c with Red => _ | Black => _  end <> _=> destruct c
      | |- match ?t with E => _ | T _ _ _ _ _ => _ end  <> _=> destruct t
      | |- T _ _ _ _ _ <> E => discriminate
      end.
Qed.

(** 这种分类讨论自动化将在后续开发中非常有用。 *)

(* ################################################################# *)
(** * BST 不变式 *)

(** 红黑树的 BST 不变式与 [SearchTree] 中定义的普通 BST 基本相同。
    我们只需忽略每个节点的颜色，并将键从 [nat] 改为 [int]。 *)

(** 当树 [t] 中的每个 [(k, v)] 节点都满足 [P k v] 时，[ForallT P t] 成立。 *)

Fixpoint ForallT {V : Type} (P: int -> V -> Prop) (t : tree V) : Prop :=
  match t with
  | E => True
  | T c l k v r => P k v /\ ForallT P l /\ ForallT P r
  end.

Inductive BST {V : Type} : tree V -> Prop :=
| ST_E : BST E
| ST_T : forall (c : color) (l : tree V) (k : key) (v : V) (r : tree V),
    ForallT (fun k' _ => (Abs k') < (Abs k)) l ->
    ForallT (fun k' _ => (Abs k') > (Abs k)) r ->
    BST l ->
    BST r ->
    BST (T c l k v r).

Lemma empty_tree_BST : forall (V : Type), BST (@empty_tree V).
Proof.
  unfold empty_tree. constructor.
Qed.

(** 让我们证明 [insert] 保持 BST 不变式，即： *)

Theorem insert_BST : forall (V : Type) (t : tree V) (v : V) (k : key),
    BST t ->
    BST (insert k v t).
Abort.

(** 这需要不少工作，但自动化会帮上大忙。 *)

(** 首先证明：若一棵非空树本是 BST，则其平衡后的版本也是 BST： *)

Lemma balance_BST: forall (V : Type) (c : color) (l : tree V) (k : key)
                     (v : V) (r : tree V),
    ForallT (fun k' _ => (Abs k') < (Abs k)) l ->
    ForallT (fun k' _ => (Abs k') > (Abs k)) r ->
    BST l ->
    BST r ->
    BST (balance c l k v r).
Proof.
  intros V c l k v r PL PR BL BR. unfold balance.

  repeat
    match goal with
    | |- BST (match ?c with Red => _ | Black => _ end)  => destruct c
    | |- BST (match ?t with E => _ | T _ _ _ _ _ => _ end)  => destruct t
    end.

  (* 还剩 58 种情况。 *)

  - constructor. assumption. assumption. assumption. assumption.
  - constructor; auto.
  - constructor; auto.
  - (* 现在树变大了，证明也随之复杂起来。 *)
    constructor; auto.

    + simpl in *. repeat split.
      (* 引入模式 [?] 表示让 Coq 自动选择名称。 *)
      destruct PR as [? _]. lia.

    + simpl in *. repeat split.
      * inv BR. simpl in *. destruct H5 as [? _]. lia.
      * inv BR. simpl in *. destruct H5 as [_ [? _]]. auto.
      * inv BR. simpl in *. destruct H5 as [_ [_ ?]]. auto.

    + constructor; auto.

    + inv BR. inv H7. constructor; auto.

  - constructor; auto.

  - (* 还剩 53 种情况。这样下去要写很久…… *)

Abort.

(** 让我们利用刚才的发现来编写自动化脚本。每当遇到形如

    ForallT _ (T _ _ _ _ _)

    的子目标，就可以将其拆分。每当遇到形如

    BST (T _ _ _ _ _)

    的假设，就可以对其反演。对于形如

    ForallT _ (T _ _ _ _ _)

    的假设，则可以先化简再解构。其实化简并非必需，Coq 无需化简即可直接解构。
    其余部分似乎都能用 [constructor]、[auto] 和 [lia] 解决。
    来看看这样能走多远…… *)

Lemma balance_BST: forall (V : Type) (c : color) (l : tree V) (k : key)
                     (v : V) (r : tree V),
    ForallT (fun k' _ => (Abs k') < (Abs k)) l ->
    ForallT (fun k' _ => (Abs k') > (Abs k)) r ->
    BST l ->
    BST r ->
    BST (balance c l k v r).
Proof.
  intros. unfold balance.

  repeat
    match goal with
    |  H: ForallT _ (T _ _ _ _ _) |- _ => destruct H as [? [? ?] ]
    |  H: BST (T _ _ _ _ _) |- _ => inv H
    |  |- BST (T _ _ _ _ _) => constructor
    |  |- BST (match ?c with Red => _ | Black => _ end)  => destruct c
    |  |- BST (match ?t with E => _ | T _ _ _ _ _ => _ end)  => destruct t
    |  |- ForallT _ (T _ _ _ _ _) => repeat split
    end;
    auto; try lia.

(** 还剩 41 种情况。没能消掉更多子目标，多少有些令人失望。
    我们来看看卡在哪里了。

    剩下所有子目标似乎都是要证明子树全部节点满足某个不等式。例如，
    第一个子目标可以由以下假设推出：

    ForallT (fun (k' : int) (_ : V) => Abs k' > Abs k0) r2
    Abs k1 < Abs k0

    其他子目标也类似。 *)

Abort.

(** 为了继续推进，我们可以先建立几个辅助引理。 *)

Lemma ForallT_imp : forall (V : Type) (P Q : int -> V -> Prop) t,
    ForallT P t ->
    (forall k v, P k v -> Q k v) ->
    ForallT Q t.
Proof.
  induction t; intros.
  - auto.
  - destruct H as [? [? ?]]. repeat split; auto.
Qed.

Lemma ForallT_greater : forall (V : Type) (t : tree V) (k k0 : key),
    ForallT (fun k' _ => Abs k' > Abs k) t  ->
    Abs k > Abs k0 ->
    ForallT (fun k' _ => Abs k' > Abs k0) t.
Proof.
  intros. eapply ForallT_imp; eauto.
  intros. simpl in H1. lia.
Qed.

Lemma ForallT_less : forall (V : Type) (t : tree V) (k k0 : key),
    ForallT (fun k' _ => Abs k' < Abs k) t  ->
    Abs k < Abs k0 ->
    ForallT (fun k' _ => Abs k' < Abs k0) t.
Proof.
  intros; eapply ForallT_imp; eauto.
  intros. simpl in H1. lia.
Qed.

(** 现在可以继续自动化这个证明了。 *)

Lemma balance_BST: forall (V : Type) (c : color) (l : tree V) (k : key)
                     (v : V) (r : tree V),
    ForallT (fun k' _ => (Abs k') < (Abs k)) l ->
    ForallT (fun k' _ => (Abs k') > (Abs k)) r ->
    BST l ->
    BST r ->
    BST (balance c l k v r).
Proof.
  intros. unfold balance.

  repeat
    match goal with
    |  H: ForallT _ (T _ _ _ _ _) |- _ => destruct H as [? [? ?] ]
    |  H: BST (T _ _ _ _ _) |- _ => inv H
    |  |- BST (T _ _ _ _ _) => constructor
    |  |- BST (match ?c with Red => _ | Black => _ end)  => destruct c
    |  |- BST (match ?t with E => _ | T _ _ _ _ _ => _ end)  => destruct t
    |  |- ForallT _ (T _ _ _ _ _) => repeat split
    end;
    auto; try lia.

  (* [all: t] 会将策略 [t] 应用到每一个子目标。 *)
  all: try eapply ForallT_greater; try eapply ForallT_less; eauto; try lia.
Qed.

(** **** 练习： 2 stars，标准 (balanceP) *)

(** 证明 [balance] 保持 [ForallT P]。请使用包含 [match goal] 和/或 [all:] 的证明自动化。 *)

Lemma balanceP : forall (V : Type) (P : key -> V -> Prop) (c : color) (l r : tree V)
                   (k : key) (v : V),
    ForallT P l ->
    ForallT P r ->
    P k v ->
    ForallT P (balance c l k v r).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (insP) *)

(** 证明 [ins] 保持 [ForallT P]。提示：对 [t] 进行归纳，并使用前一个引理。
    此处无需自动化分类讨论。 *)

Lemma insP : forall (V : Type) (P : key -> V -> Prop) (t : tree V) (k : key) (v : V),
    ForallT P t ->
    P k v ->
    ForallT P (ins k v t).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (ins_BST) *)

(** 证明 [ins] 维持 [BST] 性质。对 [t] 进行归纳，无需任何自动化分类讨论。 *)

Lemma ins_BST : forall (V : Type) (t : tree V) (k : key) (v : V),
    BST t ->
    BST (ins k v t).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (insert_BST) *)

(** 证明主定理：[insert] 保持 [BST]。此处不需要归纳。 *)

Theorem insert_BST : forall (V : Type) (t : tree V) (v : V) (k : key),
    BST t ->
    BST (insert k v t).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 验证 *)

(** 下面我们验证映射的等式规约对红黑树成立：

        lookup d k empty_tree = d
        lookup d k (insert k v t) = v
        lookup d k' (insert k v t) = lookup d k' t       if k <> k'

    第一个等式的验证十分平凡。 *)

Lemma lookup_empty : forall (V : Type) (d : V) (k : key),
    lookup d k (@empty_tree V) = d.
Proof. auto. Qed.

(** 由于涉及 [balance]，接下来两个等式更具挑战性。 *)

(** **** 练习： 4 stars，标准 (balance_lookup) *)

(** 证明 [balance] 对非空树保持 [lookup] 的结果。使用与 [balance_BST] 相同的证明技巧。 *)

Lemma balance_lookup: forall (V : Type) (d : V) (c : color) (k k' : key) (v : V)
                        (l r : tree V),
    BST l ->
    BST r ->
    ForallT (fun k' _ => Abs k' < Abs k) l ->
    ForallT (fun k' _ => Abs k' > Abs k) r ->
    lookup d k' (balance c l k v r) =
      if Abs k' <? Abs k
      then lookup d k' l
      else if Abs k' >? Abs k
           then lookup d k' r
           else v.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (lookup_ins_eq) *)

(** 验证第二个等式，但这里针对 [ins] 而非 [insert]。
    请对「[t] 是 [BST]」的证据进行归纳。注意前置条件 [BST t] 在你的证明中至关重要，
    这与我们在 [SearchTree] 中见到的普通 BST 不同。

    提示：无需自动化分类讨论，利用前面已经证明的关于 [balance] 和 [ins] 的引理即可。 *)

Lemma lookup_ins_eq: forall (V : Type) (d : V) (t : tree V) (k : key) (v : V),
    BST t ->
    lookup d k (ins k v t) = v.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (lookup_ins_neq) *)

(** 验证第三个等式，同样针对 [ins] 而非 [insert]。第二个等式的提示在此同样适用。 *)

Theorem lookup_ins_neq: forall (V : Type) (d : V) (t : tree V) (k k' : key)
                          (v : V),
    BST t ->
    k <> k' ->
    lookup d k' (ins k v t) = lookup d k' t.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 完成第二个和第三个等式的验证。两者的证明几乎完全相同，且无需归纳。 *)

(** **** 练习： 2 stars，标准 (lookup_insert) *)

Theorem lookup_insert_eq : forall (V : Type) (d : V) (t : tree V) (k : key)
                             (v : V),
    BST t ->
    lookup d k (insert k v t) = v.
Proof.
  (* 在这里填写 *) Admitted.

Theorem lookup_insert_neq: forall (V : Type) (d : V) (t : tree V) (k k' : key)
                             (v : V),
    BST t ->
    k <> k' ->
    lookup d k' (insert k v t) = lookup d k' t.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 至此完成了红黑树映射等式的验证。我们已经证明了以下主要定理： *)

Check empty_tree_BST :
  forall (V : Type),
    BST (@empty_tree V).

Check insert_BST :
  forall (V : Type) (t : tree V) (v : V) (k : key),
    BST t -> BST (insert k v t).

Check lookup_empty :
  forall (V : Type) (d : V) (k : key),
    lookup d k (@empty_tree V) = d.

Check lookup_insert_eq :
  forall (V : Type) (d : V) (t : tree V) (k : key) (v : V),
    BST t -> lookup d k (insert k v t) = v.

Check lookup_insert_neq :
  forall (V : Type) (d : V) (t : tree V) (k k' : key) (v : V),
    BST t ->
    k <> k' ->
    lookup d k' (insert k v t) = lookup d k' t.

(** 我们现在可以接着重新证明在 [SearchTree] 中推导过的关于 [elements] 的所有性质。
    不过由于 [elements] 既不关心颜色，也不对树进行重新平衡，这些证明只需从那一章复制粘贴
    并做微小修改即可。这样的练习意义不大，因此这里不再展开。 *)

(* ################################################################# *)
(** * 效率 *)

(** 红黑树比普通搜索树更高效，因为红黑树始终保持平衡。[insert] 操作确保以下
    【红黑不变式|Red-Black Invariant】成立： *)

(** - 【局部不变式|Local Invariant】：任何红色节点都没有红色子节点。

    - 【全局不变式|Global Invariant】：从根节点到任意叶节点的每条路径上，
      黑色节点的数量都相同。 *)

(** 这两条不变式共同保证了任意叶节点的深度都不超过另一叶节点深度的两倍，
    我们在此称该性质为【近似平衡|Approximately Balanced】。因此节点的最大深度为
    [2 log N]，从而 [insert] 和 [lookup] 的运行时间为 [O(log N)]，
    其中 [N] 为树中节点的数量。

    Coq 没有为其执行过程提供形式化的时间代价模型，因此我们无法在 Coq 中直接验证
    对数级的运行时间。不过，我们可以证明这些树是近似平衡的。 *)

(** 这些不变式确保了树始终保持近似平衡。 *)

(** 下面的关系 [RB] 形式化了红黑不变式。命题 [RB t c n] 成立，当且仅当
    在假定 [t] 的父节点颜色为 [c] 且 [t] 应具有的【黑高|Black Height】为 [n]
    的条件下，[t] 满足红黑不变式。

    若 [t] 恰好没有父节点（即它是整棵树），则 [insert] 会将其染为黑色，
    因此它（不存在的）父节点据称是什么颜色其实无关紧要：无论红黑，
    都不会违反局部不变式。

    若 [t] 是叶节点，其父节点颜色同样无关紧要，且其黑高必须为零。 *)

Inductive RB {V : Type} : tree V -> color -> nat -> Prop :=
| RB_leaf: forall (c : color), RB E c 0
| RB_r: forall (l r : tree V) (k : key) (v : V) (n : nat),
    RB l Red n ->
    RB r Red n ->
    RB (T Red l k v r) Black n
| RB_b: forall (c : color) (l r : tree V) (k : key) (v : V) (n : nat),
    RB l Black n ->
    RB r Black n ->
    RB (T Black l k v r) c (S n).

(** **** 练习： 1 star，标准 (RB_blacken_parent) *)

(** 证明将父节点染黑会保持红黑不变式。 *)

Lemma RB_blacken_parent : forall (V : Type) (t : tree V) (n : nat),
    RB t Red n -> RB t Black n.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 关系 [NearlyRB] 表达了「该树是一棵红黑树，只是它非空，
    并且仅允许在根节点处出现两个连续的红色节点」。 *)

Inductive NearlyRB {V : Type} : tree V -> nat -> Prop :=
| NearlyRB_r : forall (l r : tree V) (k : key) (v : V) (n : nat),
    RB l Black n ->
    RB r Black n ->
    NearlyRB (T Red l k v r) n
| NearlyRB_b : forall (l r : tree V) (k : key) (v : V) (n : nat),
    RB l Black n ->
    RB r Black n ->
    NearlyRB (T Black l k v r) (S n).

(** **** 练习： 4 stars，标准 (ins_RB) *)

(** 证明 [ins] 构造出的树要么是红黑树，要么是近似红黑树，具体取决于父节点原来的颜色。

    除策略 [prove_RB] 外，其余证明均已为你写好。请用你自己的证明自动化脚本替换
    所提供的 [admit]。可采用与 [ins_not_E] 和 [balance_lookup] 类似的技巧，
    即编写一个 [repeat match goal]，寻找机会使用 [bdestruct]、[destruct]、[inv]
    和 [constructor] 等策略，以及先前已证引理和 [auto]。 *)

Ltac prove_RB := admit.

Lemma ins_RB : forall (V : Type) (k : key) (v : V) (t : tree V) (n : nat),
    (RB t Black n -> NearlyRB (ins k v t) n) /\
      (RB t Red n -> RB (ins k v t) Black n).
Proof.
  induction t; split; intros; inv H; repeat constructor; simpl.
  - (* 实例化归纳假设。 *)
    specialize (IHt1 n). specialize (IHt2 n).
    (* 从假设中推导出尽可能多的命题事实。 *)
    intuition.
    (* 清除若干多余的假设。 *)
    clear H H1.
    (* 用自动化完成证明。 *)
    prove_RB.

  - specialize (IHt1 n0). specialize (IHt2 n0). intuition.
    clear H0 H2.
    prove_RB.

  - specialize (IHt1 n0). specialize (IHt2 n0). intuition.
    clear H0 H2.
    prove_RB.

    (* 这里不需要你再填写其他内容。只是在完成 [prove_RB] 的编写后，
       别忘了将 [Admitted.] 改为 [Qed.]。 *)
    (* 在这里填写 *) Admitted.

(** [] *)

(** 因此，当输入是一棵红黑树时，[ins] 会产生一棵红黑树，只是父节点的颜色会发生变化。 *)
Corollary ins_red : forall (V : Type) (t : tree V) (k : key) (v : V) (n : nat),
    RB t Red n -> RB (ins k v t) Black n.
Proof.
  intros. apply ins_RB. assumption.
Qed.

(** **** 练习： 1 star，标准 (RB_blacken_root) *)

(** 证明将子树根节点（其假设的父节点为黑色）染黑会保持红黑不变式，
    不过该子树的黑高可能会改变（且父节点的颜色需要变为红色）。 *)

Lemma RB_blacken_root : forall (V : Type) (t : tree V) (n : nat),
    RB t Black n ->
    exists (n' : nat), RB (make_black t) Red n'.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准 (insert_RB) *)

(** 证明当输入是一棵红黑树时，[insert] 会产生一棵红黑树。
    这一证明完全可以仅靠已证引理完成。 *)

Lemma insert_RB : forall (V : Type) (t : tree V) (k : key) (v : V) (n : nat),
    RB t Red n ->
    exists (n' : nat), RB (insert k v t) Red n'.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 4 stars，高级 (redblack_bound) *)

(** 为确认红黑树确实近似平衡，请定义计算红黑树高度（即最大深度）与最小深度的函数，
    并证明其高度不超过最小深度的两倍加 1。提示：

    - 标准库为 [nat] 提供了 [min] 和 [max] 函数。

    - 注意 [RB] 并不要求根节点一定是 [Black]。

    - 证明两个辅助引理：一个给出路径上黑色节点数量的上界，另一个给出下界。
      结合这两个引理即可证明主定理。

    - 所有证明都可以很简短，难点在于构思出有用的引理。 *)

Fixpoint height {V : Type} (t : tree V) : nat
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Fixpoint mindepth {V : Type} (t : tree V) : nat
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Lemma redblack_balanced : forall (V : Type) (t : tree V) (c : color) (n : nat),
    RB t c n ->
    (height t <= 2 * mindepth t + 1)%nat.
Proof.
  (* 在这里填写 *) Admitted.

(* 不要修改下面这行： *)
Definition manual_grade_for_redblack_bound : option (nat*string) := None.

(** [] *)

(* ################################################################# *)
(** * 提取代码的性能 *)

(** 我们可以提取红黑树的实现： *)

Extraction "redblack.ml" empty_tree insert lookup elements.

(** 使用以下命令在 OCaml 顶层环境中运行：

    #use "redblack.ml";;
    #use "test_searchtree.ml";;

    在一台配备 2.9 GHz Intel Core i9 的现代机器上，输出如下：

    Insert and lookup 1000000 random integers in 0.860663 seconds.
    Insert and lookup 20000 random integers in 0.007908 seconds.
    Insert and lookup 20000 consecutive integers in 0.004668 seconds.

    上述执行使用的是【字节码解释器|Bytecode Interpreter】。【原生编译器|Native Compiler】
    会带来更好的性能：

      $ ocamlopt -c redblack.mli redblack.ml
      $ ocamlopt redblack.cmx -open Redblack test_searchtree.ml -o test_redblack
      $ ./test_redblack

    在同一台机器上，输出如下：

    Insert and lookup 1000000 random integers in 0.475669 seconds.
    Insert and lookup 20000 random integers in 0.00312 seconds.
    Insert and lookup 20000 consecutive integers in 0.001183 seconds.
*)

(** 上述（以及 [Extract] 中的）基准测试结果表明：

    - 在随机插入时，红黑树与普通 BST 性能大致相当。

    - 在连续插入时，红黑树比普通 BST 快【得多】。

    - 红黑树在连续插入时几乎与随机插入一样快。 *)

(* 2026-12-11 18:07 *)
