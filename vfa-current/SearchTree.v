(** * SearchTree: 二叉搜索树 *)

(** 截至目前，我们已经两次实现了映射：一次在 [Lists] 中用列表实现，
    另一次在 [Maps] 中用高阶函数实现。这些实现虽然简单但效率不高：
    无论在最坏情况还是期望情况下，查找给定键所绑定的值所需时间都与绑定数量成线性关系。 *)

(** 若键的类型具有【全序|Total Order】（即支持性质良好的 [<] 比较），
    则可以用【二叉搜索树|Binary Search Tree】（BST）来实现映射。
    在 BST 上执行插入和查找操作所需的时间与树的高度成正比。
    因此，若树是平衡的，这些操作只需对数时间。 *)

(** 若你记不清 BST 或很久没接触过，可以查阅维基百科或任意标准教材，例如：

    - Sedgewick 与 Wayne 所著【《算法（第 4 版）》】（Addison Wesley，2011）
      第 3.2 节；或

    - Cormen、Leiserson 与 Rivest 所著【《算法导论（第 3 版）》】
      （MIT Press，2009）第 12 章。 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From Stdlib Require Import String.  (* 用于示例和人工评分 *)
From Stdlib Require Import FunctionalExtensionality.
From VFA Require Import Perm.
From VFA Require Import Maps.
From VFA Require Import Sort.

(* ################################################################# *)
(** * BST 的实现 *)

(** 在 BST 的实现中，我们以 [nat] 作为键的类型，因为它自带方便的全序
    [<=?]，并配有大量现成的定理和自动化工具。 *)

Definition key := nat.

(** [E] 表示空映射。[T l k v r] 表示将 [k] 绑定到 [v]，
    同时包含 [l] 和 [r] 中所有绑定的映射。映射中每个键最多只能被绑定一次。 *)

Inductive tree (V : Type) : Type :=
| E
| T (l : tree V) (k : key) (v : V) (r : tree V).

Arguments E {V}.
Arguments T {V}.

(** 示例树：

      4 -> "four"
      /        \
     /          \
  2 -> "two"   5 -> "five"
*)

Definition ex_tree : tree string :=
  (T (T E 2 "two" E) 4 "four" (T E 5 "five" E))%string.

(** [empty_tree] 不包含任何绑定。 *)

Definition empty_tree {V : Type} : tree V :=
  E.

(** [bound k t] 表示 [k] 是否在 [t] 中有绑定。 *)

Fixpoint bound {V : Type} (k : key) (t : tree V) :=
  match t with
  | E => false
  | T l x v r => if k <? x then bound k l
                else if k >? x then bound k r
                     else true
  end.

(** [lookup d k t] 返回 [t] 中绑定到 [k] 的值；若 [k] 在 [t] 中未绑定，
    则返回默认值 [d]。 *)

Fixpoint lookup {V : Type} (d : V) (k : key) (t : tree V) : V :=
  match t with
  | E => d
  | T l x v r => if k <? x then lookup d k l
                else if k >? x then lookup d k r
                     else v
  end.

(** [insert k v t] 返回包含 [t] 中所有绑定以及 [k] 到 [v] 绑定的映射。 *)

Fixpoint insert {V : Type} (k : key) (v : V) (t : tree V) : tree V :=
  match t with
  | E => T E k v E
  | T l x v' r => if k <? x then T (insert k v l) x v' r
                 else if k >? x then T l x v' (insert k v r)
                      else T l k v r
  end.

(** 注意 [insert] 是一种【函数式|Functional】、即【持久化|Persistent】实现：
    原有的 [t] 并不会被修改。 *)

Module Tests.

(** 下面是一些单元测试，用来检查 BST 的行为是否符合预期。 *)

  Open Scope string_scope.

  Example bst_ex1 :
    insert 5 "five" (insert 2 "two" (insert 4 "four" empty_tree)) = ex_tree.
  Proof. reflexivity. Qed.

  Example bst_ex2 : lookup "" 5 ex_tree = "five".
  Proof. reflexivity. Qed.

  Example bst_ex3 : lookup "" 3 ex_tree = "".
  Proof. reflexivity. Qed.

  Example bst_ex4 : bound 3 ex_tree = false.
  Proof. reflexivity. Qed.

End Tests.

(** 尽管我们可以用这类单元测试抽查 BST 操作的行为，但我们当然应该证明关于它们
    正确性的通用定理。本章稍后会完成这项工作。 *)

(* ################################################################# *)
(** * BST 不变式 *)

(** [lookup] 和 [insert] 的实现假定 [tree] 类型的值满足【BST 不变式|BST Invariant】：
    对于任意键为 [k] 的非空节点，其左子树中所有键都小于 [k]，右子树中所有键都大于 [k]。
    然而，该不变式并不包含在 [tree] 的定义中。例如，下面这棵树就不是 BST： *)

Module NotBst.
  Open Scope string_scope.

  Definition t : tree string :=
    T (T E 5 "five" E) 4 "four" (T E 2 "two" E).

  (** 上面编写的 [insert] 函数绝不会构造出这样的树，但我们仍可通过手动应用
      [T] 来构造它。当我们尝试在这棵树中查找 [2] 时，会得到错误的结果，因为
      [lookup] 假定 [2] 位于左子树中： *)

  Example not_bst_lookup_wrong :
    lookup "" 2 t <> "two".
  Proof.
    simpl. unfold not. intros contra. discriminate.
  Qed.
End NotBst.

(** 因此，我们来形式化 BST 不变式。下面是一种做法。首先，我们定义一个辅助函数
    [ForallT]，用于表达某个谓词在树的每个节点上都成立： *)

Fixpoint ForallT {V : Type} (P: key -> V -> Prop) (t: tree V) : Prop :=
  match t with
  | E => True
  | T l k v r => P k v /\ ForallT P l /\ ForallT P r
  end.

(** 其次，我们定义 BST 不变式：

    - 空树是 BST。

    - 若非空树的左子树中所有节点的键都更小，右子树中所有节点的键都更大，
      且左右子树本身也是 BST，则该非空树是 BST。 *)

Inductive BST {V : Type} : tree V -> Prop :=
| BST_E : BST E
| BST_T : forall l x v r,
    ForallT (fun y _ => y < x) l ->
    ForallT (fun y _ => y > x) r ->
    BST l ->
    BST r ->
    BST (T l x v r).

Hint Constructors BST : core.

(** 我们来验证 [BST] 能够正确区分几棵示例树： *)

Example is_BST_ex :
  BST ex_tree.
Proof.
  unfold ex_tree.
  repeat (constructor; try lia).
Qed.

Example not_BST_ex :
  ~ BST NotBst.t.
Proof.
  unfold NotBst.t. intros contra.
  inv contra. inv H3. lia.
Qed.

(** **** 练习： 1 star，标准 (empty_tree_BST) *)

(** 证明空树是 BST。 *)

Theorem empty_tree_BST : forall (V : Type),
    BST (@empty_tree V).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准 (insert_BST) *)

(** 证明若输入是 BST，则 [insert] 产生的树也是 BST。

    先证明下面这个辅助引理：它表明 [insert] 保持任意节点谓词。请对 [t] 进行归纳。 *)

Lemma ForallT_insert : forall (V : Type) (P : key -> V -> Prop) (t : tree V),
    ForallT P t -> forall (k : key) (v : V),
      P k v -> ForallT P (insert k v t).
Proof.
  (* 在这里填写 *) Admitted.

(** 现在证明主定理。请对 [t] 是 BST 的证据进行归纳。 *)

Theorem insert_BST : forall (V : Type) (k : key) (v : V) (t : tree V),
    BST t -> BST (insert k v t).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 由于 [empty_tree] 和 [insert] 是唯二创建 BST 的操作，因此除非手动使用
    [T] 构造，否则任何 [tree] 必然都是 BST。由此可见，将 [T] 的使用限制在树操作内部
    而非对外暴露是很有意义的。与 OCaml 等函数式语言一样，Coq 可以通过模块系统做到这一点。
    详见 [ADT]。 *)

(* ################################################################# *)
(** * BST 操作的正确性 *)

(** 要证明 [lookup] 和 [bound] 的正确性，我们需要为它们写出规约。
    本章将学习两种不同的规约技术。

    第一种称为【代数规约|Algebraic Specification】，即通过写出一组等式来刻画各操作
    结果之间的关系。例如，我们可以写出以下等式来规约 [+] 和 [*] 操作：

      (a + b) + c = a + (b + c)
      a + b = b + a
      a + 0 = a
      (a * b) * c = a * (b * c)
      a * b = b * a
      a * 1 = a
      a * 0 = 0
      a * (b + c) = a * b + a * c

    对于 BST，我们来看看 [lookup] 应用于其他操作结果时应当如何表现。
    对于 [empty_tree]，性质显而易见：在空树中查找任意键都应当失败并返回默认值：

      lookup d k empty_tree = d

    那么非空树呢？构造非空树的唯一方式是对已有树 [t] 应用 [insert k v t]。
    因此，只需描述 [lookup] 在任意 [insert] 操作结果上的行为即可。这分为两种情况。
    若查找的键正是刚插入的键，则应当得到随之一同插入的值：

      lookup d k (insert k v t) = v

    若查找的是与刚插入的键不同的另一个键，则插入不应影响结果，
    该结果应当与插入前在原树中查找所得相同：

      lookup d k' (insert k v t) = lookup d k' t      if k <> k'

    这三个基本等式规约了映射的正确行为。下面我们来证明它们成立。 *)

Theorem lookup_empty : forall (V : Type) (d : V) (k : key),
    lookup d k empty_tree = d.
Proof.
  auto.
Qed.

Theorem lookup_insert_eq : forall (V : Type) (t : tree V) (d : V) (k : key) (v : V),
    lookup d k (insert k v t)  = v.
Proof.
  induction t; intros; simpl.
  - bdestruct (k <? k); bdestruct (k >? k); try lia; auto.
  - bdestruct (k0 <? k); bdestruct (k0 >? k); simpl; try lia; auto.
    + bdestruct (k0 <? k); bdestruct (k0 >? k); try lia; auto.
    + bdestruct (k0 <? k); bdestruct (k0 >? k); try lia; auto.
    + bdestruct (k0 <? k0); bdestruct (k0 >? k0); try lia; auto.
Qed.

(** 该证明的基本思路是反复对眼前所有比较表达式执行 [bdestruct]，随后大量使用
    [lia] 和 [auto]。我们来将这一过程自动化。 *)

Ltac bdestruct_guard :=
  match goal with
  | |- context [ if ?X =? ?Y then _ else _ ] => bdestruct (X =? Y)
  | |- context [ if ?X <=? ?Y then _ else _ ] => bdestruct (X <=? Y)
  | |- context [ if ?X <? ?Y then _ else _ ] => bdestruct (X <? Y)
  | |- context [ if ?X >=? ?Y then _ else _ ] => bdestruct (X >=? Y)
  | |- context [ if ?X >? ?Y then _ else _ ] => bdestruct (X >? Y)
  end.

Ltac bdall :=
  repeat (simpl; bdestruct_guard; try lia; auto).

Theorem lookup_insert_eq' :
  forall (V : Type) (t : tree V) (d : V) (k : key) (v : V),
    lookup d k (insert k v t) = v.
Proof.
  induction t; intros; bdall.
Qed.

(** 这个策略在证明第三个等式时立刻派上了用场。 *)

Theorem lookup_insert_neq :
  forall (V : Type) (t : tree V) (d : V) (k k' : key) (v : V),
   k <> k' -> lookup d k' (insert k v t) = lookup d k' t.
Proof.
  induction t; intros; bdall.
Qed.

(** 也许令人意外的是，这些结论的证明并不依赖于 [t] 是否满足 BST 不变式。
    这是因为 [lookup] 和 [insert] 沿着树中相同的路径下行，所以即便节点放在了
    「错误」的位置，它们也会一致地「错」到同一处。 *)

(** **** 练习： 3 stars，标准，可选 (bound_correct) *)

(** 规约并证明 [bound] 的正确性。仿照刚才为 [lookup] 证明的三个定理，陈述并证明
    三个定理。只要定理陈述得当，借助 [bdall]，所有证明都会相当轻松。 *)

(* 在这里填写 *)

(* 不要修改下面这行： *)
Definition manual_grade_for_bound_correct : option (nat*string) := None.
(** [] *)

(** **** 练习： 1 star，标准，可选 (bound_default) *)

(** 证明若 [bound] 返回 [false]，则 [lookup] 返回默认值。请对树进行归纳。 *)

Theorem bound_default :
  forall (V : Type) (k : key) (d : V) (t : tree V),
    bound k t = false ->
    lookup d k t = d.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * BST 与高阶函数的比较（可选） *)

(** 我们刚刚为 [lookup] 证明的三个定理看起来应该很眼熟：在 [Maps] 中，
    我们曾为用高阶函数定义的映射证明过等价的定理。 *)

(** - [lookup_empty] 和 [t_apply_empty] 都表明空映射将所有键绑定到默认值。 *)

Check lookup_empty : forall (V : Type) (d : V) (k : key),
    lookup d k empty_tree = d.

Check t_apply_empty : forall (V : Type) (k : key) (d : V),
    t_empty d k = d.

(** - [lookup_insert_eq] 和 [t_update_eq] 都表明：更新映射后再查找被更新的键，
      会得到更新后的值。 *)

Check lookup_insert_eq : forall (V : Type) (t : tree V) (d : V) (k : key) (v : V),
    lookup d k (insert k v t) = v.

Check t_update_eq : forall (V : Type) (m : total_map V) (k : key) (v : V),
    (t_update m k v) k = v.

(** - [lookup_insert_neq] 和 [t_update_neq] 都表明：更新映射后再查找另一个不同的键，
      会得到与原映射相同的值。 *)

Check lookup_insert_neq :
  forall (V : Type) (t : tree V) (d : V) (k k' : key) (v : V),
    k <> k' -> lookup d k' (insert k v t) = lookup d k' t.

Check t_update_neq : forall (V : Type) (v : V) (k k' : key) (m : total_map V),
    k <> k' -> (t_update m k v) k' = m k'.

(** 在 [Maps] 中，我们还证明了关于函数式映射在各种更新与查找组合下行为的
    另外三个定理： *)

Check t_update_shadow : forall (V : Type) (m : total_map V) (v1 v2 : V) (k : key),
    t_update (t_update m k v1) k v2 = t_update m k v2.

Check t_update_same : forall (V : Type) (k : key) (m : total_map V),
    t_update m k (m k) = m.

Check t_update_permute :
  forall (V : Type) (v1 v2 : V) (k1 k2 : key) (m : total_map V),
    k2 <> k1 ->
    t_update (t_update m k2 v2) k1 v1 = t_update (t_update m k1 v1) k2 v2.

(** 下面为搜索树证明这三个定理的类似结论。

    提示：无需展开 [empty_tree]、[insert] 或 [lookup] 的定义，
    直接利用 [lookup_insert_eq] 和 [lookup_insert_neq] 即可。 *)

(** **** 练习： 2 stars，标准，可选 (lookup_insert_shadow) *)

Lemma lookup_insert_shadow :
  forall (V : Type) (t : tree V) (v v' d: V) (k k' : key),
    lookup d k' (insert k v (insert k v' t)) = lookup d k' (insert k v t).
Proof.
  intros. bdestruct (k =? k').
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，可选 (lookup_insert_same) *)

Lemma lookup_insert_same :
  forall (V : Type) (k k' : key) (d : V) (t : tree V),
    lookup d k' (insert k (lookup d k t) t) = lookup d k' t.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，可选 (lookup_insert_permute) *)

Lemma lookup_insert_permute :
  forall (V : Type) (v1 v2 d : V) (k1 k2 k': key) (t : tree V),
    k1 <> k2 ->
    lookup d k' (insert k1 v1 (insert k2 v2 t))
    = lookup d k' (insert k2 v2 (insert k1 v1 t)).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 我们能够不涉及底层树实现而证明这些引理，这说明它们适用于任意满足上述三个基本
    等式的映射实现。 *)

(** 刚刚证明的每条引理，都表述为在两个映射中查找任意键 [k'] 所得结果的相等；
    而基于函数的映射的引理则表述为映射本身的直接相等。

    我们能否用直接相等来陈述关于树的引理？对于 [insert_shadow]，答案是肯定的： *)

Lemma insert_shadow_equality : forall (V : Type) (t : tree V) (k : key) (v v' : V),
    insert k v (insert k v' t) = insert k v t.
Proof.
  induction t; intros; bdall.
  - rewrite IHt1; auto.
  - rewrite IHt2; auto.
Qed.

(** 但另外两个直接相等性在 BST 上并不一定成立。 *)

(** **** 练习： 2 stars，标准，可选 (direct_equalities_break) *)

(** 证明另外两个等式不成立。提示：先在纸上找出一个反例，然后用 [exists] 策略将定理
    实例化到该反例上。反例越简单，后续证明也就越简单。 *)

Lemma insert_same_equality_breaks :
  exists (V : Type) (d : V) (t : tree V) (k : key),
      insert k (lookup d k t) t <> t.
Proof.
  (* 在这里填写 *) Admitted.

Lemma insert_permute_equality_breaks :
  exists (V : Type) (v1 v2 : V) (k1 k2 : key) (t : tree V),
    k1 <> k2 /\ insert k1 v1 (insert k2 v2 t) <> insert k2 v2 (insert k1 v1 t).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 将 BST 转换为列表 *)

(** 下面为 BST 添加一个新操作：将其转换为以二元组存放树中键值绑定的
    【关联列表|Association List】。若该列表按键有序，则任意两棵表示相同映射的树
    都会被转换为同一个列表。下面通过树的中序遍历来实现这一函数： *)

Fixpoint elements {V : Type} (t : tree V) : list (key * V) :=
  match t with
  | E => []
  | T l k v r => elements l ++ [(k, v)] ++ elements r
  end.

Example elements_ex :
    elements ex_tree = [(2, "two"); (4, "four"); (5, "five")]%string.
Proof. reflexivity. Qed.

(** [elements] 应当满足以下三条理想性质：

    1. 列表包含与树相同的绑定。

    2. 列表按键有序。

    3. 列表中不含重复的键。

    下面我们对这些性质进行形式化规约并加以验证。 *)

(* ================================================================= *)
(** ** 第 1 部分：相同的绑定 *)

(** 我们希望证明：一个绑定在 [elements t] 中，当且仅当它在 [t] 中。
    我们将分别证明这一双向蕴含的两个方向：

    - [elements] 是【完备|Complete】的：若一个绑定在 [t] 中，则它在 [elements t] 中。

    - [elements] 是【正确|Correct】的：若一个绑定在 [elements t] 中，则它在 [t] 中。 *)

(** 要正确写出完备性的规约稍微有些棘手。人们很容易先写出下面这样过于简单的版本： *)

Definition elements_complete_broken_spec :=
  forall (V : Type) (k : key) (v d : V) (t : tree V),
    BST t ->
    lookup d k t = v ->
    In (k, v) (elements t).

(** 这条规约的问题在于它对默认元素 [d] 的处理：它会错误地要求 [elements t] 为所有
    在 [t] 中未绑定的键 [k] 都包含一个绑定 [(k, d)]。这会迫使 [elements t] 成为
    无限长的列表，因为它必须为每个自然数都包含一条绑定。一旦开始证明，我们就能立刻
    发现这个问题： *)

Theorem elements_complete_broken : elements_complete_broken_spec.
Proof.
  unfold elements_complete_broken_spec. intros. induction t.
  - (* t = E *) simpl.
    (** 我们无从下手，因为 [elements E] 等于 [[]]。 *)
Abort.

(** 解决办法是先检查 [k] 是否在 [t] 中有绑定。只有已绑定的键才需要出现在元素列表中： *)

Definition elements_complete_spec :=
  forall (V : Type) (k : key) (v d : V) (t : tree V),
    bound k t = true ->
    lookup d k t = v ->
    In (k, v) (elements t).

(** **** 练习： 3 stars，标准 (elements_complete) *)

(** 证明 [elements] 是完备的。请对 [t] 进行归纳。 *)

Theorem elements_complete : elements_complete_spec.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 正确性的规约同样需要指明该键必须已被绑定： *)

Definition elements_correct_spec :=
  forall (V : Type) (k : key) (v d : V) (t : tree V),
    BST t ->
    In (k, v) (elements t) ->
    bound k t = true /\ lookup d k t = v.

(** 证明正确性比证明完备性需要更多工作。

    [BST] 使用 [ForallT] 来表示左、右子树中的所有节点的键都分别小于、大于根节点。
    我们需要将表达「所有节点满足某性质」的 [ForallT] 与表达「所有列表元素满足某性质」
    的 [Forall] 联系起来。

    标准库中有一条关于 [Forall] 的有用引理： *)

Check Forall_app.

(** **** 练习： 2 stars，标准 (elements_preserves_forall) *)

(** 证明若性质 [P] 对树 [t] 中的每个节点都成立，则该性质对 [elements t] 中的每个
    二元组也成立。请对 [t] 进行归纳。

    [ForallT] 中 [P] 的类型与 [Forall] 所接受性质的类型略有不匹配，因此在将 [P]
    传给 [Forall] 时需要对其进行【反柯里化|Uncurrying】。（关于反柯里化的更多内容
    参见 [Poly]。）下方使用的单引号是 Coq 在函数参数中进行模式匹配的语法。 *)

Definition uncurry {X Y Z : Type} (f : X -> Y -> Z) '(a, b) :=
  f a b.

Hint Transparent uncurry : core.

Lemma elements_preserves_forall : forall (V : Type) (P : key -> V -> Prop) (t : tree V),
    ForallT P t ->
    Forall (uncurry P) (elements t).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (elements_preserves_relation) *)

(** 证明若 [t] 中所有键都与指定键 [k'] 满足关系 [R]，则 [elements t] 中的任意键
    [k] 也与 [k'] 满足关系 [R]。例如，[R] 可以是 [<]，此时该引理表明：若 [t] 中所有键
    都小于 [k']，则 [elements t] 中所有键也小于 [k']。

    提示：这里无需使用归纳，直接设法结合 [elements_preserves_forall] 与标准库定理
    [Forall_forall] 即可。 *)

Lemma elements_preserves_relation :
  forall (V : Type) (k k' : key) (v : V) (t : tree V) (R : key -> key -> Prop),
    ForallT (fun y _ => R y k') t
    -> In (k, v) (elements t)
    -> R k k'.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 4 stars，标准 (elements_correct) *)

(** 证明 [elements] 是正确的。请对 [t] 是 BST 的证据进行归纳。 *)

Theorem elements_correct : elements_correct_spec.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 完备性与正确性的逆命题同样应当成立：

    - 逆完备性：若一个绑定不在 [t] 中，则它也不在 [elements t] 中。

    - 逆正确性：若一个绑定不在 [elements t] 中，则它也不在 [t] 中。 *)

(* 下面我们来证明它们成立。 *)

(** **** 练习： 2 stars，高级 (elements_complete_inverse) *)

(** 该逆命题无需归纳。请设法利用 [elements_correct] 快速证明该结论。 *)

Theorem elements_complete_inverse :
  forall (V : Type) (k : key) (v : V) (t : tree V),
    BST t ->
    bound k t = false ->
    ~ In (k, v) (elements t).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 4 stars，高级 (elements_correct_inverse) *)

(** 证明该逆命题。首先通过对 [t] 归纳来证明下面这个辅助引理。 *)

Lemma bound_value : forall (V : Type) (k : key) (t : tree V),
    bound k t = true -> exists v, forall d, lookup d k t = v.
Proof.
  (* 在这里填写 *) Admitted.

(** 证明主结论。此处无需归纳。 *)

Theorem elements_correct_inverse :
  forall (V : Type) (k : key) (t : tree V),
    (forall v, ~ In (k, v) (elements t)) ->
    bound k t = false.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 第 2 部分：有序性（进阶） *)

(** 我们希望证明 [elements] 按键有序。这里采用由 Lydia Symmons 等人贡献的证明技巧。 *)

(** **** 练习： 3 stars，高级 (sorted_app) *)

(** 证明在两个列表之间插入一个中间值会保持有序性。请对 [l1] 有序的证据进行归纳。 *)

Lemma sorted_app: forall l1 l2 x,
  Sort.sorted l1 -> Sort.sorted l2 ->
  Forall (fun n => n < x) l1 -> Forall (fun n => n > x) l2 ->
  Sort.sorted (l1 ++ x :: l2).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 4 stars，高级 (sorted_elements) *)

(** 关联列表中的键即每个二元组的第一个元素： *)

Definition list_keys {V : Type} (lst : list (key * V)) :=
  map fst lst.

(** 证明 [elements t] 按键有序。请对 [t] 是 BST 的证据进行归纳。 *)

Theorem sorted_elements : forall (V : Type) (t : tree V),
    BST t -> Sort.sorted (list_keys (elements t)).
Proof. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 第 3 部分：无重复键（进阶且可选） *)

(** 我们希望证明 [elements t] 不包含重复的键绑定。树 [t] 本身不能包含任何重复键，
    因此 [elements] 生成的列表也不应当包含。标准库中已经提供了一个有用的归纳命题
    [NoDup]。 *)

Print NoDup.

(** 不过标准库缺少一条关于 [NoDup] 和 [++] 的定理。为了陈述该定理，
    我们需要先形式化两个列表不相交的含义： *)

Definition disjoint {X:Type} (l1 l2: list X) := forall (x : X),
    In x l1 -> ~ In x l2.

(** **** 练习： 3 stars，高级，可选 (NoDup_append) *)

(** 证明若两个列表不相交，则将它们拼接起来仍保持 [NoDup]。提示：你或许已在
    [IndProp] 的一道进阶习题中证明过该定理。 *)

Lemma NoDup_append : forall (X:Type) (l1 l2: list X),
  NoDup l1 -> NoDup l2 -> disjoint l1 l2 ->
  NoDup (l1 ++ l2).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，高级，可选 (elements_nodup_keys) *)

(** 证明 [elements] 返回的列表中不含重复键。请对 [t] 是 BST 的证据进行归纳，
    并按需使用标准库中关于 [map] 的定理。 *)

Theorem elements_nodup_keys : forall (V : Type) (t : tree V),
    BST t ->
    NoDup (list_keys (elements t)).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 至此，我们完成了 [elements] 正确性的证明。 *)

(* ################################################################# *)
(** * 更快的 [elements] 实现 *)

(** [elements] 的实现效率不高，原因在于它对 [++] 运算符的使用方式。
    在平衡树上，其运行时间是线性对数级的，因为在树的每一层都要执行线性次数的拼接；
    在不平衡树上，其运行时间则是二次方的。下面给出一个尾递归实现，无论树是否平衡，
    它都在线性时间内运行： *)

Fixpoint fast_elements_tr {V : Type} (t : tree V)
         (acc : list (key * V)) : list (key * V) :=
  match t with
  | E => acc
  | T l k v r => fast_elements_tr l ((k, v) :: fast_elements_tr r acc)
  end.

Definition fast_elements {V : Type} (t : tree V) : list (key * V) :=
  fast_elements_tr t [].

(** **** 练习： 3 stars，标准 (fast_elements_eq_elements) *)

(** 证明 [fast_elements] 和 [elements] 计算的是同一个函数。 *)

Lemma fast_elements_tr_helper :
  forall (V : Type) (t : tree V) (lst : list (key * V)),
    fast_elements_tr t lst = elements t ++ lst.
Proof.
  (* 在这里填写 *) Admitted.

Lemma fast_elements_eq_elements : forall (V : Type) (t : tree V),
    fast_elements t = elements t.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** 由于这两个实现计算的是同一个函数，之前为 [elements] 证明的所有正确性结论
    对 [fast_elements] 同样成立。例如： *)

Corollary fast_elements_correct :
  forall (V : Type) (k : key) (v d : V) (t : tree V),
    BST t ->
    In (k, v) (fast_elements t) ->
    bound k t = true /\ lookup d k t = v.
Proof.
  intros. rewrite fast_elements_eq_elements in *.
  apply elements_correct; assumption.
Qed.

(** 这条推论展示了一种通用技巧：先证明一个简单但较慢实现的正确性，再证明该慢速版本
    与快速实现在函数上等价。如此一来，快速实现的正确性证明便「免费」可得。 *)

(* ################################################################# *)
(** * [elements] 的代数规约 *)

(** 上面对 [elements] 的验证并未采用代数规约的方法。若按代数规约的思路，
    我们会寻找如下形式的等式：

      elements empty_tree = ...
      elements (insert k v t) = ... (elements t) ...

    第一条等式很简单，我们可以平凡地证明如下引理：
    *)

Lemma elements_empty : forall (V : Type),
    @elements V empty_tree = [].
Proof.
  intros. simpl. reflexivity.
Qed.

(** 但对于第二条等式，我们需要表达将 [(k, v)] 插入 [t] 的元素列表后的结果，
    既要考虑顺序，又要考虑 [t] 中可能已存在需被替换的二元组 [(k, v')]。
    下面这个颇为丑陋的函数可以完成这项任务： *)

Fixpoint kvs_insert {V : Type} (k : key) (v : V) (kvs : list (key * V)) :=
  match kvs with
  | [] => [(k, v)]
  | (k', v') :: kvs' =>
    if k <? k' then (k, v) :: kvs
    else if k >? k' then (k', v') :: kvs_insert k v kvs'
         else (k, v) :: kvs'
  end.

(** 这并不令人满意，因为 [kvs_insert] 的定义过于复杂。此外，这条等式
    也没有直接告诉我们给定树 [t] 时 [elements t] 的整体性质。尽管如此，
    我们还是可以完成这一略显丑陋的验证。 *)

(** **** 练习： 3 stars，标准，可选 (kvs_insert_split) *)
Lemma kvs_insert_split :
  forall (V : Type) (v v0 : V) (e1 e2 : list (key * V)) (k k0 : key),
    Forall (fun '(k',_) => k' < k0) e1 ->
    Forall (fun '(k',_) => k' > k0) e2 ->
    kvs_insert k v (e1 ++ (k0,v0):: e2) =
    if k <? k0 then
      (kvs_insert k v e1) ++ (k0,v0)::e2
    else if k >? k0 then
           e1 ++ (k0,v0)::(kvs_insert k v e2)
         else
           e1 ++ (k,v)::e2.
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (kvs_insert_elements) *)
Lemma kvs_insert_elements : forall (V : Type) (t : tree V),
    BST t ->
    forall (k : key) (v : V),
      elements (insert k v t) = kvs_insert k v (elements t).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 基于模型的规约 *)

(** 本章开头提到，我们会学习两种规约 BST 操作正确性的技术。第一种是代数规约。

    证明搜索树正确性的另一种方法，是将其与我们在 [Maps] 中已实现的函数式偏映射
    建立联系。要证明搜索树算法的正确性，我们可以证明：

    - 通过我们编写的某个函数或关系，任意搜索树都对应于某个函数式偏映射。

    - 在树上执行 [lookup] 操作与在对应映射上执行 [find] 操作所得结果相同。

    - 给定一棵树及其对应的映射，若以相同的键和值对树执行 [insert]、对映射执行
      [update]，则所得的树和映射仍保持对应关系。

    这种方法有时被称为【基于模型的规约|Model-Based Specification】：我们证明自己实现的
    数据类型对应于一个已经充分理解的更抽象的【模型|Model】类型。要推理使用该实现的程序，
    只需推理抽象类型的行为即可，而这往往要容易得多。例如，我们可以直接复用已为抽象类型
    证明的定律（如函数式映射的 [update_eq]），而不必在具体树类型上重新证明。

    在这里我们也需要格外小心，因为 [Maps] 中定义的函数式映射类型在行为上并不完全
    等同于基于树的映射。一方面，函数式映射可以定义在无穷多个键上，且没有枚举键集合的机制。
    为了保持与有限树的对应关系，我们必须确保只考虑通过有限次应用构造子函数（[empty] 和
    [update]）构造出的函数式映射。另一方面，由于函数外延性，函数式映射满足比树更强的
    相等定律（正如我们在前面的 [direct_equalities] 习题中所探讨的），因此我们不应被误导，
    误以为能对抽象映射证明的每个事实都必然对具体树成立。

    与本章前面介绍的代数规约方法相比，基于模型的方法可以省去一部分证明工作量，尤其是当
    抽象模型类型已有完善理论时。但另一方面，我们必须给出树与映射之间显式的
    【抽象关系|Abstraction Relation】，并证明所有操作都保持该关系。归根结底，证明正确性
    所需的总工作量大致相当，只是根据抽象关系定义方式的不同，工作量分布在不同位置。 *)

(** 下面我们基于函数式偏映射为树给出基于模型的规约。它建立在一个简单的抽象关系
    之上，该关系逐个元素地构造出函数式映射。 *)

Fixpoint map_of_list {V : Type} (el : list (key * V)) : partial_map V :=
  match el with
  | [] => empty
  | (k, v) :: el' => update (map_of_list el') k v
  end.

Definition Abs {V : Type} (t : tree V) : partial_map V :=
  map_of_list (elements t).

(** 一般而言，基于模型的规约可以使用抽象关系，允许每个具体值对应于多个抽象值。
    但在本例中，一个简单的【抽象函数|Abstraction Function】就足够了，它为每个具体值
    赋予唯一的抽象值。 *)

(** 树与函数式映射的一个区别在于：应用函数式映射返回的是可能为 [None] 的
    [option V]，而 [lookup] 在键未绑定导致查找失败时返回默认值。我们很容易在函数式
    偏映射上定义一个具有后一种行为的函数。 *)

Definition find {V : Type} (d : V) (k : key) (m : partial_map V) : V :=
  match m k with
  | Some v => v
  | None => d
  end.

(** 我们还需要映射上的 [bound] 操作。 *)

Definition map_bound {V : Type} (k : key) (m : partial_map V) : bool :=
  match m k with
  | Some _ => true
  | None => false
  end.

(** 下面我们证明每个操作都保持（或建立）这一抽象函数。

    concrete        abstract
    --------        --------
    empty_tree      empty
    bound           map_bound
    lookup          find
    insert          update
*)

(** 以下引理会很有用，但并不要求你必须证明它们。它们都可以通过对列表归纳来证明。 *)

(** **** 练习： 2 stars，标准，可选 (in_fst) *)
Lemma in_fst : forall (X Y : Type) (lst : list (X * Y)) (x : X) (y : Y),
    In (x, y) lst -> In x (map fst lst).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (in_map_of_list) *)
Lemma in_map_of_list : forall (V : Type) (el : list (key * V)) (k : key) (v : V),
    NoDup (map fst el) ->
    In (k,v) el -> (map_of_list el) k = Some v.
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (not_in_map_of_list) *)
Lemma not_in_map_of_list : forall (V : Type) (el : list (key * V)) (k : key),
    ~ In k (map fst el) -> (map_of_list el) k = None.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

Lemma empty_relate : forall (V : Type),
    @Abs V empty_tree = empty.
Proof.
  reflexivity.
Qed.

(** **** 练习： 3 stars，标准，可选 (bound_relate) *)

Theorem bound_relate : forall (V : Type) (t : tree V) (k : key),
    BST t ->
    map_bound k (Abs t) = bound k t.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准，可选 (lookup_relate) *)

Lemma lookup_relate : forall (V : Type) (t : tree V) (d : V) (k : key),
    BST t -> find d k (Abs t) = lookup d k t.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (insert_relate) *)
Lemma insert_relate : forall (V : Type) (t : tree V) (k : key) (v : V),
  BST t -> Abs (insert k v t) = update (Abs t) k v.
Proof.
  unfold Abs.
  intros.
  rewrite kvs_insert_elements; auto.
  remember (elements t) as l.
  clear -l. (* 清除所有与 [l] 无关的内容 *)
  (* 提示：对 [l] 进行归纳。 *)
  (* 在这里填写 *) Admitted.
(** [] *)

(** 前面三条引理实质上是说，下面这些图表是交换的：

             bound k
      t -------------------+
      |                    |
  Abs |                    |
      V                    V
      m -----------------> b
           map_bound k

            lookup d k
      t -----------------> v
      |                    |
  Abs |                    | Some
      V                    V
      m -----------------> Some v
             find d k

            insert k v
      t -----------------> t'
      |                    |
  Abs |                    | Abs
      V                    V
      m -----------------> m'
            update' k v

    其中我们定义：

      update' k v m = update m k v

*)

(** 函数式偏映射无法提取或遍历其中的元素，因此我们不能为 [elements] 给出类似的
    抽象操作。作为替代，我们可以证明下面这条平凡的小引理。 *)

Lemma elements_relate : forall (V : Type) (t : tree V),
  BST t ->
  map_of_list (elements t) = Abs t.
Proof.
  unfold Abs. intros. reflexivity.
Qed.

(* ################################################################# *)
(** * 另一种抽象关系（可选，进阶） *)

(** 在给定的具体数据类型与抽象数据类型之间，往往存在不止一种合适的抽象关系。
    以下习题探讨了另一种在不借助 [elements] 作为中间步骤的情况下，将搜索树与函数式
    偏映射关联起来的方法。

    我们通过添加一个用于合并两个偏映射的新原语 [union] 来扩展函数式偏映射的定义。
    我们的本意是仅用它来合并键集合不相交的映射；为保持操作的对称性，我们规定结果
    在两个映射共有的任何键上均无定义。 *)

Definition union {X} (m1 m2: partial_map X) : partial_map X :=
  fun k =>
    match (m1 k, m2 k) with
    | (None, None) => None
    | (None, Some v) => Some v
    | (Some v, None) => Some v
    | (Some _, Some _) => None
    end.

(** 我们可以证明关于并集上查找与更新的一些简单性质，这些性质稍后会派上用场。 *)

(** **** 练习： 2 stars，标准，可选 (union_collapse) *)
Lemma union_left : forall {X} (m1 m2: partial_map X) k,
    m2 k = None -> union m1 m2 k = m1 k.
Proof.
(* 在这里填写 *) Admitted.

Lemma union_right : forall {X} (m1 m2: partial_map X) k,
    m1 k = None ->
    union m1 m2 k = m2 k.
Proof.
(* 在这里填写 *) Admitted.

Lemma union_both : forall {X} (m1 m2 : partial_map X) k v1 v2,
    m1 k = Some v1 ->
    m2 k = Some v2 ->
    union m1 m2 k = None.
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (union_update) *)
Lemma union_update_right : forall {X} (m1 m2: partial_map X) k v,
    m1 k = None ->
    update (union m1 m2) k v = union m1 (update m2 k v).
Proof.
(* 在这里填写 *) Admitted.

Lemma union_update_left : forall {X} (m1 m2: partial_map X) k v,
    m2 k = None ->
    update (union m1 m2) k v = union (update m1 k v) m2.
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** 现在我们可以基于树的结构直接编写从树到映射的转换函数，并证明一条基本的
    性质保持结论。 *)

Fixpoint map_of_tree {V : Type} (t: tree V) : partial_map V :=
  match t with
  | E => empty
  | T l k v r => update (union (map_of_tree l) (map_of_tree r)) k v
  end.

(** **** 练习： 3 stars，高级，可选 (map_of_tree_prop) *)
Lemma map_of_tree_prop : forall (V : Type) (P : key -> V -> Prop) (t : tree V),
    ForallT P t ->
    forall k v, (map_of_tree t) k = Some v ->
           P k v.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 最后，我们定义新的抽象函数，并证明与之前相同的引理。 *)

Definition Abs' {V : Type} (t: tree V) : partial_map V :=
  map_of_tree t.

Lemma empty_relate' : forall (V : Type),
    @Abs' V empty_tree = empty.
Proof.
  reflexivity.
Qed.

(** **** 练习： 3 stars，高级，可选 (bound_relate') *)
Theorem bound_relate' : forall (V : Type) (t : tree V) (k : key),
    BST t ->
    map_bound k (Abs' t) = bound k t.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，高级，可选 (lookup_relate') *)
Lemma lookup_relate' : forall (V : Type) (d : V) (t : tree V) (k : key),
    BST t -> find d k (Abs' t) = lookup d k t.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，高级，可选 (insert_relate') *)
Lemma insert_relate' : forall (V : Type) (k : key) (v : V) (t : tree V),
   BST t -> Abs' (insert k v t) = update (Abs' t) k v.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 对于先前的 [Abs] 函数而言平凡的 [elements_relate] 引理，这一次要困难得多。
    我们建议先从一个辅助引理入手。 *)

(** **** 练习： 3 stars，高级，可选 (map_of_list_app) *)
Lemma map_of_list_app : forall (V : Type) (el1 el2: list (key * V)),
   disjoint (map fst el1) (map fst el2) ->
   map_of_list (el1 ++ el2) = union (map_of_list el1) (map_of_list el2).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，高级，可选 (elements_relate') *)
Lemma elements_relate' : forall (V : Type) (t : tree V),
  BST t ->
  map_of_list (elements t) = Abs' t.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 搜索树的效率 *)

(** 迄今为止我们发展的理论全都是关于正确性的。但我们使用二叉搜索树的原因在于
    它的效率：若一棵（相当平衡的）BST 中有 [N] 个元素，则每次插入或查找大约耗时
    [log N]。

    哪些地方可能会出问题呢？ *)

(**  1. 搜索树可能不平衡。在这种情况下，每次插入或查找可能需要长达线性的时间。

        - 解决方案：使用能够确保树保持平衡的算法。我们将在 [Redblack] 中这样做。 *)

(**   2. 我们的键是自然数，而 Coq 的 [nat] 类型每次比较需要线性时间。也就是说，
        计算 (j <? k) 所需的时间与 [k-j] 的值成正比。

        - 解决方案：用具有更高效比较运算符的数据类型来表示键。本章之所以使用 [nat]，
          是因为它便于处理。 *)

(**   3. Coq 中没有运行时间的概念。也就是说，我们无法表述一个 Coq 函数「需要 N 步
        求值」。因此，我们无法证明二叉搜索树是高效的。

        - 解决方案 1：不在 Coq 中证明其效率，只证明其正确性；用传统的纸笔方式证明
          关于其效率的结论。

        - 解决方案 2：在 Coq 中证明关于树高度的一些事实，而树高与效率直接相关。
          我们将在 [Redblack] 中探讨这一方法。

        - 解决方案 3：应用前沿框架来推理 Coq 中所表示程序的运行时间。 *)

(**   4. 我们在 Coq 中的函数是「真实」编程语言中实现的模型。若真实实现与 Coq 模型
         存在差异怎么办？

         - 解决方案：使用 Coq 的 [extraction]（提取）特性，从 Coq 函数自动导出
           （OCaml 或 Haskell 中的）真实实现；或者使用 Coq 的 [Compute] 或
           [Eval native_compute] 特性，在 Coq 内部高效编译并运行程序。我们将在
           [Extract] 中探讨 [extraction]。 *)

(* 2026-12-11 18:07 *)
