(** * ADT: 抽象数据类型 *)

(** 【抽象数据类型|Abstract Data Type】（ADT）可定义为一组值以及
    作用于其上的若干操作。从形式化验证的角度来看，这些操作的规约也应是
    ADT 的一部分。

    在 [SearchTree] 中实现二叉搜索树（BST）时，我们看到维护
    【表示不变式|Representation Invariant】十分重要，它能排除那些绝不可能
    通过数据结构操作构造出来的树。该不变式成为了许多操作的前置条件，尽管
    数据结构的【客户|Client】并不需要了解该不变式的任何细节。

    本章将初步学习 Coq 的【模块系统|Module System】，它既能隐藏 ADT 实现的
    部分细节，又能暴露出 ADT 的形式化规约。

    若事先了解 ML 风格的模块系统（尤其是 OCaml 的模块系统），将会很有帮助。
    以下是一些介绍相关内容的资料：

    - 【《Objective Caml 导论》】（Introduction to Objective Caml），
      第 12、13 章。Jason Hickey，2008。可获取于
      {https://ocaml.org/learn/books.html}。

    - 《OCaml 系统手册》（The OCaml System Manual），第 2 章。
      Xavier Leroy 等，2020。可获取于
      {http://caml.inria.fr/pub/docs/manual-ocaml/}。 *)

From Stdlib Require Import String.  (* 用于手动评分 *)
From VFA Require Import Perm.
From VFA Require Import Maps.
From VFA Require Import SearchTree.

(* ################################################################# *)
(** * 表（Table）ADT *)

(** 【关联表|Association Table】是一种将键绑定到值的 ADT。这一概念
    还有许多其他名称，包括【映射|Map】。不过我们此前已将「映射」用于一种
    基于高阶函数的特定数据结构，因此为清晰起见，本章使用【表|Table】。

    下面是一个 Coq 的 [Module Type]，它为表 ADT 声明了一个【接口|Interface】。
    【参数|Parameter】类似于定义，只不过它只声明标识符的类型，而不声明它所
    绑定的值。类似地，【公理|Axiom】类似于定理，但不提供证明。 *)

Module Type Table.

  (** [table] 是从键到值的绑定。它是【全的|Total】，意即它为所有键都提供了
      绑定。 *)
  Parameter table : Type.

  (** 键为自然数。 *)
  Definition key := nat.

  (** 值为任意类型 [V]。 *)
  Parameter V : Type.

  (** 键所绑定的默认值。 *)
  Parameter default : V.

  (** [empty] 是将所有键都绑定到默认值的表。 *)
  Parameter empty : table.

  (** [get k t] 是键 [k] 在表 [t] 中所绑定的值 [v]。 *)
  Parameter get : key -> table -> V.

  (** [set k v t] 是将 [k] 绑定到 [v]、且其余绑定与 [t] 相同的表。 *)
  Parameter set : key -> V -> table -> table.

  (** 以下三条公理构成了表 ADT 的【等式规约|Equational Specification】。 *)

  Axiom get_empty_default : forall (k : key),
      get k empty = default.

  Axiom get_set_same : forall (k : key) (v : V) (t : table),
      get k (set k v t) = v.

  Axiom get_set_other : forall (k k' : key) (v : V) (t : table),
      k <> k' -> get k' (set k v t) = get k' t.

End Table.

(* ################################################################# *)
(** * 用函数实现 [Table] *)

(** 我们可以用一个对值类型参数化的 [Module] 来【实现|Implement】
    [Table]，更确切地说，是对包含该类型的模块进行参数化。参数化模块也称为
    【函子|Functor】。

    模块类型 [ValType] 要求必须存在名为 [V] 的类型，并提供一个默认值： *)

Module Type ValType.
  Parameter V : Type.
  Parameter default : V.
End ValType.

(** 函子 [FunTable] 接受一个类型为 [ValType] 的模块作为输入，因此
    该模块必定包含类型 [V]。作为输出，[FunTable] 生成一个类型为 [Table] 的
    模块。我们在下方写出 [<: Table]，以要求 Coq 检查输出模块包含 [Table]
    所需的全部组件。 *)

Module FunTable (VT : ValType) <: Table.

  Definition V := VT.V.
  Definition default := VT.default.
  Definition key := nat.

  (** [table] 是从键到值的函数。 *)
  Definition table := key -> V.

  Definition empty : table :=
    fun _ => default.

  Definition get (k : key) (t : table) : V :=
    t k.

  Definition set (k : key) (v : V) (t : table) : table :=
    fun k' => if k =? k' then v else t k'.

  (** 实现必须证明接口中作为公理给出的定理。 *)

  Theorem get_empty_default: forall (k : key),
      get k empty = default.
  Proof. intros. unfold get, empty. reflexivity. Qed.

  Theorem get_set_same: forall (k : key) (v : V) (t : table),
      get k (set k v t) = v.
  Proof. intros. unfold get, set. bdall. Qed.

  Theorem get_set_other: forall (k k' : key) (v : V) (t : table),
      k <> k' -> get k' (set k v t) = get k' t.
  Proof. intros. unfold get, set. bdall. Qed.
End FunTable.

(** 作为示例，我们来用字符串作为值实例化 [FunTable]。 *)

Module StringVal.
  Definition V := string.
  Definition default := ""%string.
End StringVal.

Module FunTableExamples.

  Module StringFunTable := FunTable StringVal.
  Import StringFunTable.
  Open Scope string_scope.

  Example ex1 : get 0 empty = "".
  Proof. reflexivity. Qed.

  Example ex2 : get 0 (set 0 "A" empty) = "A".
  Proof. reflexivity. Qed.

  Example ex3 : get 1 (set 0 "A" empty) = "".
  Proof. reflexivity. Qed.

End FunTableExamples.

(** **** 练习： 2 stars，标准，可选 (NatFunTableExamples) *)

(** 定义一个使用 [FunTable] 的模块，实现从键到值的表，其中值的类型为 [nat]，
    默认值为 [0]。编写单元测试来检验 [get] 和 [set] 的行为。 *)

Module NatFunTableExamples.
  (* 在这里填写 *)
End NatFunTableExamples.

(** [] *)

(* ################################################################# *)
(** * 用列表实现 [Table] *)

(** **** 练习： 3 stars，标准 (lists_table) *)

(** 用【关联列表|Association List】实现 [Table]。 *)

Module ListsTable (VT : ValType) <: Table.

  Definition V := VT.V.
  Definition default := VT.default.
  Definition key := nat.
  Definition table := list (key * V).

  Definition empty : table := [].

  Fixpoint get (k : key) (t : table) : V
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Definition set (k : key) (v : V) (t : table) : table
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Theorem get_empty_default: forall (k : key),
      get k empty = default.
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem get_set_same: forall (k : key) (v : V) (t : table),
      get k (set k v t) = v.
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem get_set_other: forall (k k' : key) (v : V) (t : table),
      k <> k' -> get k' (set k v t) = get k' t.
  Proof.
    (* 在这里填写 *) Admitted.

End ListsTable.

(** 实例化你的表，并证明以下事实。 *)

Module StringListsTableExamples.

  Module StringListsTable := ListsTable StringVal.
  Import StringListsTable.
  Open Scope string_scope.

  Example ex1 : get 0 empty = "".
  Proof.
    (* 在这里填写 *) Admitted.

  Example ex2 : get 0 (set 0 "A" empty) = "A".
  Proof.
    (* 在这里填写 *) Admitted.

  Example ex3 : get 1 (set 0 "A" empty) = "".
  Proof.
    (* 在这里填写 *) Admitted.

End StringListsTableExamples.

(** [] *)

(* ################################################################# *)
(** * 用二叉搜索树实现 [Table] *)

(** 用函数和关联列表实现的表显然效率不高。为了获得更高效的实现，我们可以使用
    二叉搜索树（BST）。 *)

Module TreeTable (VT : ValType) <: Table.

  Definition V := VT.V.
  Definition default := VT.default.
  Definition key := nat.
  Definition table := tree V.

  Definition empty : table :=
    @empty_tree V.

  Definition get (k : key) (t: table) : V :=
    lookup default k t.

  Definition set (k : key) (v : V) (t : table) : table :=
    insert k v t.

  (** 我们在 [SearchTree] 中为 [tree] 证明的三条基本等式，让 [Table]
      所需证明的定理轻而易举。 *)

  Theorem get_empty_default: forall (k : key),
      get k empty = default.
  Proof.
    apply lookup_empty.
  Qed.

  Theorem get_set_same: forall (k : key) (v : V) (t : table),
      get k (set k v t) = v.
  Proof.
    intros. unfold get, set. apply lookup_insert_eq.
  Qed.

  Theorem get_set_other: forall (k k' : key) (v : V) (t : table),
      k <> k' -> get k' (set k v t) = get k' t.
  Proof.
    intros. unfold get, set. apply lookup_insert_neq. assumption.
  Qed.

End TreeTable.

(* ################################################################# *)
(** * 带 [elements] 操作的表 *)

(** 现在我们来考虑一个更丰富的接口 [ETable]，它支持 [bound] 和 [elements]
    操作。 *)

(* ================================================================= *)
(** ** [ETable] 的初次尝试 *)

Module Type ETable_first_attempt.

  (** 顾名思义，[Include] 会包含来自 [Table] 的所有声明。这不仅能减少敲击键盘
      的次数，还意味着若我们日后为 [Table] 添加新操作或新类型，它们也会自动
      包含在这里。 *)
  Include Table.

  Parameter bound : key -> table -> bool.
  Parameter elements : table -> list (key * V).

  Axiom elements_complete : forall (k : key) (v : V) (t : table),
      bound k t = true ->
      get k t = v ->
      In (k, v) (elements t).

  Axiom elements_correct : forall (k : key) (v : V) (t : table),
      In (k, v) (elements t) ->
      bound k t = true /\ get k t = v.

End ETable_first_attempt.

(** 我们在 [SearchTree] 中证明了 BST 的 [elements] 操作是正确且完备的。
    因此我们应当能够用 BST 实现 [ETable]。我们来试试看。 *)

Module TreeETable_first_attempt (VT : ValType) <: ETable_first_attempt.

  (** 包含在 [VT] 上实例化的 [TreeTable] 中的所有定义。 *)
  Include TreeTable VT.

  (** 借助 [Include]，我们在此模块中「免费」获得了所有的树操作。例如： *)
  Check get : key -> table -> V.

  Definition bound (k : key) (t : table) : bool :=
    SearchTree.bound k t.

  Definition elements (t : table) : list (key * V) :=
    SearchTree.elements t.

  Theorem elements_complete : forall (k : key) (v : V) (t : table),
      bound k t = true ->
      get k t = v ->
      In (k, v) (elements t).
  Proof.
    intros k v t Hbound Hlookup.
    eapply SearchTree.elements_complete; eauto.
  Qed.

  Theorem elements_correct : forall (k : key) (v : V) (t : table),
      In (k, v) (elements t) ->
      bound k t = true /\ get k t = v.
  Proof.
    intros k v t Hin.
    pose proof (SearchTree.elements_correct) as Hcorrect.
    unfold elements_correct_spec in Hcorrect.
    apply Hcorrect.
    - (** 卡住了！我们不知道 [t] 满足 BST 不变式。 *)
  Admitted.

End TreeETable_first_attempt.

(* ================================================================= *)
(** ** 改进后的 [ETable] *)

(** 要证明 [elements] 正确，我们需要知道树满足 BST 不变式。因此，我们在
    接口中声明函数 [rep_ok]，并将其用作 [table] 类型值的前置条件。同时，我们
    添加公理说明 ADT 的操作会产生满足表示不变式的值，即将其作为后置条件。
    此外，我们还添加了 [bound] 的规约。 *)

Module Type ETable.

  Include Table.

  Parameter rep_ok : table -> Prop.
  Parameter bound : key -> table -> bool.
  Parameter elements : table -> list (key * V).

  (** [empty] 和 [set] 产生合法的表示。 *)

  Axiom empty_ok : rep_ok empty.

  Axiom set_ok : forall (k : key) (v : V) (t : table),
      rep_ok t -> rep_ok (set k v t).

  (** [bound] 的规约： *)

  Axiom bound_empty : forall (k : key),
      bound k empty = false.

  Axiom bound_set_same : forall (k : key) (v : V) (t : table),
      bound k (set k v t) = true.

  Axiom bound_set_other : forall (k k' : key) (v : V) (t : table),
      k <> k' -> bound k' (set k v t) = bound k' t.

  (** [elements] 的规约： *)

  Axiom elements_complete : forall (k : key) (v : V) (t : table),
      rep_ok t ->
      bound k t = true ->
      get k t = v ->
      In (k, v) (elements t).

  Axiom elements_correct : forall (k : key) (v : V) (t : table),
      rep_ok t ->
      In (k, v) (elements t) ->
      bound k t = true /\ get k t = v.

End ETable.

Module TreeETable (VT : ValType) <: ETable.

  Include TreeTable VT.

  Definition rep_ok (t : table) : Prop :=
    BST t.

  Definition bound (k : key) (t : table) : bool :=
    SearchTree.bound k t.

  Definition elements (t : table) : list (key * V) :=
    SearchTree.elements t.

  Theorem empty_ok : rep_ok empty.
  Proof.
    apply empty_tree_BST.
  Qed.

  Theorem set_ok : forall (k : key) (v : V) (t : table),
      rep_ok t -> rep_ok (set k v t).
  Proof.
    apply insert_BST.
  Qed.

  Theorem bound_empty : forall (k : key),
      bound k empty = false.
  Proof.
    reflexivity.
  Qed.

  Theorem bound_set_same : forall (k : key) (v : V) (t : table),
      bound k (set k v t) = true.
  Proof.
    intros k v t. unfold bound, set. induction t; bdall.
  Qed.

  Theorem bound_set_other : forall (k k' : key) (v : V) (t : table),
      k <> k' -> bound k' (set k v t) = bound k' t.
  Proof.
    intros k k' v t Hneq. unfold bound, set. induction t; bdall.
  Qed.

  Theorem elements_complete : forall (k : key) (v : V) (t : table),
      rep_ok t ->
      bound k t = true ->
      get k t = v ->
      In (k, v) (elements t).
  Proof.
    intros k v t Hbound Hlookup.
    pose proof SearchTree.elements_complete as Hcomplete.
    unfold elements_complete_spec in Hcomplete.
    apply Hcomplete; assumption.
  Qed.

  Theorem elements_correct : forall (k : key) (v : V) (t : table),
      rep_ok t ->
      In (k, v) (elements t) ->
      bound k t = true /\ get k t = v.
  Proof.
    intros k v t. simpl. intros Hin.
    pose proof SearchTree.elements_correct as Hcorrect.
    unfold elements_correct_spec in Hcorrect.
    apply Hcorrect; assumption.
  Qed.

End TreeETable.

(** 现在我们可以使用这张表了。 *)

Module StringTreeETableExample.

  Module StringTreeETable := TreeETable StringVal.
  Import StringTreeETable.
  Open Scope string_scope.

  Example ex1 :
    In (0, "A") (elements (set 0 "A" (set 1 "B" empty))).
  Proof.
    apply elements_complete;
      auto using empty_ok, set_ok, bound_set_same, get_set_same.
  Qed.

End StringTreeETableExample.

(* ################################################################# *)
(** * 使用 Coq 模块系统进行封装（进阶） *)

(** 上述函子 [TreeETable] 暴露了内部实现细节，而数据结构课程可能
    教过你，这些细节最好保持私有。例如，树的构造子 [E] 和 [T] 以及 [get]
    的实现都被公开暴露了： *)

Example exposed_trees_ex :
  (StringTreeETableExample.StringTreeETable.get 0 (T E 0 "A" E) = "A")%string.
Proof.
  unfold StringTreeETableExample.StringTreeETable.get. (* 我们可以看到 [lookup] *)
  reflexivity.
Qed.

(** 与许多语言一样，Coq 允许【封装|Encapsulate】这些细节，使它们在
    模块外部不可见。只需将函子类型中的 [<:] 语法改为 [:] 即可。下面的实现
    唯一改动的就是这一个字符。 *)

(** [:] 语法会使模块类型变得【不透明|Opaque】：模块外部的代码只能使用该类型中
    所公开的内容。而 [<:] 语法则会使模块类型保持【透明|Transparent】：模块
    必须符合该类型，但其全部细节依然对外公开。 *)

Module TreeETableFullyEncapsulated (VT : ValType) : ETable.
  Include TreeTable VT.

  Definition rep_ok (t : table) : Prop :=
    BST t.

  Definition bound (k : key) (t : table) : bool :=
    SearchTree.bound k t.

  Definition elements (t : table) : list (key * V) :=
    SearchTree.elements t.

  Theorem empty_ok : rep_ok empty.
  Proof.
    apply empty_tree_BST.
  Qed.

  Theorem set_ok : forall (k : key) (v : V) (t : table),
      rep_ok t -> rep_ok (set k v t).
  Proof.
    apply insert_BST.
  Qed.

  Theorem bound_empty : forall (k : key),
      bound k empty = false.
  Proof.
    reflexivity.
  Qed.

  Theorem bound_set_same : forall (k : key) (v : V) (t : table),
      bound k (set k v t) = true.
  Proof.
    intros k v t. unfold bound, set. induction t; bdall.
  Qed.

  Theorem bound_set_other : forall (k k' : key) (v : V) (t : table),
      k <> k' -> bound k' (set k v t) = bound k' t.
  Proof.
    intros k k' v t Hneq. unfold bound, set. induction t; bdall.
  Qed.

  Theorem elements_complete : forall (k : key) (v : V) (t : table),
      rep_ok t ->
      bound k t = true ->
      get k t = v ->
      In (k, v) (elements t).
  Proof.
    intros k v t Hbound Hlookup.
    pose proof SearchTree.elements_complete as Hcomplete.
    unfold elements_complete_spec in Hcomplete.
    apply Hcomplete; assumption.
  Qed.

  Theorem elements_correct : forall (k : key) (v : V) (t : table),
      rep_ok t ->
      In (k, v) (elements t) ->
      bound k t = true /\ get k t = v.
  Proof.
    intros k v t. simpl. intros Hin.
    pose proof SearchTree.elements_correct as Hcorrect.
    unfold elements_correct_spec in Hcorrect.
    apply Hcorrect; assumption.
  Qed.

End TreeETableFullyEncapsulated.

(** 遗憾的是，这个模块如今封装得过于严密，以至于无法使用： *)

Module OverlyEncapsulatedExample.

  Module StringTreeETableFullyEncapsulated := TreeETableFullyEncapsulated StringVal.
  Import StringTreeETableFullyEncapsulated.
  Open Scope string_scope.

  Fail Example ex1 : get 0 empty = "".
  (* 失败并报错，提示 [""] 的类型不是 [V] *)

End OverlyEncapsulatedExample.

(** 问题在于，该模块现在不仅隐藏了内部实现，还隐藏了值类型 [V]。该函子
    是在 [StringVal] 上实例化的，而 [StringVal] 将该类型定义为 [string]。
    但函子的输出类型为 [ETable]，除了说明 [V] 是一个 [Type] 之外，没有透露
    关于 [V] 的任何信息。注意下面命令的输出中，[V] 像公理一样被打印出来，
    表明外部对其实现一无所知： *)

Print OverlyEncapsulatedExample.StringTreeETableFullyEncapsulated.V.

(** 我们需要有选择地暴露某些实现细节。刚才我们已经看到应当暴露 [V]。
    除此之外，我们还希望暴露 [default]。借助 Coq 模块系统的一项高级特性，
    我们可以做到这一点。Coq 手册并未为该特性命名，但 OCaml（Coq 的实现语言）
    称其为【共享约束|Sharing Constraint】，因此我们在此沿用这一术语。
    共享约束允许我们限定不同模块之间共享的定义必须相同。 *)

Module Type SimpleTable.
  Parameter key : Type.
  Parameter V : Type.
  Parameter default : V.
  Parameter table : Type.
  (* 为使示例简洁，此处省略其余部分。 *)
End SimpleTable.

Module SimpleStringTable1 : SimpleTable.
  Definition key := nat.
  Definition V := string.
  Definition default : string := "".
  Definition table := tree V.
End SimpleStringTable1.

(* [V] 是抽象的。 *)
Print SimpleStringTable1.V.

Module Type SimpleTable2 := SimpleTable with Definition V := string.

Module SimpleStringTable2 : SimpleTable2.
  Definition key := nat.
  Definition V := string.
  Definition default : string := "".
  Definition table := tree V.
End SimpleStringTable2.

(* [V] 已被暴露，但 [default] 仍是抽象的。 *)
Print SimpleStringTable2.V.
Print SimpleStringTable2.default.

Module Type SimpleTable3 := SimpleTable
  with Definition V := string
  with Definition default := ""%string.

Module SimpleStringTable3 : SimpleTable3.
  Definition key := nat.
  Definition V := string.
  Definition default : string := "".
  Definition table := tree V.
End SimpleStringTable3.

(* [V] 和 [default] 均已被暴露。 *)
Print SimpleStringTable3.V.
Print SimpleStringTable3.default.

(** 下面运用共享约束，在基于树的表实现中暴露 [V] 和 [default]。 *)

Module TreeETableEncapsulated (VT : ValType) : (ETable with Definition V := VT.V with Definition default := VT.default).

  Include TreeTable VT.

  Definition rep_ok (t : table) : Prop :=
    BST t.

  Definition bound (k : key) (t : table) : bool :=
    SearchTree.bound k t.

  Definition elements (t : table) : list (key * V) :=
    SearchTree.elements t.

  Theorem empty_ok : rep_ok empty.
  Proof.
    apply empty_tree_BST.
  Qed.

  Theorem set_ok : forall (k : key) (v : V) (t : table),
      rep_ok t -> rep_ok (set k v t).
  Proof.
    apply insert_BST.
  Qed.

  Theorem bound_empty : forall (k : key),
      bound k empty = false.
  Proof.
    reflexivity.
  Qed.

  Theorem bound_set_same : forall (k : key) (v : V) (t : table),
      bound k (set k v t) = true.
  Proof.
    intros k v t. unfold bound, set. induction t; bdall.
  Qed.

  Theorem bound_set_other : forall (k k' : key) (v : V) (t : table),
      k <> k' -> bound k' (set k v t) = bound k' t.
  Proof.
    intros k k' v t Hneq. unfold bound, set. induction t; bdall.
  Qed.

  Theorem elements_complete : forall (k : key) (v : V) (t : table),
      rep_ok t ->
      bound k t = true ->
      get k t = v ->
      In (k, v) (elements t).
  Proof.
    intros k v t Hbound Hlookup.
    pose proof SearchTree.elements_complete as Hcomplete.
    unfold elements_complete_spec in Hcomplete.
    apply Hcomplete; assumption.
  Qed.

  Theorem elements_correct : forall (k : key) (v : V) (t : table),
      rep_ok t ->
      In (k, v) (elements t) ->
      bound k t = true /\ get k t = v.
  Proof.
    intros k v t. simpl. intros Hin.
    pose proof SearchTree.elements_correct as Hcorrect.
    unfold elements_correct_spec in Hcorrect.
    apply Hcorrect; assumption.
  Qed.

End TreeETableEncapsulated.

Module NicelyEncapsulatedExample.

  Module StringTreeETableEncapsulated := TreeETableEncapsulated StringVal.
  Import StringTreeETableEncapsulated.
  Open Scope string_scope.

  Example ex1 : get 0 empty = "".
  Proof.
    (* 由于 [get] 已被封装，我们无法直接化简。 *)
    Fail reflexivity.
    (* 但我们可以使用接口中暴露出的规约。 *)
    apply get_empty_default.
  Qed.

  (* 由于 [tree] 已被封装，我们不能再通过 [T] 和 [E] 构造树了。 *)
  Fail Example ex2 : get 0 (T E 0 "A" E) = "A".
End NicelyEncapsulatedExample.

(** 请注意我们欣喜地达成的目标：我们可以完全依据 ADT 的规约来推理其行为，
    而不必依赖实现代码。这正是现实代码中接口规约注释所力求实现的效果。 *)

(** **** 练习： 4 stars，高级，可选 (elements_spec) *)

(** 为基于树的表设计一个良好封装的接口与实现，暴露 [SearchTree] 中
    [elements] 的其余规约，包括正确性与完备性的逆命题、有序性以及无重复性。
    欢迎将你的解答发送给我们，以便我们收录！ *)

(** [] *)

(* ################################################################# *)
(** * 基于模型的规约 *)

(** 上述接口都基于表的等式规约。现在我们来考察【基于模型的规约|Model-Based
    Specification】。回顾 [SearchTree]，在这种规约风格中，我们：

    - 引入一个【抽象函数|Abstraction Function】（或【抽象关系|Abstraction
      Relation】），将 ADT 实现中的【具体值|Concrete Value】与某个已被充分
      理解的类型中的【抽象值|Abstract Value】关联起来；并且

    - 证明具体操作与抽象操作以合理的方式相互对应。 *)

(** 我们先定义一个新的映射操作 [bound]，并重新定义已有操作，使接下来要编写的
    表规约更加清晰。 *)

Definition map_update {V : Type}
           (k : key) (v : V) (m : partial_map V) : partial_map V :=
  update m k v.

Definition map_find {V : Type} := @find V.

Definition empty_map {V : Type} := @Maps.empty V.

(** 现在我们可以为表定义一个接口，其中包含抽象函数 [Abs] 以及用它编写的
    规约。 *)

Module Type ETableAbs.

  Parameter table : Type.
  Definition key := nat.
  Parameter V : Type.
  Parameter default : V.

  Parameter empty : table.
  Parameter get : key -> table -> V.
  Parameter set : key -> V -> table -> table.
  Parameter bound : key -> table -> bool.
  Parameter elements : table -> list (key * V).

  Parameter Abs : table -> partial_map V.
  Parameter rep_ok : table -> Prop.

  Axiom empty_ok :
      rep_ok empty.

  Axiom set_ok : forall (k : key) (v : V) (t : table),
      rep_ok t -> rep_ok (set k v t).

  Axiom empty_relate :
      Abs empty = empty_map.

  Axiom bound_relate : forall (t : table) (k : key),
      rep_ok t ->
      map_bound k (Abs t) = bound k t.

  Axiom lookup_relate : forall (t : table) (k : key),
      rep_ok t ->
      map_find default k (Abs t) = get k t.

  Axiom insert_relate : forall (t : table) (k : key) (v : V),
      rep_ok t ->
      map_update k v (Abs t) = Abs (set k v t).

  Axiom elements_relate : forall (t : table),
      rep_ok t ->
      Abs t = map_of_list (elements t).

End ETableAbs.

(** **** 练习： 4 stars，标准 (list_etable_abs) *)

(** 使用关联列表作为表示类型来实现 [ETableAbs]。 *)

Module ListETableAbs (VT : ValType) <: ETableAbs.

  Definition V := VT.V.
  Definition default := VT.default.
  Definition key := nat.
  Definition table := list (key * V).

  Definition empty : table
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Fixpoint get (k : key) (t : table) : V
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Definition set (k : key) (v : V) (t : table) : table
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Fixpoint bound (k : key) (t : table) : bool
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Definition elements (t : table) : list (key * V)
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Definition Abs (t : table) : partial_map V
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Definition rep_ok (t : table) : Prop
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Theorem empty_ok : rep_ok empty.
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem set_ok : forall (k : key) (v : V) (t : table),
      rep_ok t -> rep_ok (set k v t).
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem empty_relate :
    Abs empty = empty_map.
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem bound_relate : forall (t : table) (k : key),
      rep_ok t ->
      map_bound k (Abs t) = bound k t.
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem lookup_relate : forall (t : table) (k : key),
      rep_ok t ->
      map_find default k (Abs t) = get k t.
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem insert_relate : forall (t : table) (k : key) (v : V),
      rep_ok t ->
      map_update k v (Abs t) = Abs (set k v t).
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem elements_relate : forall (t : table),
      rep_ok t ->
      Abs t = map_of_list (elements t).
  Proof.
    (* 在这里填写 *) Admitted.

End ListETableAbs.

(* 为自动评分实例化函子。 *)
Module StringListETableAbs := ListETableAbs StringVal.

(** [] *)

(** **** 练习： 3 stars，标准，可选 (TreeTableModel)

    使用 [SearchTree] 中的抽象函数 [Abs] 给出 [ETableAbs] 的一个实现。
    所有 [relate] 公理的证明都只需简单应用该章中已作为练习证明过的引理。 *)

(* 不要修改下面这行： *)
Definition manual_grade_for_TreeTableModel : option (nat*string) := None.

(** [] *)

(** **** 练习： 2 stars，高级，可选 (TreeTableModel') *)

(** 重复上一练习，这次改用 [SearchTree] 中的另一抽象函数 [Abs']。
    提示：只需微调你在上一练习中的解答即可。 *)

(** [] *)

(* ################################################################# *)
(** * ADT 验证小结 *)

(** 使用等式规约时：

    - 定义一个【表示不变式|Representation Invariant】，用以刻画
      【表示类型|Representation Type】中的哪些值是合法的。证明表示类型上的
      每个操作都【保持|Preserve】该表示不变式。

    - 借助该表示不变式，验证等式规约。

    使用基于模型的规约时：

    - 定义表示不变式并验证各操作对其的保持性。

    - 定义一个【抽象函数|Abstraction Function】，将表示类型关联到另一个
      更易于推理的类型。

    - 证明抽象类型与具体类型的操作与该抽象函数可交换。 *)

(* ################################################################# *)
(** * 另一个 ADT：队列 *)

(** 下面是先进先出（FIFO）队列的接口与【代数规约|Algebraic Specification】。
    为确保操作都是全函数，[peek] 接受一个默认值，而 [deq] 作用于空队列时返回
    空队列。 *)

Module Type Queue.
  Parameter V : Type.
  Parameter queue : Type.
  Parameter empty: queue.
  Parameter is_empty : queue -> bool.
  Parameter enq : queue -> V -> queue.
  Parameter deq : queue -> queue.
  Parameter peek : V -> queue -> V.
  Axiom is_empty_empty : is_empty empty = true.
  Axiom is_empty_nonempty : forall q v, is_empty (enq q v) = false.
  Axiom peek_empty : forall d, peek d empty = d.
  Axiom peek_nonempty : forall d q v, peek d (enq q v) = peek v q.
  Axiom deq_empty : deq empty = empty.
  Axiom deq_nonempty : forall q v, deq (enq q v) = if is_empty q then q else enq (deq q) v.
End Queue.

(** **** 练习： 3 stars，标准 (list_queue) *)

(** 实现上述接口并验证你的实现。使用 [list V] 作为表示类型。至少有一个操作
    需要线性时间，我们建议将该操作选为 [enq]。所有证明都应当相当容易。 *)

Module ListQueue <: Queue.
  Definition V := nat. (* 为简便起见 *)
  Definition queue := list V.

  Definition empty : queue
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Definition is_empty (q : queue) : bool
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Definition enq (q : queue) (v : V) : queue
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Definition deq (q : queue) : queue
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Definition peek (default : V) (q : queue) : V
    (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

  Theorem is_empty_empty : is_empty empty = true.
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem is_empty_nonempty : forall q v,
      is_empty (enq q v) = false.
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem peek_empty : forall d,
      peek d empty = d.
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem peek_nonempty : forall d q v,
      peek d (enq q v) = peek v q.
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem deq_empty :
    deq empty = empty.
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem deq_nonempty : forall q v,
      deq (enq q v) = if is_empty q then q else enq (deq q) v.
  Proof.
    (* 在这里填写 *) Admitted.

End ListQueue.

(** [] *)

(** 下面是队列的接口与基于模型的规约。我们省略了 [rep_ok]，因为我们打算采用
    的实现不需要表示不变式。 *)

Module Type QueueAbs.
  Parameter V : Type.
  Parameter queue : Type.
  Parameter empty : queue.
  Parameter is_empty : queue -> bool.
  Parameter enq : queue -> V -> queue.
  Parameter deq : queue -> queue.
  Parameter peek : V -> queue -> V.
  Parameter Abs : queue -> list V.
  Axiom empty_relate : Abs empty = [].
  Axiom enq_relate : forall q v,  Abs (enq q v) = (Abs q) ++ [v].
  Axiom peek_relate : forall d q, peek d q = hd d (Abs q).
  Axiom deq_relate : forall q, Abs (deq q) = tl (Abs q).
End QueueAbs.

(** **** 练习： 3 stars，标准 (two_list_queue) *)

(** 下面是用两个列表给出的 [QueueAbs] 实现。它达到了均摊常数时间的性能，
    较单列表实现有所改进。请验证该实现。 *)

Module TwoListQueueAbs <: QueueAbs.
  Definition V := nat. (* 为简便起见 *)

  Definition queue : Type := list V * list V.

  (* [(f, b)] 表示一个由前列表 [f] 和后列表 [b] 组成的队列，其中后列表按
     逆序存储。 *)
  Definition Abs '((f, b) : queue) : list V :=
    f ++ (rev b).

  Definition empty : queue :=
    ([], []).

  Definition is_empty (q: queue) :=
    match q with
    | ([], []) => true
    | _ => false
    end.

  Definition enq '((f, b) : queue) (v : V) :=
    (f, v :: b).

  Definition deq (q : queue) :=
    match q with
    | ([], []) => ([], [])
    | ([], b) =>
      match rev b with
      | [] => ([], [])
      | _ :: f => (f, [])
      end
    | (_ :: f, b) => (f, b)
    end.

  Definition peek (d : V) (q : queue) :=
    match q with
    | ([], []) => d
    | ([], b) =>
      match rev b with
      | [] => d
      | v :: _ => v
      end
    | (v :: _, _) => v
    end.

  Theorem empty_relate : Abs empty = [].
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem enq_relate : forall q v,
      Abs (enq q v) = (Abs q) ++ [v].
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem peek_relate : forall d q,
      peek d q = hd d (Abs q).
  Proof.
    (* 在这里填写 *) Admitted.

  Theorem deq_relate : forall q,
      Abs (deq q) = tl (Abs q).
  Proof.
    (* 在这里填写 *) Admitted.

End TwoListQueueAbs.

(** [] *)

(* ################################################################# *)
(** * 表示不变式与子集类型 *)

(** 在迄今为止的规约中，每当需要强制满足某个表示不变式时，我们都不得不
    将其添加为操作的前置条件和后置条件。例如，表的 [get] 操作的正确性依赖于
    其输入 [table] 满足 [rep_ok]。我们不得不写出形如
    [forall (t : table), rep_ok t -> ...] 的命题：类型 [table] 中包含许多值，
    而我们通过要求 [rep_ok] 对其成立来剔除其中一部分值。 *)

(** Coq 允许直接表达「某类型的值必须满足某个命题」这一要求。类型

      {x : A | P}

    表示所有类型为 [A] 且满足性质 [P]（其本身类型为 [A -> Prop]）的值 [x]
    构成的类型。这一记法刻意呼应了数学中的集合构造记法。此类类型称为
    【子集类型|Subset Type】。 *)

(* ================================================================= *)
(** ** 示例：偶自然数 *)

(** 我们可以利用标准库中的性质 [Nat.Even] 来定义偶自然数的子集类型： *)

Definition even_nat := {x : nat | Nat.Even x}.

(** 但当我们试图说明 [2] 是一个 [even_nat] 时，Coq 拒绝了该定义： *)

Fail Definition two : even_nat := 2.

(** 问题在于 [2] 是一个 [nat]，而我们尚未证明 [Nat.Even 2]。这个证明
    很简单： *)

Lemma Even2 : Nat.Even 2.
Proof. exists 1. reflexivity. Qed.

(** 现在我们可以提供该证明，让 Coq 相信 [two] 是一个 [even_nat]。我们可以用
    函数 [exist] 做到这一点，其名称意指「存在 [x : A] 使得 [P x]」。 *)

Check exist : forall {A : Type} (P : A -> Prop) (x : A), P x -> {x : A | P x}.

Definition two : even_nat := exist Nat.Even 2 Even2.

(** 构造 [two] 的另一种方式是进入 Coq 的证明脚本模式并使用策略。我们在
    [ProofObjects] 中曾简要见过这种做法。 *)

Definition two' : even_nat.
Proof.
  apply exist with (x := 2).
  exists 1. reflexivity.
Defined.

(** 这种技巧在使用子集类型时非常有用，因为它能帮我们更轻松地构造证明
    对象，而不必亲手书写它们。 *)

(** 类型为 [even_nat] 的值就像一个「包裹」，里面装着一个 [nat] 以及该 [nat]
    为偶数的证明。我们必须使用函数从包裹中取出这些组成部分。 *)

Fail Example plus_two : 1 + two = 3.

Check proj1_sig : forall {A : Type} {P : A -> Prop} (e : {x : A | P x}), A.

Example plus_two : 1 + proj1_sig two = 3.
Proof. reflexivity. Qed.

Check proj2_sig : forall {A : Type} {P : A -> Prop} (e : {x : A | P x}), P (proj1_sig e).

Example Even2' : Nat.Even 2 := proj2_sig two.

(* ================================================================= *)
(** ** 定义子集类型 *)

(** 与我们在 Coq 逻辑中见过的几乎所有其他东西一样，子集类型实际上也是
    定义在标准库中，而非语言内置的。 *)

Module SigSandbox.

  (** 子集类型只是 [sig] 的一种语法记法： *)

  Inductive sig {A : Type} (P : A -> Prop) : Type :=
  | exist (x : A) : P x -> sig P.

  Notation "{ x : A | P }" := (sig A (fun x => P)).

  (** 名称 [sig] 是希腊大写字母西格玛（sigma）的缩写，因为子集类型类似于
      类型论中的【Sigma 类型|Sigma Type】，又称【依值和|Dependent Sum】。 *)

  (** 子集类型与存在量化颇为相似。回顾后者的定义方式： *)

  Inductive ex {A : Type} (P : A -> Prop) : Prop :=
  | ex_intro (x : A) : P x -> ex P.

  (** 唯一的区别在于 [sig] 构造的是 [Type]，而 [ex] 构造的是 [Prop]。
      也就是说，前者具有计算内容，而后者则是逻辑性的。因此我们可以通过模式
      匹配从 [sig] 中取出见证，却无法对 [ex] 这样做。 *)

  Definition proj1_sig {A : Type} {P : A -> Prop} (e : sig P) : A :=
    match e with
    | exist _ x _ => x
    end.

  Definition proj2_sig {A : Type} {P : A -> Prop} (e : sig P) : P (proj1_sig e) :=
    match e with
    | exist _ _ p => p
    end.

  Fail Definition proj1_ex {A : Type} {P : A -> Prop} (e : ex P) : A :=
    match e with
    | ex_intro _ x _ => x
    end.

End SigSandbox.

(* ================================================================= *)
(** ** 示例：向量 *)

(** 【向量|Vector】是已知长度的列表。类型 [vector X] 包含满足特定表示不变式
    的值 [(xs, n)]：[n] 必须是 [xs] 的长度。 *)

Definition vector (X : Type) :=
  { '(xs, n) : list X * nat | length xs = n }.

(** 类型本身强制执行了该表示不变式，因为若不先证明不变式成立，就无法构造出
    类型为 [vector X] 的值。 *)

(** **** 练习： 1 star，标准 (a_vector) *)

(** 构造任意一个你喜欢的向量。 *)

Example a_vector : vector nat.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (vector_cons_correct) *)

(** 定义向量上的 cons 操作。记得以 [Defined] 而非 [Qed] 结束。 *)

Definition vector_cons {X : Type} (x : X) (v : vector X) : vector X.
Proof.
  (* 在这里填写 *) Admitted.

(** 证明你所定义的 cons 操作的正确性。 *)

Definition list_of_vector {X : Type} (v : vector X) : list X :=
  fst (proj1_sig v).

Theorem vector_cons_correct : forall (X : Type) (x : X) (v : vector X),
    list_of_vector (vector_cons x v) = x :: (list_of_vector v).
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准 (vector_app_correct) *)

(** 定义向量上的追加（append）操作。 *)

Definition vector_app {X : Type} (v1 v2 : vector X) : vector X.
Proof.
  (* 在这里填写 *) Admitted.

(** 证明你所定义的追加操作的正确性。 *)

Theorem vector_app_correct : forall (X : Type) (v1 v2 : vector X),
    list_of_vector (vector_app v1 v2) =
    list_of_vector v1 ++ list_of_vector v2.
Proof.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 用子集类型强制满足 BST 不变式 *)

(** 下面我们用子集类型重新实现带 [elements] 操作的基于树的表。此前我们
    不得不在接口与规约中添加 [rep_ok]，而借助子集类型，我们可以将其省去。 *)

Module Type ETableSubset.

  Include Table.

  (** 注意：此处完全没有 [rep_ok]。 *)

  Parameter bound : key -> table -> bool.
  Parameter elements : table -> list (key * V).

  Axiom bound_empty : forall (k : key),
      bound k empty = false.

  Axiom bound_set_same : forall (k : key) (v : V) (t : table),
      bound k (set k v t) = true.

  Axiom bound_set_other : forall (k k' : key) (v : V) (t : table),
      k <> k' -> bound k' (set k v t) = bound k' t.

  Axiom elements_complete : forall (k : key) (v : V) (t : table),
      bound k t = true ->
      get k t = v ->
      In (k, v) (elements t).

  Axiom elements_correct : forall (k : key) (v : V) (t : table),
      In (k, v) (elements t) ->
      bound k t = true /\ get k t = v.

End ETableSubset.

Module TreeETableSubset (VT : ValType) <: ETableSubset.

  Definition V := VT.V.
  Definition default := VT.default.
  Definition key := nat.

  (** [table] 现在必须强制满足 [BST]。 *)
  Definition table := { t : tree V | BST t }.

  (** 现在，我们不必单独证明各操作返回合法表示，而是将这些证明直接「内嵌」
      到操作定义之中。 *)
  Definition empty : table.
  Proof.
    apply (exist _ empty_tree).
    apply empty_tree_BST.
  Defined.

  (** 现在我们插入一次投影来取出底层的树。 *)
  Definition get (k : key) (t : table) : V :=
    lookup default k (proj1_sig t).

  Definition set (k : key) (v : V) (t : table) : table.
  Proof.
    destruct t as [t Ht].
    apply (exist _ (insert k v t)).
    apply insert_BST. assumption.
  Defined.

  Definition bound (k : key) (t : table) : bool :=
    SearchTree.bound k (proj1_sig t).

  Definition elements (t : table) : list (key * V) :=
    elements (proj1_sig t).

  Theorem get_empty_default: forall (k : key),
      get k empty = default.
  Proof.
    apply lookup_empty.
  Qed.

  (** 其余证明只需稍作修改：解构表以得到树及其表示不变式，并在需要时使用
      后者即可。 *)

  Theorem get_set_same: forall (k : key) (v : V) (t : table),
      get k (set k v t) = v.
  Proof.
    intros. unfold get, set.
    destruct t as [t Hbst]. simpl.
    apply lookup_insert_eq.
  Qed.

  Theorem get_set_other: forall (k k' : key) (v : V) (t : table),
      k <> k' -> get k' (set k v t) = get k' t.
  Proof.
    intros. unfold get, set.
    destruct t as [t Hbst]. simpl.
    apply lookup_insert_neq. assumption.
  Qed.

  Theorem bound_empty : forall (k : key),
      bound k empty = false.
  Proof.
    reflexivity.
  Qed.

  Theorem bound_set_same : forall (k : key) (v : V) (t : table),
      bound k (set k v t) = true.
  Proof.
    intros k v t. unfold bound, set.
    destruct t as [t Hbst]. simpl in *.
    induction t; inv Hbst; bdall.
  Qed.

  Theorem bound_set_other : forall (k k' : key) (v : V) (t : table),
      k <> k' -> bound k' (set k v t) = bound k' t.
  Proof.
    intros k k' v t Hneq. unfold bound, set.
    destruct t as [t Hbst]. simpl in *.
    induction t; inv Hbst; bdall.
  Qed.

  Theorem elements_complete : forall (k : key) (v : V) (t : table),
      bound k t = true ->
      get k t = v ->
      In (k, v) (elements t).
  Proof.
    intros k v t Hbound Hlookup.
    pose proof SearchTree.elements_complete as Hcomplete.
    unfold elements_complete_spec in Hcomplete.
    apply Hcomplete with default; try assumption.
  Qed.

  Theorem elements_correct : forall (k : key) (v : V) (t : table),
      In (k, v) (elements t) ->
      bound k t = true /\ get k t = v.
  Proof.
    intros k v t. simpl. intros Hin.
    pose proof SearchTree.elements_correct as Hcorrect.
    unfold elements_correct_spec in Hcorrect.
    apply Hcorrect; try assumption.
    destruct t as [t Hbst]. assumption.
  Qed.

End TreeETableSubset.

(** **** 练习： 4 stars，高级 (ListsETable) *)

(** 使用不允许包含重复键的关联列表实现 [ETableSubset]，并用子集类型强制满足
    该表示不变式。注意你无需保持列表有序，因此 [elements] 的实现应当非常简单：
    直接返回该关联列表即可。不过 [set] 的实现将是线性时间操作。 *)

(* 不要修改下面这行： *)
Definition manual_grade_for_ListsETable : option (nat*string) := None.
(** [] *)

(* 2026-12-11 18:07 *)
