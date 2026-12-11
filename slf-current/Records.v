(** * Records: 关于记录体的推理 *)

Set Implicit Arguments.
From SLF Require Import LibSepReference LibSepTLCbuffer.
From SLF Require Import Arrays. Import Realization.

Implicit Types P : Prop.
Implicit Types H : hprop.
Implicit Types Q : val->hprop.
Implicit Type p q : loc.
Implicit Type k : nat.
Implicit Type i : int.
Implicit Type n z : nat.
Implicit Type v : val.
Implicit Type L : list val.

(* ################################################################# *)
(** * 第一遍 *)

(** 本章介绍如何在【分离逻辑|Separation Logic】中为 ML 风格的【记录体|Record】操作编写
    【规约|Specification】。在类 ML 语言中，记录体是一个已分配的对象，其
    【头部|Header】字段存储了该记录体的【字段|Field】数量。具体而言，每个字段都存储在
    相对于头部的特定【偏移量|Offset】处。例如，考虑分配在位置 [p] 处的可变列表单元，
    它在内存中表示为：

    - 位置 [p] 处的头部，存储字段数量，即值 [2]；
    - 位置 [p+1] 处的单元，存储头字段的内容；
    - 位置 [p+2] 处的单元，存储尾字段的内容。

    因此，在底层上，这样一个记录体可以用如下【堆谓词|Heap Predicate】表示：
    [(hheader 2 p) \* ((p+1) ~~> x) \* ((p+2) ~~> q)]。为避免向最终用户暴露
    【指针算术|Pointer Arithmetic】，我们引入谓词 [hfield p k v]（记作
    [p`.k ~~> v]），用以描述位于位置 [p] 的记录体中名为 [k] 的字段内容。

    本章首先介绍【表示谓词|Representation Predicate】[hfield]，以及用于一次性描述
    所有字段的更高层谓词 [hrecord]。第二部分介绍访问与分配操作的规约。最后一部分解释
    如何使用【块分配|Block Allocation】与指针算术来实现并验证这些操作。 *)

(* ================================================================= *)
(** ** 单个记录体字段的表示 *)

(** 我们假定每个字段名都对应一个非负偏移量。令 [field] 表示字段名的类型，它是 [nat]
    的别名。 *)

Definition field : Type := nat.

(** 谓词 [hfield p k v]（记作 [p`.k ~~> v]）断言记录体 [p] 的字段 [k] 存储了值 [v]。
    该谓词作为【抽象谓词|Abstract Predicate】呈现给最终用户。在内部，它可以通过指针算术
    来定义。 *)

Definition hfield (p:loc) (k:field) (v:val) : hprop :=
  (p+1+k)%nat ~~> v.

Global Opaque hfield.

Notation "p `. k '~~>' v" := (hfield p k v)
  (at level 32, k at level 0, no associativity,
   format "p `. k  '~~>'  v").

(** 书写 [(hheader 2 p) \* (p`.head ~~> x) \* (p`.tail ~~> q)] 来描述一个列表单元记录体
    显得相当冗长，且操作起来十分繁琐。为改善这一状况，我们为记录体引入一种通用的表示谓词。
    借助该谓词，我们可以将同一个列表单元简洁地描述为
    [p ~~~>`{ head := x; tail := q }]。

    下文将通过引入堆谓词 [hfields] 与 [hrecords] 来展示如何实现这一【记法|Notation】。
    这些谓词将用于表述记录体操作的【小足迹|Small-Footprint】与
    【大足迹|Large-Footprint】规约。 *)

(* ================================================================= *)
(** ** 字段集合的表示 *)

(** 一个记录体字段被描述为字段名与该字段所存值的二元组。 *)

Definition hrecord_field : Type := (field * val).

(** 一个记录体被描述为字段的列表。 *)

Definition hrecord_fields : Type := list hrecord_field.

(** 我们令【元变量|Metavariable】[kvs] 遍历此类列表。 *)

Implicit Types kvs : hrecord_fields.

(** 堆谓词 [hfields kvs p] 断言，在位置 [p] 处可以找到列表 [kvs] 所描述的各字段表示。
    谓词 [hfields kvs p] 在列表 [kvs] 上递归定义。若 [kvs] 为空，则该谓词描述空堆谓词。
    否则，[kvs] 分解为表头 [(k,v)] 与表尾 [kvs']。谓词 [p`.k ~~> v] 描述偏移量 [k]
    处内容为 [v] 的字段，谓词 [hfields kvs' p] 则描述其余字段。 *)

Fixpoint hfields (kvs:hrecord_fields) (p:loc) : hprop :=
  match kvs with
  | nil => \[]
  | (k,v)::kvs' => (p`.k ~~> v) \* (hfields kvs' p)
  end.

(** 头字段为 [x]、尾字段为 [q] 的列表单元由列表 [(head,x)::(tail,q)::nil] 表示。为支持
    [`{ head := x; tail := q }] 这一语法，我们引入以下记法。出于与
    【强制转换|Coercion】相关的技术原因，我们需要分别定义用于语法分析的记法（其中包含向类型
    [val] 的类型转换）与用于打印输出的记法（其中不包含此类转换）。 *)

Notation "`{ k1 := v1 }" :=
  ((k1,(v1:val))::nil)
  (at level 0, k1 at level 0, only parsing).

Notation "`{ k1 := v1 ; k2 := v2 }" :=
  ((k1,(v1:val))::(k2,(v2:val))::nil)
  (at level 0, k1, k2 at level 0, only parsing).

Notation "`{ k1 := v1 ; k2 := v2 ; k3 := v3 }" :=
  ((k1,(v1:val))::(k2,(v2:val))::(k3,(v3:val))::nil)
  (at level 0, k1, k2, k3 at level 0, only parsing).

Notation "`{ k1 := v1 }" :=
  ((k1,v1)::nil)
  (at level 0, k1 at level 0, only printing).

Notation "`{ k1 := v1 ; k2 := v2 }" :=
  ((k1,v1)::(k2,v2)::nil)
  (at level 0, k1, k2 at level 0, only printing).

Notation "`{ k1 := v1 ; k2 := v2 ; k3 := v3 }" :=
  ((k1,v1)::(k2,v2)::(k3,v3)::nil)
  (at level 0, k1, k2, k3 at level 0, only printing).

Open Scope val_scope.

(* ================================================================= *)
(** ** 记录体的表示 *)

(** 堆谓词 [hrecord kvs p] 不仅涵盖记录体的所有字段，还涵盖其头部，从而描述整个记录体。
    各单元由 [hfields kvs p] 描述，头部由 [hheader n p] 描述，其中 [n] 应满足列表
    [kvs] 中的键介于 [0]（含）与 [n]（不含）之间。

    更宽松的 [hrecord kvs p] 定义会允许列表 [kvs] 中的字段任意【排列|Permutation】。
    然而，为避免与排列相关的复杂性，本课程作出简化假定：字段始终按偏移量顺序排列。

    辅助谓词 [maps_all_fields z kvs] 断言，【关联列表|Association List】[kvs] 中的键
    恰好对应由前 [n] 个自然数组成的序列，即 [0; 1; ...; n-1]。 *)

Definition maps_all_fields (n:nat) (kvs:hrecord_fields) : Prop :=
  LibList.map fst kvs = nat_seq 0 n.

(** 谓词 [hrecord kvs p] 利用 [maps_all_fields n kvs]，将头部存储的值 [n] 与描述字段
    内容的关联列表 [kvs] 关联起来。 *)

Definition hrecord (kvs:hrecord_fields) (p:loc) : hprop :=
  \exists n, hheader n p \* hfields kvs p \* \[maps_all_fields n kvs].

(** 我们为 [hrecord kvs p] 引入记法 [p ~~~> kvs]，从而可以书写诸如
    [p ~~~>`{ head := x; tail := q }] 之类的表达式。 *)

Notation "p '~~~>' kvs" := (hrecord kvs p)
  (at level 32).

(** 下面的引理可用于将具体的 [hrecord] 谓词转换为一个 [hheader] 与若干 [hfield] 谓词
    的合取。在下列陈述中，[LibListExec.length] 是 [LibList.length] 的一个变体，它能在
    Rocq 中通过 [simpl] 或 [reflexivity] 直接计算。 *)

Lemma hrecord_elim : forall p kvs,
  hrecord kvs p ==> hheader (LibListExec.length kvs) p \* hfields kvs p.
Proof using.
  intros. unfold hrecord. xpull. intros z Hz. xsimpl. xsimpl.
  rewrite LibListExec.length_eq. applys himpl_of_eq. fequal. gen Hz.
  unfold maps_all_fields. generalize 0%nat. gen z.
  induction kvs; intros; destruct z as [|z']; rew_listx in *; tryfalse.
  { math. } { inverts Hz. forwards*: IHkvs H1. math. }
Qed.

(** 例如，下面展示如何将 [p ~~~> `{ head := x ; tail := q }] 转换为 [hheader 2 p]、
    [p`.head ~~> x] 与 [p`.tail ~~> q] 的合取。 *)

Definition head : field := 0%nat.
Definition tail : field := 1%nat.

Lemma demo_hrecord_intro_elim : forall p x q,
      p ~~~> `{ head := x ; tail := q } ==> \[].
Proof using. intros. xchange hrecord_elim; simpl. Abort.

(* ================================================================= *)
(** ** 关于记录体字段读取的推理 *)

Declare Scope trm_scope_ext.

(** 读取操作由形如 [val_get_field k p] 的表达式描述，其中 [k] 表示字段名，[p] 表示
    记录体的位置。

    请注意，[k]【并非】类型为 [val] 的程序值，而是自然数的名称。

    表达式 [val_get_field] 的类型为 [field -> val]；对于给定的字段 [k]，表达式
    [val_get_field k] 是一个值，可以在程序语法中应用于指针 [p]。 *)

Parameter val_get_field : field -> val.

(** 读取操作 [val_get_field k p] 记作 [p`.k]。 *)

Notation "t1 '`.' k" :=
  (val_get_field k t1)
  (in custom trm at level 56, k at level 0, format "t1 '`.' k" )
  : trm_scope_ext.

(** 操作 [val_get_field k p] 可以在三个层次上编写规约。

    首先，其小足迹规约在单个字段的层次上运作，由 [p`.k ~~> v] 描述。该规约与 [val_get]
    的规约非常相似，返回值恰好为 [v]。 *)

Parameter triple_get_field : forall p k v,
  triple (val_get_field k p)
    (p`.k ~~> v)
    (fun r => \[r = v] \* (p`.k ~~> v)).

(** 其次，读取操作 [val_get_field] 可以相对于形如 [hfields kvs p] 的字段列表来编写规约。
    为此，我们引入名为 [hfields_lookup] 的函数，用于从记录体字段列表 [kvs] 中提取与字段
    [k] 关联的值 [v]。注意，操作 [hfields_lookup k kvs] 返回 [option val]，因为我们无法
    假定字段 [k] 必定出现在 [kvs] 中。 *)

Fixpoint hfields_lookup (k:field) (kvs:hrecord_fields) : option val :=
  match kvs with
  | nil => None
  | (ki,vi)::kvs' => if Nat.eq_dec k ki
                       then Some vi
                       else hfields_lookup k kvs'
  end.

(** 在假定 [hfields_lookup k kvs] 返回 [Some v] 的前提下，读取操作 [val_get_field k p]
    的规约规定其返回 [v]。 *)

Parameter triple_get_field_hfields : forall kvs p k v,
  hfields_lookup k kvs = Some v ->
  triple (val_get_field k p)
    (hfields kvs p)
    (fun r => \[r = v] \* hfields kvs p).

(** 第三，读取操作 [val_get_field] 可以相对于描述完整记录体（含头部）的谓词
    [hrecord kvs p] 来编写规约。如下所示的相应规约与 [hfield] 的规约遵循相似的模式。 *)

Parameter triple_get_field_hrecord : forall kvs p k v,
  hfields_lookup k kvs = Some v ->
  triple (val_get_field k p)
    (hrecord kvs p)
    (fun r => \[r = v] \* hrecord kvs p).

(* ================================================================= *)
(** ** 关于记录体字段写入的推理 *)

(** 写入操作由形如 [val_set_field k p v] 的表达式描述，其中 [k] 表示字段名，[p] 表示
    记录体的位置，[v] 是该字段的新值。 *)

Parameter val_set_field : field -> val.

(** 操作 [val_set_field k p v] 简写为 [Set p`.k ':= v]。 *)

Notation "t1 '`.' k ':=' t2" :=
  (val_set_field k t1 t2)
  (in custom trm at level 56, k at level 0, format "t1 '`.' k  ':=' t2")
  : trm_scope_ext.

(** 与读取操作一样，写入操作也可以在三个层次上编写规约。首先，它可以在单个字段的层次上
    编写规约。 *)

Parameter triple_set_field : forall v p k v',
  triple (val_set_field k p v)
    (p`.k ~~> v')
    (fun _ => p`.k ~~> v).

(** 此外，还可以借助名为 [hrecord_update] 的辅助函数，用 [hfields] 或 [hrecord] 来编写
    规约。该函数计算更新后的字段列表，以反映写入操作的效果。

    具体而言，[hrecord_update k w kvs] 将名为 [k] 的字段内容替换为值 [w]。只要更新操作
    成功（即待更新的字段 [k] 确实出现在列表 [kvs] 中），它就返回记录体字段的新描述
    [kvs']。 *)

Fixpoint hfields_update (k:field) (v:val) (kvs:hrecord_fields)
                        : option hrecord_fields :=
  match kvs with
  | nil => None
  | (ki,vi)::kvs' => if Nat.eq_dec k ki
                       then Some ((k,v)::kvs')
                       else match hfields_update k v kvs' with
                            | None => None
                            | Some LR => Some ((ki,vi)::LR)
                            end
  end.

(** 用 [hfields] 表述的规约如下。 *)

Parameter triple_set_field_hfields : forall kvs kvs' k p v,
  hfields_update k v kvs = Some kvs' ->
  triple (val_set_field k p v)
    (hfields kvs p)
    (fun _ => hfields kvs' p).

(** 用 [hrecord] 表述的规约遵循相似的模式。 *)

Parameter triple_set_field_hrecord : forall kvs kvs' k p v,
  hfields_update k v kvs = Some kvs' ->
  triple (val_set_field k p v)
    (hrecord kvs p)
    (fun _ => hrecord kvs' p).

(* ================================================================= *)
(** ** 关于带初始化器的记录体分配的推理 *)

(** 在 ML 中，分配记录体时必须为每个字段提供初始值。这种分配操作可以以对【元数|Arity】
    通用的方式定义。不过，为避免技术细节，此处仅展示元数为 2 的特化版本。例如，记法
    [`{ head := x; tail := q }] 代表项 [(val_new_hrecord_2 head tail) x q]。

    这里，[val_new_hrecord_2] 是一个 Rocq 函数，接受两个字段名作为参数并生成一个值。
    例如，表达式 [val_new_hrecord_2 head tail] 就是一个可在程序语法中应用于两个参数的
    值。 *)

Parameter val_new_hrecord_2 : field -> field -> val.

Notation "`{ k1 := v1 ; k2 := v2 }" :=
  (val_new_hrecord_2 k1 k2 v1 v2)
  (in custom trm at level 65,
   k1, k2 at level 0,
   v1, v2 at level 65).

(** 记录体分配操作 [`{ k1 := v1 ; k2 := v2 }] 的规约如下。前提 [k1 = 0] 与 [k2 = 1]
    要求字段名从零开始按递增顺序提供。【后置条件|Postcondition】使用谓词
    [p ~~~> `{ k1 := v1 ; k2 := v2 }]（即 [hrecord ((k1,v1)::(k2,v2)::nil) p]）来
    描述地址 [p] 处的记录体。 *)

Parameter triple_new_hrecord_2 : forall (k1 k2:field) (v1 v2:val),
  k1 = 0%nat ->
  k2 = 1%nat ->
  triple <{ `{ k1 := v1; k2 := v2 } }>
    \[]
    (funloc p => p ~~~> `{ k1 := v1 ; k2 := v2 }).

(** 例如，操作 [mcons x q] 分配一个头值为 [x]、尾指针为 [q] 的列表单元。 *)

Definition mcons : val :=
  val_new_hrecord_2 head tail.

Lemma triple_mcons : forall (x q:val),
  triple (mcons x q)
    \[]
    (funloc p => p ~~~> `{ head := x ; tail := q }).
Proof using. intros. applys* triple_new_hrecord_2. Qed.

(** 至此，关于记录体推理机制的形式化介绍全部完成。这些机制已在 [Repr] 一章中贯穿
    演示。 *)

(* ################################################################# *)
(** * 选修内容 *)

Module Realization.
Import ProgramSyntax.
Open Scope trm_scope_ext.

(** 本节介绍如何沿用上一章处理数组的方法，使用块分配与指针算术来实现 [val_get_field]、
    [val_set_field] 与 [val_new_hrecord_2]。特别是，我们将采用相似的证明配置。 *)

Global Transparent hfield.

#[local] Hint Extern 1 (_ >= _) => math : triple.

Ltac is_additional_arith_type T ::=
  match T with
  | loc => constr:(true)
  | field => constr:(true)
  end.

(* ================================================================= *)
(** ** 使用指针算术实现记录体访问 *)

(** 字段读取操作（记作 [p`.k]）编码为 [val_get (p+1+k)]。在下面的定义中，[nat_to_Z k]
    周围的花括号用于将 Rocq 自然数 [k] 嵌入代码中，借助隐式强制转换 [val_int] 表示为项
    语法中的整数。 *)

Definition val_get_field (k:field) : val :=
  <{ fun 'p =>
       let 'p1 = val_ptr_add 'p 1 in
       let 'q = val_ptr_add 'p1 {nat_to_Z k} in
       val_get 'q }>.

Notation "t1 '`.' f" :=
  (val_get_field f t1)
  (in custom trm at level 56, f at level 0, format "t1 '`.' f" ).

#[export]Hint Resolve triple_ptr_add_nonneg : triple.

Lemma triple_get_field : forall p k v,
  triple ((val_get_field k) p)
    (p`.k ~~> v)
    (fun r => \[r = v] \* (p`.k ~~> v)).
Proof using.
  unfold hfield. xwp. xapp. xapp. unfolds field.
  math_rewrite (p + abs 1 + abs k = p+1+k)%nat. xapp. xsimpl*.
Qed.

(** 字段写入操作（记作 [Set p`.k := v]）编码为 [val_set (p+1+k) v]。 *)

Definition val_set_field (k:field) : val :=
  <{ fun 'p 'v =>
       let 'p1 = val_ptr_add 'p 1 in
       let 'q = val_ptr_add 'p1 {nat_to_Z k} in
       val_set 'q 'v }>.

Lemma triple_set_field : forall v1 p k v2,
  triple ((val_set_field k) p v2)
    (p`.k ~~> v1)
    (fun _ => p`.k ~~> v2).
Proof using.
  unfold hfield. intros. xwp. xapp. xapp.
  math_rewrite (p + abs 1 + abs k = p+1+k)%nat. xapp. xsimpl.
Qed.

Notation "t1 '`.' f ':=' t2" :=
  (val_set_field f t1 t2)
  (in custom trm at level 56, f at level 0, format "t1 '`.' f  ':='  t2").

(* ================================================================= *)
(** ** 基于 [hfields] 的记录体访问规约 *)

(** 上一节证明的规约 [triple_get_field] 与 [triple_set_field] 对应于小足迹规约，其
    【前置条件|Precondition】仅提及单个字段。作为这些规约的推论，我们可以建立前置条件
    提及字段列表（使用 [hfields] 表达）的规约。 *)

Lemma triple_get_field_hfields : forall kvs p k v,
  hfields_lookup k kvs = Some v ->
  triple (val_get_field k p)
    (hfields kvs p)
    (fun r => \[r = v] \* hfields kvs p).
Proof using.
  intros L. induction L as [| [ki vi] L']; simpl; introv E.
  { inverts E. }
  { case_if.
    { inverts E. subst ki. applys triple_conseq_frame.
      { applys triple_get_field. } { xsimpl. } { xsimpl*. } }
    { applys triple_conseq_frame.
      { applys IHL' E. }
      { xsimpl. }
      { xsimpl*. } } }
Qed.

Lemma triple_set_field_hfields : forall kvs kvs' k p v,
  hfields_update k v kvs = Some kvs' ->
  triple (val_set_field k p v)
    (hfields kvs p)
    (fun _ => hfields kvs' p).
Proof using.
  intros kvs. induction kvs as [| [ki vi] kvs']; simpl; introv E.
  { inverts E. }
  { case_if.
    { inverts E. subst ki. applys triple_conseq_frame.
      { applys triple_set_field. } { xsimpl. } { xsimpl*. } }
    { cases (hfields_update k v kvs') as C2; tryfalse. inverts E.
      applys triple_conseq_frame. { applys IHkvs' C2. }
      { xsimpl. } { simpl. xsimpl*. } } }
Qed.

(* ================================================================= *)
(** ** 基于 [hrecord] 的记录体访问规约 *)

(** 本节进一步将 [val_get_field] 与 [val_set_field] 的规约精化为使用 [hrecord] 表达的
    规约。对于 [val_get_field]，证明十分直接。 *)

Lemma triple_get_field_hrecord : forall kvs p k v,
  hfields_lookup k kvs = Some v ->
  triple (val_get_field k p)
    (hrecord kvs p)
    (fun r => \[r = v] \* hrecord kvs p).
Proof using.
  introv M. unfold hrecord. xtriple. xpull. intros z Hz.
  xapp (>> triple_get_field_hfields M). xsimpl*.
Qed.

(** 然而，对于 [val_set_field]，我们需要一个关于 [hfields_update] 的辅助引理，表明
    更新操作保持字段名不变。该引理分两步确立。 *)

Lemma hfields_update_preserves_fields : forall kvs kvs' k v,
  hfields_update k v kvs = Some kvs' ->
  LibList.map fst kvs' = LibList.map fst kvs.
Proof using.
  intros kvs. induction kvs as [|[ki vi] kvs1]; simpl; introv E.
  { introv _ H. inverts H. }
  { case_if.
    { inverts E. rew_listx*. subst. fequals. }
    { cases (hfields_update k v kvs1).
      { inverts E. rew_listx. fequals*. }
      { inverts E. } } }
Qed.

Lemma hfields_update_preserves_maps_all_fields : forall kvs kvs' z k v,
  hfields_update k v kvs = Some kvs' ->
  maps_all_fields z kvs = maps_all_fields z kvs'.
Proof using.
  introv M. unfold maps_all_fields. extens.
  rewrites* (>> hfields_update_preserves_fields M).
Qed.

(** 随后我们便可以推导出 [val_set_field] 的规约。 *)

Lemma triple_set_field_hrecord : forall kvs kvs' k p v,
  hfields_update k v kvs = Some kvs' ->
  triple (val_set_field k p v)
    (hrecord kvs p)
    (fun _ => hrecord kvs' p).
Proof using.
  introv M. unfold hrecord. xtriple. xpull. intros z Hz.
  xapp (>> triple_set_field_hfields M). xsimpl.
  rewrites* <- (>> hfields_update_preserves_maps_all_fields z M).
Qed.

(* ================================================================= *)
(** ** 无初始化记录体分配的实现 *)

(** 回忆一下，包含 [n] 个字段的记录体表示为大小为 [n+1] 的内存块。块中的第一个内存单元
    对应头部，存储字段数量（即值 [n]）；其余 [n] 个单元则分别存储各字段对应的值。

    分配并用指定值初始化一个新记录体的操作可以分两个阶段实现。第一个函数名为
    [val_alloc_hrecord]，它接受包含 [n] 个字段名的列表，分配一个具有 [n] 个字段的
    记录体，其内容规约为「未初始化」。第二个函数名为 [val_new_hrecord]，接受 [n] 个
    字段名与 [n] 个值：它先调用第一个函数分配记录体，然后对每个字段各执行一次写入，将
    所提供的值存入对应的内存单元。

    本节聚焦于第一部分，即不带初始化的分配。Rocq 值 [val_alloc_hrecord ks] 依赖于字段名
    列表 [ks]，它对应一个函数：当应用于单元值参数时，会分配一个具有 [length ks] 个字段
    的记录体。操作 [(val_alloc_hrecord ks) ()] 仅在 [ks] 对应的字段名列表展开后形如
    [0 :: 1 :: 2 :: ... (n-1)] 时才有规约。

    该操作的实现会在新位置 [p] 分配一个大小为 [n+1] 的块，随后将头部单元设为值 [n]，
    最后返回地址 [p]。在下面的定义中，花括号内的表达式 [{LibListExec.length ks}] 会在
    Rocq 中计算 [length ks]，并将结果作为常量整数（即形如
    [val_int (LibListExec.length ks)] 的值）插入代码中。 *)

Definition val_alloc_hrecord (ks:list field) : val :=
  <{ fun 'v =>
       let 'm = {LibListExec.length ks} + 1 in
       let 'p = val_alloc 'm in
       val_set 'p {LibListExec.length ks};
       'p }>.

(** 一个关键的辅助结论断言：若 [kvs] 是一个键值对列表，且其中的键对应连续的字段名，
    则由 [hfields kvs p] 描述的字段列表恰好对应由 [hrange (List.map snd kvs) (p+1)]
    描述的一段连续单元，其中 [hrange] 的定义见 [Arrays]。 *)

Lemma hfields_eq_hrange : forall z L p kvs,
  maps_all_fields z kvs ->
  z = length L ->
  L = LibList.map snd kvs ->
  hfields kvs p = hrange L (p+1)%nat.
Proof using.
  asserts Ind: (forall L p kvs o,
    LibList.map fst kvs = nat_seq o (length L) ->
    L = LibList.map snd kvs ->
    hfields kvs p = hrange L (p+1+o)%nat).
  { intros L. induction L as [|v L']; introv M E; rew_listx in *;
    destruct kvs as [|[k v'] kvs']; tryfalse; rew_listx in *.
    { auto. }
    { simpls. inverts M as M'. inverts E as E'. rew_listx in *.
      unfold hfield. fequals. math_rewrite (p+1+o+1=p+1+(o+1))%nat.
      applys* IHL'. math_rewrite* (o+1=S o)%nat. } }
  introv M HL E. subst z. rewrites (>> Ind M E). fequals. unfold loc. math.
Qed.

(** [val_alloc_hrecord ks] 的规约包含空前置条件与形如 [hrecord kvs p] 的后置条件，
    其中列表 [kvs] 将 [ks] 中的字段名映射为值 [val_uninit]。前提
    [ks = nat_seq 0 (length ks)] 检查列表 [ks] 是否包含从零开始的连续偏移量。

    回忆一下，[LibListExec.length] 是 [LibList.length] 在 Rocq 中可计算（使用
    [simpl] 或 [reflexivity]）的变体。类似地，[LibListExec.map] 是 [LibList.map]
    的可计算版本。 *)

Lemma triple_alloc_hrecord : forall ks,
  ks = nat_seq 0 (LibListExec.length ks) ->
  triple ((val_alloc_hrecord ks) ())
    \[]
    (funloc p => hrecord (LibListExec.map (fun k => (k,val_uninit)) ks) p).
Proof using.
  introv Hks. xwp. xapp. xapp. intros p Hp. unfolds field.
  rewrite LibListExec.length_eq in *. set (n := length ks) in *.
  math_rewrite (abs (n + 1) = S n). rew_listx. simpl.
  xapp. xval. xsimpl*. unfold hrecord. autorewrite with rew_list_exec.
  asserts R: (maps_all_fields n (LibList.map (fun k => (k, val_uninit)) ks)).
  { unfolds. rewrite Hks. clears ks p. generalize 0%nat as o.
    induction n as [|n']; intros; simpl; rew_listx; fequals*. }
  xsimpl* n. xchange* <- (@hfields_eq_hrange n). { rew_listx*. }
  { unfold n. clears n p. induction ks as [|ks']; rew_listx; fequals*. }
Qed.

#[global] Hint Resolve triple_alloc_hrecord : triple.

(** 使用 [length] 与 [map] 的可计算版本的好处在于，调用 [simpl] 即可准确得到预期
    结果，其列表以字段名为索引。例如，列表单元的分配规约如下。 *)

Lemma triple_alloc_mcons :
  triple (val_alloc_hrecord (head::tail::nil) ())
    \[]
    (funloc p => p ~~~> `{ head := val_uninit ; tail := val_uninit }).
Proof using.
  dup.
  { (* 详细证明： *)
    applys triple_alloc_hrecord. simpl. rew_listx. reflexivity. }
  { (* 简短证明： *)
    applys* triple_alloc_hrecord. }
Qed.

(* ================================================================= *)
(** ** 带初始化记录体分配的实现 *)

(** 下面展示恰好包含 2 个字段这一特殊情形下记录体初始化的实现。回忆一下，
    [val_new_hrecord_2 k1 k2] 表示类型为 [val] 的 Rocq 值，可在项语法中应用于两个
    参数 [x1] 与 [x2]。下面的定义给出了 [val_new_hrecord_2] 的一种实现。在该定义中，
    花括号内的表达式 [val_alloc_hrecord (k1::k2::nil)] 指代一个嵌入在程序项语法中的
    Rocq 项。 *)

Definition val_new_hrecord_2 (k1:field) (k2:field) : val :=
  <{ fun 'x1 'x2 =>
       let 'p = {val_alloc_hrecord (k1::k2::nil)} () in
       'p`.k1 := 'x1;
       'p`.k2 := 'x2;
       'p }>.

(** 为提高可读性，我们引入记法，以便书写诸如 [`{ head := x; tail := q }] 来表示
    列表单元的分配与初始化。 *)

Notation "`{ k1 := v1 ; k2 := v2 }" :=
  (val_new_hrecord_2 k1 k2 v1 v2)
  (in custom trm at level 65,
   k1, k2 at level 0,
   v1, v2 at level 65) : trm_scope_ext.

(** 该操作的规约如下。 *)

Lemma triple_new_hrecord_2 : forall k1 k2 v1 v2,
  k1 = 0%nat ->
  k2 = 1%nat ->
  triple <{ `{ k1 := v1; k2 := v2 } }>
    \[]
    (funloc p => p ~~~> `{ k1 := v1 ; k2 := v2 }).
Proof using.
  introv -> ->. xwp. xapp triple_alloc_hrecord. { reflexivity. }
  intros p. simpl.
  xapp triple_set_field_hrecord. { reflexivity. }
  xapp triple_set_field_hrecord. { reflexivity. }
  xval. xsimpl*.
Qed.

End Realization.

(** 至此，使用块分配与指针算术实现记录体操作的验证全部完成。将 [val_new_hrecord_2]
    推广以处理任意元数需要更为复杂的【元编程|Meta-Programming】技术，超出了本课程的
    范围。 *)

(* ================================================================= *)
(** ** 扩展 [xapp] 以支持记录体访问操作 *)

(** 本节泛化【策略|Tactic】[xapp]，使其能够自动对使用 [hrecord] 编写规约的记录体读写
    操作进行推理。引理 [xapp_get_field_lemma] 将规约 [triple_get_field_hrecord]
    重新表述为【最弱前置条件|Weakest Precondition】形式。其陈述形如
    [H ==> \exists kvs, (hrecord kvs p) \* (match ... with Some .. => ..)]，
    其中 [match] 构造反映了前提条件 [hfields_lookup k kvs = Some v]。 *)

Lemma xapp_get_field_lemma : forall H k p Q,
  H ==> \exists kvs, (hrecord kvs p) \*
     match hfields_lookup k kvs with
     | None => \[False]
     | Some v => ((fun r => \[r = v] \* hrecord kvs p) \--* protect Q) end ->
  H ==> wpgen_app (val_get_field k p) Q.
Proof using.
  introv N. xchange N. intros kvs. cases (hfields_lookup k kvs).
  { unfold wpgen_app. xsimpl.
    applys* triple_conseq_frame triple_get_field_hrecord.
    { xsimpl. }
    { xpull. intros r ->. xchange (qwand_specialize v).
      rewrite* hwand_hpure_l. } }
  { xpull. }
Qed.

(** 类似地，引理 [xapp_set_field_lemma] 重新表述了规约 [triple_set_field_hrecord]。
    假设 [hfields_update k v kvs = Some ks'] 同样通过模式匹配来刻画。 *)

Lemma xapp_set_field_lemma : forall H k p v Q,
  H ==> \exists kvs, (hrecord kvs p) \*
     match hfields_update k v kvs with
     | None => \[False]
     | Some kvs' => ((fun _ => hrecord kvs' p) \--* protect Q) end ->
  H ==> wpgen_app (val_set_field k p v) Q.
Proof using.
  introv N. xchange N. intros kvs. cases (hfields_update k v kvs).
  { unfold wpgen_app. xsimpl.
    applys* triple_conseq_frame triple_set_field_hrecord.
    { xsimpl. }
    { xpull. intros r. xchange (qwand_specialize r). } }
  { xpull. }
Qed.

(** 随后，通过结合上述两个引理与 [xsimpl]，即可实现由 [xapp] 调用的【钩子|Hook】
    [xapp_nosubst_for_records]。 *)

Ltac xapp_nosubst_for_records tt ::=
  first [ applys xapp_set_field_lemma; xsimpl; simpl; xapp_simpl
        | applys xapp_get_field_lemma; xsimpl; simpl; xapp_simpl ].

(** 上述定义正是 [LibSepReference] 中所使用的定义，并已在 [Basic] 与 [Repr]
    两章中投入实践。 *)

(* 2026-12-11 18:05 *)
