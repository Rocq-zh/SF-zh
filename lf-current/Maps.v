(** * Maps: 全映射与偏映射 *)

(** 【映射|Map】（或【字典|Dictionary】）在普通编程与编程语言理论中
    都是无处不在的数据结构；后续许多章节都会用到它们。

    它们也是一个很好的案例，正好用上前面各章见过的思想：
    用【高阶函数|Higher-Order Function】构造数据结构（见 [Basics]
    与 [Poly]），以及用【反射|Reflection】精简证明（见 [IndProp]）。

    我们将定义两种映射：【全映射|Total Map】带有一个「默认」元素，
    当查找的键不存在时返回该元素；【偏映射|Partial Map】则返回
    [option]，用以指示查找成功或失败。偏映射定义在全映射之上，
    以 [None] 作为默认元素。 *)

(* ################################################################# *)
(** * 标准库 *)

(** 开始之前，先说几句题外话……

    与目前见过的各章不同，本章不再 [Require Import] 前一章
    （因而也不会传递导入更早的各章）。从本章起，我们直接从
    Rocq 标准库导入所需的定义和定理。不过你不会察觉到多大差别：
    凡有重叠之处，我们都刻意让自己的定义和定理与标准库中的
    对应项同名。 *)

From Stdlib Require Import Arith.
From Stdlib Require Import Bool.
From Stdlib Require Export Strings.String.
From Stdlib Require Import FunctionalExtensionality.
From Stdlib Require Import List.
Import ListNotations.

(** 标准库的文档见
    https://rocq-prover.org/doc/V9.0.0/stdlib/index.html。

    用 [Search] 命令可以方便地查找涉及特定类型对象的定理。
    如需回顾其用法，请参阅 [Lists]。 *)

(** 若想弄清某个记法是如何定义的、定义在何处，[Locate] 命令很有用。
    例如，标准库中的自然数加法运算定义在哪里？ *)

Locate "+".

(** （[+] 记法有若干种用法，但用于自然数的只有一种。） *)

Print Init.Nat.add.

(** 我们会在 [Imp] 章中看到 [Locate] 的更多用法。 *)

(* ################################################################# *)
(** * 标识符 *)

(** 要定义映射，首先需要一个用作键的类型，以便用来索引映射。
    在 [Lists.v] 中，我们曾为类似目的引入一个新类型 [id]；从这里起，
    在《软件基础》余下的所有章节中，我们都将使用 Rocq 标准库中的
    [string] 类型。 *)

(** 为了比较字符串，我们使用标准库 [String] 模块中的函数
    [eqb_refl]。 *)

Check String.eqb_refl :
  forall x : string, (x =? x)%string = true.

(** 我们将经常用到字符串相等性的几条基本性质…… *)
Check String.eqb_eq :
  forall n m : string, (n =? m)%string = true <-> n = m.
Check String.eqb_neq :
  forall n m : string, (n =? m)%string = false <-> n <> m.
Check String.eqb_spec :
  forall x y : string, reflect (x = y) (String.eqb x y).

(* ################################################################# *)
(** * 全映射 *)

(** 本章的主要任务，是为偏映射构造一个定义，使其行为与
    [Lists] 章中所见的类似，并附上刻画其行为的引理。

    不过这一次，我们用【函数|Function】而非键值对列表来构造映射。
    这种表示法的优势在于提供了更具【外延|Extensional】性的映射视角：
    对查询响应相同的两个映射，将表示为完全相同的函数，
    而非仅仅「等价」的列表结构。这简化了用到映射的证明。 *)

(** 我们分两步得到偏映射。首先定义全映射类型：当查找的键不在
    映射中时，它返回一个默认值。 *)

Definition total_map (A : Type) := string -> A.

(** 直观地说，元素类型为 [A] 的全映射就是一个函数：可以用它查找
    [string]，得到 [A]。 *)

(** 给定默认元素后，[t_empty] 产生一个空的全映射：无论应用于
    哪个字符串，它都返回该默认元素。 *)

Definition t_empty {A : Type} (v : A) : total_map A :=
  (fun _ => v).

(** 更有意思的是映射更新函数：它（一如既往）接受映射 [m]、键 [x]
    和值 [v]，返回一个新映射，把 [x] 映到 [v]，而其他键的取值
    与 [m] 相同。这里的新意在于通过在旧函数外再包裹一层新函数
    来实现这一效果。 *)

Definition t_update {A : Type} (m : total_map A)
                    (x : string) (v : A) :=
  fun x' => if String.eqb x x' then v else m x'.

(** 这个定义是高阶编程的好例子：[t_update] 接受一个函数 [m]，
    产生一个新函数 [fun x' => ...]，其行为正是所需的映射。 *)

(** 例如，我们可以构造一个把 [string] 映到 [bool] 的映射，其中
    ["foo"] 和 ["bar"] 映到 [true]，其余所有键都映到 [false]，
    如下所示： *)

Definition examplemap :=
  t_update (t_update (t_empty false) "foo" true)
           "bar" true.

(** 接下来，我们引入一些记法，以便操作映射。 *)

(** 首先，我们用如下记法来表示带默认值的空全映射。 *)
Notation "'__' '!->' v" := (t_empty v)
  (at level 100, right associativity).

Example example_empty := ( false).

(** 接着，我们引入一种符号式记法，用于给现有映射添加新绑定。 *)
Notation "x '!->' v ';' m" := (t_update m x v)
                                (at level 100, v constr at level 100, right associativity).

(** 上面的 [examplemap] 现在可以这样定义： *)

Definition examplemap' :=
  ( "bar" !-> true;
    "foo" !-> true;
    __    !-> false
  ).

(** 至此，全映射的定义就完成了。注意，我们不必在这种映射
    表示上定义 [find] 操作，因为它不过就是函数应用！ *)

Example update_example1 : examplemap' "baz" = false.
Proof. reflexivity. Qed.

Example update_example2 : examplemap' "foo" = true.
Proof. reflexivity. Qed.

Example update_example3 : examplemap' "quux" = false.
Proof. reflexivity. Qed.

Example update_example4 : examplemap' "bar" = true.
Proof. reflexivity. Qed.

(** 在后续章节中使用映射时，我们将需要若干关于其行为的基本事实。 *)

(** 即使你不做下面的练习，也务必透彻理解这些引理的陈述！ *)

(** （其中一些证明要用到 [Logic] 章讨论过的
    【函数外延性|Functional Extensionality】公理。） *)

(** **** 练习： 1 star，标准，可选 (t_apply_empty)

    首先，空映射对所有键都返回其默认元素： *)

Lemma t_apply_empty : forall (A : Type) (x : string) (v : A),
  (__ !-> v) x = v.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (t_update_eq)

    接着，若在键 [x] 处用新值 [v] 更新映射 [m]，再在所得映射
    中查找 [x]，则会得到 [v]： *)

Lemma t_update_eq : forall (A : Type) (m : total_map A) x v,
  (x !-> v ; m) x = v.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (t_update_neq)

    另一方面，若在键 [x1] 处更新映射 [m]，再在所得映射中查找
    另一个不同的键 [x2]，则所得结果与 [m] 原先给出的相同： *)

Theorem t_update_neq : forall (A : Type) (m : total_map A) x1 x2 v,
  x1 <> x2 ->
  (x1 !-> v ; m) x2 = m x2.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (t_update_shadow)

    若在键 [x] 处先用值 [v1] 更新映射 [m]，再用同一个键 [x] 和
    另一个值 [v2] 再次更新，则所得映射的行为与直接对 [m] 执行
    第二次 [update] 得到的更简单映射完全相同（应用于任意键均返回
    相同结果）： *)

Lemma t_update_shadow : forall (A : Type) (m : total_map A) x v1 v2,
  (x !-> v2 ; x !-> v1 ; m) = (x !-> v2 ; m).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (t_update_same)

    给定 [string] 类型的 [x1] 和 [x2]，我们可以用策略
    [destruct (eqb_spec x1 x2)]，同时对 [String.eqb x1 x2] 的结果
    分类讨论，并生成关于 [x1] 与 [x2] 相等性（就 [=] 而言）的假设。
    以 [IndProp] 章中的例子为模板，用 [String.eqb_spec] 证明
    下面的定理：若将键 [x] 更新为它在 [m] 中原有的值，
    则所得映射等于 [m]： *)

Theorem t_update_same : forall (A : Type) (m : total_map A) x,
  (x !-> m x ; m) = m.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，特别有用 (t_update_permute)

    类似地，用 [String.eqb_spec] 证明 [update] 函数的最后一条性质：
    若在两个不同的键处更新映射 [m]，则更新的先后顺序无关紧要。 *)

Theorem t_update_permute : forall (A : Type) (m : total_map A)
                                  v1 v2 x1 x2,
  x2 <> x1 ->
  (x1 !-> v1 ; x2 !-> v2 ; m)
  =
  (x2 !-> v2 ; x1 !-> v1 ; m).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 偏映射 *)

(** 最后，我们在全映射之上定义偏映射。元素类型为 [A] 的偏映射，
    就是元素类型为 [option A]、默认元素为 [None] 的全映射。 *)

Definition partial_map (A : Type) := total_map (option A).

Definition empty {A : Type} : partial_map A :=
  t_empty None.

Definition update {A : Type} (m : partial_map A)
           (x : string) (v : A) :=
  (x !-> Some v ; m).
(** 我们为偏映射引入类似的记法： *)
Notation "x '|->' v ';' m" := (update m x v)
  (at level 0, x constr, v at level 200, right associativity).

(** 当最后一种情况为空时，也可以将其隐藏。 *)
Notation "x '|->' v" := (update empty x v)
  (at level 0, x constr, v at level 200).

Definition examplepmap :=
  ("Church" |-> true ; "Turing" |-> false).

(** 现在，我们把关于全映射的所有基本引理直接提升到偏映射上。 *)

Lemma apply_empty : forall (A : Type) (x : string),
  @empty A x = None.
Proof.
  intros. unfold empty. rewrite t_apply_empty.
  reflexivity.
Qed.

Lemma update_eq : forall (A : Type) (m : partial_map A) x v,
  (x |-> v ; m) x = Some v.
Proof.
  intros. unfold update. rewrite t_update_eq.
  reflexivity.
Qed.

(** [update_eq] 引理在证明中非常常用。将其加入 Rocq 的全局
    【提示数据库|Hint Database】后，[auto] 等证明自动化策略就能找到它。 *)
#[global] Hint Resolve update_eq : core.

Theorem update_neq : forall (A : Type) (m : partial_map A) x1 x2 v,
  x2 <> x1 ->
  (x2 |-> v ; m) x1 = m x1.
Proof.
  intros A m x1 x2 v H.
  unfold update. rewrite t_update_neq.
  - reflexivity.
  - apply H.
Qed.

Lemma update_shadow : forall (A : Type) (m : partial_map A) x v1 v2,
  (x |-> v2 ; x |-> v1 ; m) = (x |-> v2 ; m).
Proof.
  intros A m x v1 v2. unfold update. rewrite t_update_shadow.
  reflexivity.
Qed.

Theorem update_same : forall (A : Type) (m : partial_map A) x v,
  m x = Some v ->
  (x |-> v ; m) = m.
Proof.
  intros A m x v H. unfold update. rewrite <- H.
  apply t_update_same.
Qed.

Theorem update_permute : forall (A : Type) (m : partial_map A)
                                x1 x2 v1 v2,
  x2 <> x1 ->
  (x1 |-> v1 ; x2 |-> v2 ; m) = (x2 |-> v2 ; x1 |-> v1 ; m).
Proof.
  intros A m x1 x2 v1 v2. unfold update.
  apply t_update_permute.
Qed.

(** 最后，为偏映射引入【映射包含|Map Inclusion】的概念会很方便，
    其含义是一个映射中的所有条目也都出现在另一个映射中： *)

Definition includedin {A : Type} (m m' : partial_map A) :=
  forall x v, m x = Some v -> m' x = Some v.

(** 于是可以证明，映射更新保持映射包含关系，即： *)

Lemma includedin_update : forall (A : Type) (m m' : partial_map A)
                                 (x : string) (vx : A),
  includedin m m' ->
  includedin (x |-> vx ; m) (x |-> vx ; m').
Proof.
  unfold includedin.
  intros A m m' x vx H.
  intros y vy.
  destruct (eqb_spec x y) as [Hxy | Hxy].
  - rewrite Hxy.
    rewrite update_eq. rewrite update_eq. intro H1. apply H1.
  - rewrite update_neq.
    + rewrite update_neq.
      * apply H.
      * apply Hxy.
    + apply Hxy.
Qed.

(** 这一性质非常有助于论证带有【变量绑定|Variable Binding】的语言，
    例如我们将在《程序语言基础》中见到的
    【简单类型 Lambda-演算|Simply Typed Lambda-Calculus】，
    其中便用映射来记录给定作用域内有哪些程序变量已有定义。 *)

(* 2026-12-06 05:43 *)
