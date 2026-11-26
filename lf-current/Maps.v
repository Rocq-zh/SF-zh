(** * Maps: 映射：全映射与偏映射 *)

(** 【映射|Map】（或【字典|Dictionary】）是无处不在的数据结构，
    普通编程和编程语言理论中都离不开它；接下来许多章节都要用到。

    它们也是运用前面各章概念的好例子：用高阶函数构造数据结构
    （来自 [Basics] 和 [Poly]），用反射简化证明（来自 [IndProp]）。

    我们将定义两种映射：【全映射|Total Map】带有一个「默认」
    元素，查找不存在的键时返回该元素；【偏映射|Partial Map】
    则返回一个 [option]，以指示成功或失败。偏映射建立在
    全映射之上，用 [None] 作为默认元素。 *)

(* ################################################################# *)
(** * 标准库 *)

(** 开始前的一个小插曲……

    与前面各章不同，本章并不 [Require Import] 前一章
    （也就不会传递导入更早的各章）。从本章起，我们直接从
    Rocq 的标准库导入所需的定义和定理。不过你不会察觉到太大
    差别：有重叠的地方，我们一直小心地让自己定义和定理的命名
    与标准库中的对应物保持一致。 *)

From Stdlib Require Import Arith.
From Stdlib Require Import Bool.
From Stdlib Require Export Strings.String.
From Stdlib Require Import FunctionalExtensionality.
From Stdlib Require Import List.
Import ListNotations.

(** 标准库的文档见
    https://rocq-prover.org/doc/V9.0.0/stdlib/index.html。

    [Search] 命令适合查找与特定类型对象有关的定理。它的用法
    在 [Lists] 中回顾过。 *)

(** 若你想弄清某个记号是如何或在何处定义的，[Locate] 命令很有用。
    例如，标准库中自然数加法运算定义在何处？ *)

Locate "+".

(** （[+] 记号有若干用法，但只有一个针对自然数。） *)

Print Init.Nat.add.

(** 我们将在 [Imp] 章中看到 [Locate] 的更多用法。 *)

(* ################################################################# *)
(** * 标识符 *)

(** 要定义映射，首先需要一个类型来充当键，用它索引映射。
    在 [Lists.v] 中我们为类似目的引入了新类型 [id]；这里以及
    《软件基础》其余部分，我们改用 Rocq 标准库中的 [string]
    类型。 *)

(** 为比较字符串，我们使用标准库 [String] 模块中的函数
    [eqb_refl]。 *)

Check String.eqb_refl :
  forall x : string, (x =? x)%string = true.

(** 我们将经常使用字符串相等性的若干基本性质…… *)
Check String.eqb_eq :
  forall n m : string, (n =? m)%string = true <-> n = m.
Check String.eqb_neq :
  forall n m : string, (n =? m)%string = false <-> n <> m.
Check String.eqb_spec :
  forall x y : string, reflect (x = y) (String.eqb x y).

(* ################################################################# *)
(** * 全映射 *)

(** 本章的主要任务，是构造一个偏映射的定义。它在行为上类似于
    [Lists] 章中见过的那个，还要配上关于其行为的引理。

    不过这一次，我们用【函数】而非键值对列表来构造映射。这种
    表示法提供了更具【外延】的视角。对查询响应方式相同的两个
    映射，会表示为完全相同的函数，而非「等价的」列表结构。
    这简化了使用映射的证明。 *)

(** 我们分两步构造出偏映射。首先，我们定义一个【全映射】类型：
    查找其中不存在的键时，返回默认值。 *)

Definition total_map (A : Type) := string -> A.

(** 直观地说，元素类型 [A] 上的全映射就是一个函数：输入
    [string]，产出 [A]。 *)

(** 给定一个默认元素，[t_empty] 产生一个空的全映射：应用于
    任何字符串时，它都返回默认元素。 *)

Definition t_empty {A : Type} (v : A) : total_map A :=
  (fun _ => v).

(** 更有意思的是映射更新函数。它（一如既往）接受映射 [m]、
    键 [x] 和值 [v]，返回一个新映射：把 [x] 映到 [v]，
    其他每个键映到 [m] 原来映到的内容。这里的新办法是，
    我们在旧函数外面包一个新函数，就达到了这一效果。 *)

Definition t_update {A : Type} (m : total_map A)
                    (x : string) (v : A) :=
  fun x' => if String.eqb x x' then v else m x'.

(** 这个定义是高阶编程的好例子：[t_update] 接受一个【函数】
    [m]，产生一个新函数 [fun x' => ...]，其行为就是所需的映射。 *)

(** 例如，我们可以构造一个把 [string] 映到 [bool] 的映射，其中
    ["foo"] 和 ["bar"] 映到 [true]，其他每个键映到 [false]，
    像这样： *)

Definition examplemap :=
  t_update (t_update (t_empty false) "foo" true)
           "bar" true.

(** 接下来，我们引入一些记法来方便映射的使用。 *)

(** 首先，我们用如下记法表示带默认值的空全映射。 *)
Notation "'__' '!->' v" := (t_empty v)
  (at level 100, right associativity).

Example example_empty := ( false).

(** 接着，我们引入用新绑定扩展现有映射的符号记法。 *)
Notation "x '!->' v ';' m" := (t_update m x v)
                                (at level 100, v constr at level 100, right associativity).

(** 上面的 [examplemap] 现在可以定义如下： *)

Definition examplemap' :=
  ( "bar" !-> true;
    "foo" !-> true;
    __    !-> false
  ).

(** 至此完成了全映射的定义。注意我们无需在此映射表示上
    定义 [find] 操作，因为它就是函数应用！ *)

Example update_example1 : examplemap' "baz" = false.
Proof. reflexivity. Qed.

Example update_example2 : examplemap' "foo" = true.
Proof. reflexivity. Qed.

Example update_example3 : examplemap' "quux" = false.
Proof. reflexivity. Qed.

Example update_example4 : examplemap' "bar" = true.
Proof. reflexivity. Qed.

(** 当我们在后续章节中使用映射时，需要若干关于其行为的基本事实。 *)

(** 即使你不做下面的练习，也要确保透彻理解这些引理的陈述！ *)

(** （其中一些证明需要函数外延性公理，我们在 [Logic]
    章讨论过它。） *)

(** **** Exercise: 1 star, standard, optional (t_apply_empty)

    首先，空映射对所有键都返回其默认元素： *)

Lemma t_apply_empty : forall (A : Type) (x : string) (v : A),
  (__ !-> v) x = v.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (t_update_eq)

    接着，若我们在键 [x] 处用新值 [v] 更新映射 [m]，再在所得
    映射中查找 [x]，就会得到 [v]： *)

Lemma t_update_eq : forall (A : Type) (m : total_map A) x v,
  (x !-> v ; m) x = v.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (t_update_neq)

    另一方面，若我们在键 [x1] 处更新映射 [m]，再查找【另一个】
    键 [x2]，结果与直接在 [m] 中查找 [x2] 相同： *)

Theorem t_update_neq : forall (A : Type) (m : total_map A) x1 x2 v,
  x1 <> x2 ->
  (x1 !-> v ; m) x2 = m x2.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (t_update_shadow)

    若我们在键 [x] 处用 [v1] 更新映射 [m]，接着又用同一键和另一
    个值 [v2] 再更新一次。所得映射与只做第二次 [update] 的映射
    行为相同，应用于任何键都给出相同结果： *)

Lemma t_update_shadow : forall (A : Type) (m : total_map A) x v1 v2,
  (x !-> v2 ; x !-> v1 ; m) = (x !-> v2 ; m).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (t_update_same)

    给定 [string] 类型的 [x1] 和 [x2]，我们可以用策略
    [destruct (eqb_spec x1 x2)]，同时对 [String.eqb x1 x2] 的
    结果分类讨论，得到 [x1] 与 [x2]（按 [=] 意义）相等的假设。
    以 [IndProp] 章中的示例为模板，用 [String.eqb_spec]
    证明如下定理：若把键 [x] 更新为它在 [m] 中已有的值，
    结果与 [m] 相同： *)

Theorem t_update_same : forall (A : Type) (m : total_map A) x,
  (x !-> m x ; m) = m.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard, especially useful (t_update_permute)

    类似地，用 [String.eqb_spec] 证明 [update] 函数的最后一条性质：
    若我们在两个不同的键处更新映射，更新的顺序无关紧要。 *)

Theorem t_update_permute : forall (A : Type) (m : total_map A)
                                  v1 v2 x1 x2,
  x2 <> x1 ->
  (x1 !-> v1 ; x2 !-> v2 ; m)
  =
  (x2 !-> v2 ; x1 !-> v1 ; m).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 偏映射 *)

(** 最后，我们在全映射之上定义【偏映射】。元素类型为 [A] 的偏映射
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

(** 当最后一种情况为空时，我们也可以隐藏它。 *)
Notation "x '|->' v" := (update empty x v)
  (at level 0, x constr, v at level 200).

Definition examplepmap :=
  ("Church" |-> true ; "Turing" |-> false).

(** 现在我们把关于全映射的所有基本引理直接提升到偏映射。 *)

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

(** [update_eq] 引理在证明中用得非常多。把它加入 Rocq 的全局
    「提示数据库」，能让 [auto] 等证明自动化策略找到它。 *)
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

(** 最后一件事：偏映射还有一个方便的「包含」概念。它说的是：
    一个映射中的所有条目，也出现在另一个映射中： *)

Definition includedin {A : Type} (m m' : partial_map A) :=
  forall x v, m x = Some v -> m' x = Some v.

(** 然后可以说明：映射更新保持这种包含关系。即： *)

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

(** 这一性质对论证带变量绑定的语言很有用。例如《程序语言基础》
    中的简单类型 lambda 演算：那里用映射跟踪给定作用域中
    定义了哪些程序变量。 *)

(* 2026-11-26 15:06 *)
