(** * StaticIFC: 信息流控制类型系统 *)

Set Warnings "-notation-overridden,-parsing".
Set Warnings "-deprecated-hint-without-locality".
From Stdlib Require Import Strings.String.
From SECF Require Import Maps.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Arith.EqNat.
From Stdlib Require Import Arith.PeanoNat. Import Nat.
From Stdlib Require Import Lia.
From SECF Require Import Imp.
From SECF Require Import Noninterference.
From Stdlib Require Import List. Import ListNotations.
Set Default Goal Selector "!".
Open Scope label_scope.

(* ################################################################# *)
(** * 非干扰性回顾与进阶 *)

(** 如 [Noninterference] 一章所述，数据【机密性|Confidentiality】
    在形式化层面通常表达为一种称为【非干扰性|Noninterference】的性质。 *)

(** 为了在 Imp 程序上形式化非干扰性，我们使用一个全映射 [L : label_map]
    为每个变量分配一个标签，从而将变量划分为 [public]（公开）或
    [secret]（机密）： *)

Print label. (* = Inductive label := public | secret *)
Print label_map. (* = total_map label = string -> label *)

(** 为简单起见，我们假定每个变量的标签一经分配便固定不变，在执行过程中无法更改。 *)

(** 我们假定非干扰性攻击者能够观察公开变量的最终值，但无法观察机密变量的最终值。
    这听起来或许不够贴近现实，但是：
    - 目前的 Imp 语言尚未引入其他输出概念，因此在引入更贴近现实的输出（例如输出命令
      或侧信道）之前，我们先采用这一模型，以在起步阶段保持简洁；
    - 在 Imp 这样的指令式语言中，即使后续加入了更现实的输出形式，能够推理机密信息
      如何影响程序状态在技术上依然必不可少。 *)

(** 我们将其形式化为【公开等价状态|Publicly Equivalent States】的概念，
    即在所有公开变量上取值一致的两个状态： *)

Print pub_equiv.
(* fun L s1 s2 => forall x : string, L x = public -> s1 x = s2 x *)

(** 对任意标签映射 [L]，[pub_equiv L] 都是状态上的等价关系，因此满足自反性、
    对称性和传递性。 *)

(** 这三条引理（[pub_equiv_refl]、[pub_equiv_sym] 和
    [pub_equiv_trans]）已在 [Noninterference] 一章中证明。 *)

(** 若程序 [c] 从任意两个公开等价的初始状态 [s1] 和 [s2] 出发，
    在两次均终止的执行后所得到的最终状态 [s1'] 和 [s2'] 依然公开等价，
    则称程序 [c] 满足（终止不敏感的）【非干扰性|Noninterference】。 *)

Print noninterferent_com. (* [[
fun L c => forall s1 s2 s1' s2',
  pub_equiv L s1 s2 ->
  s1 =[ c ]=> s1' ->
  s2 =[ c ]=> s2' ->
  pub_equiv L s1' s2'. ]]
*)

(** 直观上，改变初始状态中机密变量的值（如 [pub_equiv L s1 s2] 所允许的那样），
    不应引起最终状态中公开变量值的任何变化（如 [pub_equiv L s1' s2'] 所要求的那样）。 *)

(** 例如，考虑以下命令（取自 [Noninterference]）： *)

Print secure_com. (* = <{ X := X+1; Y := (X-1)+Y*2 }> *)

(** 假定变量 [X] 是公开的而变量 [Y] 是机密的，我们将 [secure_com]
    的非干扰性陈述如下： *)

Print LXP. (* = (X !-> public; __ !-> secret) *)

Check noninterferent_secure_com_a_bit_harder :
  noninterferent_com LXP secure_com.

(** 我们已经在 [Noninterference] 中直接借助语义证明了 [secure_com]
    确实满足非干扰性。然而该证明是手动完成的；在本章中，我们将展示如何借助若干
    【信息流控制|Information Flow Control】（IFC）类型系统，以语法方式自动完成
    此类证明，从而为所有良型程序强制保证非干扰性 [Sabelfeld and Myers 2003] (in Bib.v)。 *)

(** 为了理解 IFC 类型系统必须防范哪些类型的信息泄漏，我们先来看【不】满足非干扰性
    的程序。例如，一个读取机密变量内容并据此修改公开变量值的程序，通常无法满足
    非干扰性。我们称这种泄漏为【显式流|Explicit Flow】，本章所有的类型系统都会
    阻止【所有】显式流。

    下面这个程序包含一条显式流，并且在本例中破坏了非干扰性（正如我们在
    [Noninterference] 中已经证明的那样）： *)

Print insecure_com1.
(* = <{ X := Y+1; (* <- 有害的显式流！ *)
        Y := (X-1)+Y*2 }> *)

Lemma interferent_com_insecure_com1 :
  ~noninterferent_com LXP insecure_com1.
Proof.
  unfold noninterferent_com, insecure_com1. intros Hni.
  assert (H1 : (Y !-> 0) =[ X := Y+1; Y := (X-1)+Y*2 ]=>
               (Y !-> 0; X !-> 1; Y !-> 0)).
  { eapply E_Seq; apply E_Asgn; reflexivity. }
  assert (H2 : (Y !-> 1) =[ X := Y+1; Y := (X-1)+Y*2 ]=>
               (Y !-> 3; X !-> 2; Y !-> 1)).
  { eapply E_Seq; apply E_Asgn; reflexivity. }
  assert (Heq : pub_equiv LXP (Y !-> 0) (Y !-> 1)).
  { intros x Hx. apply LXP_public in Hx. subst. reflexivity. }
  specialize (Hni _ _ _ _ Heq H1 H2 X LXPX).
  (* 计算 [X] 的最终值导出矛盾 [1 = 2] *)
  unfold t_update in Hni. simpl in Hni. discriminate Hni.
Qed.

(** 不过，显式流并非泄漏机密信息的唯一途径：程序还可能通过控制流泄漏机密，
    即先根据机密信息进行分支，再对公开变量赋值。我们称这类泄漏为
    【隐式流|Implicit Flow】。 *)

Print insecure_com2.
(* = <{ if Y = 0
        then Y := 42
        else X := X+1 (* <- 有害的隐式流！ *)
        end }> *)

(** 此处赋给 [X] 的表达式 [X+1] 本身是公开信息，但这次赋值发生在根据机密条件
    [Y = 0] 进行分支之后，因此间接泄漏了关于 [Y] 取值的信息。在本例中，若观察到
    [X] 的值增加了，便能推断出 [Y] 的值不是 [0]。该程序不安全，因此会被我们的
    类型系统拒绝；这些类型系统同时阻止【所有】隐式流，以强制保证非干扰性。 *)

Lemma interferent_insecure_com2_a_bit_harder :
  ~noninterferent_com LXP insecure_com2.
Proof.
  unfold noninterferent_com, insecure_com2. intros Hni.
  assert (H1 : (Y !-> 0) =[ if Y = 0 then Y := 42 else X := X+1 end ]=>
               (Y !-> 42; Y !-> 0)).
  { apply E_IfTrue; [reflexivity | apply E_Asgn; reflexivity]. }
  assert (H2 : (Y !-> 1) =[ if Y = 0 then Y := 42 else X := X+1 end ]=>
               (X !-> 1; Y !-> 1)).
  { apply E_IfFalse; [reflexivity | apply E_Asgn; reflexivity]. }
  assert (Heq : pub_equiv LXP (Y !-> 0) (Y !-> 1)).
  { intros x Hx. apply LXP_public in Hx. subst. reflexivity. }
  specialize (Hni _ _ _ _ Heq H1 H2 X LXPX).
  (* 计算 [X] 的最终值导出矛盾 [0 = 1] *)
  unfold t_update in Hni. simpl in Hni. discriminate Hni.
Qed.

(** 我们的非干扰性定理将表明，阻止所有显式流和隐式流对于强制保证非干扰性是
    【充分】的。 *)

(** 不过，并非所有显式流和隐式流都会破坏非干扰性。下面这个程序同时包含一条显式流
    和一条隐式流，但依然满足非干扰性： *)

Definition secure_com2 :=
  <{ if Y = 0
     then X := Y (* <- 无害的显式流 *)
     else X := 0 (* <- 无害的隐式流 *)
     end }>.

(** 尽管存在显式流和隐式流，该程序始终将 [0] 赋给 [X]，因此不会泄漏任何机密。
    我们先在语义上证明该程序最终总是令 [X] 等于 [0]： *)

Lemma secure_com2_leaves_X_eq_0 : forall s s',
  s =[ secure_com2 ]=> s' -> s' X = 0.
Proof.
  unfold secure_com2. intros s s' H.
  invert H.
  - (* then 分支：[X := Y]，但守卫条件表明 [Y = 0] *)
    invert H6. simpl. rewrite t_update_eq.
    simpl in H5. rewrite Nat.eqb_eq in H5. apply H5.
  - (* else 分支：[X := 0] *)
    invert H6. simpl. rewrite t_update_eq. reflexivity.
Qed.

(** 由此即可推出 [secure_com2] 满足非干扰性： *)

Lemma noninterference_secure_com2 :
  noninterferent_com LXP secure_com2.
Proof.
  unfold noninterferent_com, pub_equiv.
  intros s1 s2 s1' s2' H H1 H2 x Hx.
  (* [LXP_public] 已在 [Noninterference] 一章中证明 *)
  apply LXP_public in Hx. subst.
  apply secure_com2_leaves_X_eq_0 in H1. rewrite H1.
  apply secure_com2_leaves_X_eq_0 in H2. rewrite H2.
  reflexivity.
Qed.

(** 尽管如此，我们的类型系统仍会拒绝任何包含显式流或隐式流的程序，这个程序也不例外。
    这实属无奈！静态地确保程序的任意非平凡语义性质都是不可判定的（莱斯定理），
    而非干扰性显然非平凡，因此我们必须进行静态过近似。 *)

(** **** 练习： 2 stars，标准 (noninterferent_secure_com1') *)

(** 如上所示，并非所有显式流都会破坏非干扰性。再举一例：下面这个 [insecure_com1]
    的变体虽然包含一条显式流，却仍然满足非干扰性。原因在于变量 [X] 在随后的赋值中
    被公开信息覆写了，而我们的非干扰性攻击者只能观察公开变量的【最终】值。 *)

Definition secure_com1' : com :=
  <{ X := Y+1; (* <- 无害的显式流 *)
     Y := X+Y*2;
     X := 42 (* <- X 随后被覆写 *) }>.

(** 证明在任意执行中 [X] 的最终值都是常量 [42]： *)

Lemma secure_com1'_leaves_X_eq_42 : forall s s',
  s =[ secure_com1' ]=> s' -> s' X = 42.
Proof.
  (* 在这里填写 *) Admitted.

(** 利用该引理证明 [secure_com1'] 满足非干扰性： *)

Lemma noninterferent_secure_com1' :
  noninterferent_com LXP secure_com1'.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 为表达式标记标签的类型系统 *)

(** 为了静态地强制保证非干扰性，我们将构造能够阻止所有显式流与隐式流的 IFC 类型系统。

    先从此类类型系统的一个简单组件入手，即针对算术表达式的 IFC 类型系统：
    定型判断 [L |-a- a \in l] 根据算术表达式 [a] 所读取变量的标签，
    刻画 [a] 的标签 [l]。

    具体而言，[L |-a- a \in public] 表示表达式 [a] 仅读取公开变量，因而计算得到
    公开值；[L |-a- a \in secret] 表示表达式 [a] 读取了某些机密变量，因而计算结果
    可能依赖于机密信息。 *)

(** 下面是一些例子：
    - 常量 [n] 的标签是 [public]，因此 [L |-a- n \in public]。
    - 变量 [X] 的标签只需在 L 中查找即可，因此 [L |-a- X \in (L X)]。
    - 给定标签为 [l1] 的变量 [X1] 与标签为 [l2] 的变量 [X2]，那么 [X1 + X2]
      的标签应当是什么呢？ *)

(* ================================================================= *)
(** ** 组合标签 *)

(** 我们需要一种方式来组合两个子表达式的标签，称之为这两个标签的【并|Join】
    （或最小上界）： *)

Definition join (l1 l2 : label) : label :=
  match l1 with
  | public => l2
  | secret => secret
  end.

(** 若将标签为 [l1] 的表达式 [e1] 与标签为 [l2] 的表达式 [e2] 相加，
    加法结果的标签为 [join l1 l2]；当且仅当 [l1] 为公开【且】 [l2]
    也为公开时，该结果为公开： *)

Lemma join_public_iff : forall {l1 l2},
  join l1 l2 = public <-> l1 = public /\ l2 = public.
Proof.
  intros [|] [|]; split; intros H; try discriminate H;
    try destruct H; auto.
Qed.

(** [join] 运算满足交换律、结合律和幂等律，因此标签集合与 [join]
    共同构成一个【并半格|Join-Semilattice】。 *)

Lemma join_commutative : forall {l1 l2},
  join l1 l2 = join l2 l1.
Proof. intros l1 l2. destruct l1; destruct l2; reflexivity. Qed.

Lemma join_assoc : forall {l1 l2 l3},
  join l1 (join l2 l3) = join (join l1 l2) l3.
Proof. intros l1 l2 l3. destruct l1; reflexivity. Qed.

Lemma join_idem : forall {l},
  join l l = l.
Proof. intros [|]; reflexivity. Qed.

Lemma join_public : forall {l1 l2},
  join l1 l2 = public -> l1 = public /\ l2 = public.
Proof. intros l1 l2 H. apply join_public_iff. apply H. Qed.

Lemma join_public_l : forall {l},
  join public l = l.
Proof. reflexivity. Qed.

Lemma join_public_r : forall {l},
  join l public = l.
Proof. intros l. rewrite join_commutative. reflexivity. Qed.

Lemma join_secret_l : forall {l},
  join secret l = secret.
Proof. reflexivity. Qed.

Lemma join_secret_r : forall {l},
  join l secret = secret.
Proof. intros l. rewrite join_commutative.  reflexivity. Qed.

(* ================================================================= *)
(** ** 算术表达式的定型 *)

(** 下面为算术表达式的 IFC 定型关系 [L |-a- a \in l] 定义一组规则，
    读作「给定标签映射 [L]，表达式 [a] 具有标签 [l]」： *)

(**
                          -------------------                  (T_Num)
                          L |-a- n \in public

                           -----------------                    (T_Id)
                           L |-a- X \in L X

                  L |-a- a1 \in l1    L |-a- a2 \in l2
                  ------------------------------------        (T_Plus)
                      L |-a- a1+a2 \in join l1 l2

                  L |-a- a1 \in l1    L |-a- a2 \in l2
                  ------------------------------------       (T_Minus)
                      L |-a- a1-a2 \in join l1 l2

                  L |-a- a1 \in l1    L |-a- a2 \in l2
                  ------------------------------------        (T_Mult)
                      L |-a- a1*a2 \in join l1 l2
*)

Reserved Notation "L '|-a-' a \in l" (at level 40).

Inductive aexp_has_label (L:label_map) : aexp -> label -> Prop :=
  | T_Num : forall n,
       L |-a- (ANum n) \in public
  | T_Id : forall X,
       L |-a- (AId X) \in (L X)
  | T_Plus : forall a1 l1 a2 l2,
       L |-a- a1 \in l1 ->
       L |-a- a2 \in l2 ->
       L |-a- <{ a1 + a2 }> \in (join l1 l2)
  | T_Minus : forall a1 l1 a2 l2,
       L |-a- a1 \in l1 ->
       L |-a- a2 \in l2 ->
       L |-a- <{ a1 - a2 }> \in (join l1 l2)
  | T_Mult : forall a1 l1 a2 l2,
       L |-a- a1 \in l1 ->
       L |-a- a2 \in l2 ->
       L |-a- <{ a1 * a2 }> \in (join l1 l2)

where "L '|-a-' a '\in' l" := (aexp_has_label L a l).

(* ================================================================= *)
(** ** 计算算术表达式的标签 *)

(** 除了用归纳关系来【规约】表达式何时具有某个标签之外，我们还可以很容易地直接
    【计算】表达式的标签： *)

Fixpoint label_of_aexp (L:label_map) (a:aexp) : label :=
  match a with
  | ANum n => public
  | AId X => L X
  | <{ a1 + a2 }>
  | <{ a1 - a2 }>
  | <{ a1 * a2 }> => join (label_of_aexp L a1) (label_of_aexp L a2)
  end.

Lemma label_of_aexp_sound : forall L a,
    L |-a- a \in label_of_aexp L a.
Proof. intros L a. induction a; constructor; eauto. Qed.

Lemma label_of_aexp_unique : forall L a l,
  L |-a- a \in l ->
  l = label_of_aexp L a.
Proof.
  intros L a l H. induction H; simpl in *; subst; auto.
Qed.

(* ================================================================= *)
(** ** 算术表达式通过定型获得的非干扰性 *)

Theorem noninterferent_aexp : forall {L s1 s2 a},
  pub_equiv L s1 s2 ->
  L |-a- a \in public ->
  aeval s1 a = aeval s2 a.
Proof.
  intros L s1 s2 a Heq Ht. remember public as l.
  induction Ht; simpl.
  - reflexivity.
  - apply Heq. apply Heql.
  - destruct (join_public Heql) as [H1 H2].
    rewrite (IHHt1 H1). rewrite (IHHt2 H2). reflexivity.
  - destruct (join_public Heql) as [H1 H2].
    rewrite (IHHt1 H1). rewrite (IHHt2 H2). reflexivity.
  - destruct (join_public Heql) as [H1 H2].
    rewrite (IHHt1 H1). rewrite (IHHt2 H2). reflexivity.
Qed.

(* ================================================================= *)
(** ** 布尔表达式的定型 *)

(**
                         ----------------------               (T_True)
                         L |-b- true \in public

                         -----------------------             (T_False)
                         L |-b- false \in public

                  L |-a- a1 \in l1    L |-a- a2 \in l2
                  ------------------------------------          (T_Eq)
                      L |-b- a1=a2 \in join l1 l2

...

                             L |-b- b \in l
                            ---------------                    (T_Not)
                            L |-b- ~b \in l

                  L |-b- b1 \in l1    L |-b- b2 \in l2
                  ------------------------------------         (T_And)
                      L |-b- b1&&b2 \in join l1 l2
*)

Reserved Notation "L '|-b-' b \in l" (at level 40).

Inductive bexp_has_label (L:label_map) : bexp -> label -> Prop :=
  | T_True :
       L |-b- <{ true }> \in public
  | T_False :
       L |-b- <{ false }> \in public
  | T_Eq : forall a1 l1 a2 l2,
       L |-a- a1 \in l1 ->
       L |-a- a2 \in l2 ->
       L |-b- <{ a1 = a2 }> \in (join l1 l2)
  | T_Neq : forall a1 l1 a2 l2,
       L |-a- a1 \in l1 ->
       L |-a- a2 \in l2 ->
       L |-b- <{ a1 <> a2 }> \in (join l1 l2)
  | T_Le : forall a1 l1 a2 l2,
       L |-a- a1 \in l1 ->
       L |-a- a2 \in l2 ->
       L |-b- <{ a1 <= a2 }> \in (join l1 l2)
  | T_Gt : forall a1 l1 a2 l2,
       L |-a- a1 \in l1 ->
       L |-a- a2 \in l2 ->
       L |-b- <{ a1 > a2 }> \in (join l1 l2)
  | T_Not : forall b l,
       L |-b- b \in l ->
       L |-b- <{ ~b }> \in l
  | T_And : forall b1 l1 b2 l2,
       L |-b- b1 \in l1 ->
       L |-b- b2 \in l2 ->
       L |-b- <{ b1 && b2 }> \in (join l1 l2)

where "L '|-b-' b '\in' l" := (bexp_has_label L b l).

(* ================================================================= *)
(** ** 计算布尔表达式的标签 *)

Fixpoint label_of_bexp (L:label_map) (a:bexp) : label :=
  match a with
  | <{ true }> | <{ false }> => public
  | <{ a1 = a2 }>
  | <{ a1 <> a2 }>
  | <{ a1 <= a2 }>
  | <{ a1 > a2 }> => join (label_of_aexp L a1) (label_of_aexp L a2)
  | <{ ~b }> => label_of_bexp L b
  | <{ b1 && b2 }> => join (label_of_bexp L b1) (label_of_bexp L b2)
  end.

Lemma label_of_bexp_sound : forall L b,
    L |-b- b \in label_of_bexp L b.
Proof.
  intros L b. induction b; constructor;
    eauto using label_of_aexp_sound. Qed.

Lemma label_of_bexp_unique : forall L b l,
  L |-b- b \in l ->
  l = label_of_bexp L b.
Proof.
  intros L a l H.
  induction H as [ | | a1 l1 a2 l2 H1 H2
                     | a1 l1 a2 l2 H1 H2
                     | a1 l1 a2 l2 H1 H2
                     | a1 l1 a2 l2 H1 H2
                     | b l H1
                     | b1 l1 b2 l2 H1 H2];
  try apply label_of_aexp_unique in H1;
  try apply label_of_aexp_unique in H2; subst; reflexivity.
Qed.

(* ================================================================= *)
(** ** 布尔表达式通过定型获得的非干扰性 *)

Theorem noninterferent_bexp : forall {L s1 s2 b},
  pub_equiv L s1 s2 ->
  L |-b- b \in public ->
  beval s1 b = beval s2 b.
Proof.
  intros L s1 s2 b Heq Ht. remember public as l.
  induction Ht; simpl; try reflexivity;
    try (destruct (join_public Heql) as [H1 H2];
         rewrite H1 in *; rewrite H2 in *).
  - rewrite (noninterferent_aexp Heq H).
    rewrite (noninterferent_aexp Heq H0).
    reflexivity.
  - rewrite (noninterferent_aexp Heq H).
    rewrite (noninterferent_aexp Heq H0).
    reflexivity.
  - rewrite (noninterferent_aexp Heq H).
    rewrite (noninterferent_aexp Heq H0).
    reflexivity.
  - rewrite (noninterferent_aexp Heq H).
    rewrite (noninterferent_aexp Heq H0).
    reflexivity.
  - rewrite (IHHt Heql). reflexivity.
  - rewrite (IHHt1 Logic.eq_refl).
    rewrite (IHHt2 Logic.eq_refl). reflexivity.
Qed.

(* ################################################################# *)
(** * 禁止基于机密分支的严格类型系统 *)

(** 对于命令，我们先从一个禁止任何基于机密信息进行分支的简单类型系统入手；
    这一限制本身就足够强，足以阻止所有隐式流。 *)

(** 为了在赋值语句中阻止显式流，我们需要定义何时允许信息从标签为 [l1]
    的表达式流向标签为 [l2] 的变量。 *)

Definition can_flow (la lx : label) : bool :=
  match la, lx with
  | secret, public => false
  | _, _ => true
  end.

(** 仅当 [la = secret] 且 [lx = public] 时，[can_flow la lx] 才为 [false]，
    这禁止将机密表达式的值赋给公开变量。公开信息可以流向任何地方，而机密信息
    只能流向机密变量。 *)

(** 形式化地说，[can_flow l1 l2] 成立当且仅当源标签 [l1] 为公开或目标标签
    [l2] 为机密。下文将使用这一刻画来分类讨论赋值语句被类型系统接受的原因： *)

Lemma can_flow_true_iff : forall {l1 l2},
  can_flow l1 l2 = true <-> l1 = public \/ l2 = secret.
Proof.
  intros l1 l2. split.
  - intros H. destruct l1.
    + left. reflexivity.
    + right. destruct l2.
      * discriminate H.
      * reflexivity.
  - intros [H | H]; subst.
    + reflexivity.
    + destruct l1; reflexivity.
Qed.

Lemma can_flow_secret_l : forall {l},
  can_flow secret l = true -> l = secret.
Proof.
  intros l H. destruct l.
  - discriminate H.
  - reflexivity.
Qed.

Lemma can_flow_refl : forall {l},
  can_flow l l = true.
Proof. intros [|]; reflexivity. Qed.

Lemma can_flow_trans : forall {l1 l2 l3},
  can_flow l1 l2 = true ->
  can_flow l2 l3 = true ->
  can_flow l1 l3 = true.
Proof. intros l1 l2 l3 H12 H23.
  destruct l1; destruct l2; simpl in *; auto. discriminate H12. Qed.

Lemma can_flow_join_1 : forall {l1 l2 l},
  can_flow (join l1 l2) l = true ->
  can_flow l1 l = true.
Proof. intros l1 l2 l. destruct l1; [reflexivity | auto ]. Qed.

Lemma can_flow_join_2 : forall {l1 l2 l},
  can_flow (join l1 l2) l = true ->
  can_flow l2 l = true.
Proof. intros l1 l2 l. destruct l1; auto. destruct l2; auto. Qed.

Lemma can_flow_join_l : forall {l1 l2 l},
  can_flow l1 l = true ->
  can_flow l2 l = true ->
  can_flow (join l1 l2) l = true.
Proof. intros l1 l2 l H1 H2. destruct l1; simpl in *; auto. Qed.

Lemma can_flow_join_r1 : forall {l l1 l2},
  can_flow l l1 = true ->
  can_flow l (join l1 l2) = true.
Proof. intros l l1 l2 H. destruct l; destruct l1; simpl in *; auto.
       discriminate H. Qed.

Lemma can_flow_join_r2 : forall {l l1 l2},
  can_flow l l2 = true ->
  can_flow l (join l1 l2) = true.
Proof. intros l l1 l2 H. destruct l; destruct l1; simpl in *; auto. Qed.

(** 对于命令，我们利用前述关系，通过以下规则归纳定义 [cf_well_typed] 关系： *)

(**
                            ------------                    (CFWT_Skip)
                            L |-cf- skip

             L |-a- a \in la   can_flow la (L X) = true
             ------------------------------------------     (CFWT_Asgn)
                           L |-cf- X := a

                      L |-cf- c1    L |-cf- c2
                      ------------------------               (CFWT_Seq)
                            L |-cf- c1;c2

           L |-b- b \in public    L |-cf- c1    L |-cf- c2
           -----------------------------------------------    (CFWT_If)
                    L |-cf- if b then c1 else c2 end

                  L |-b- b \in public    L |-cf- c
                  --------------------------------         (CFWT_While)
                    L |-cf- while b do c end
*)

(** 直观上，显式流由赋值规则中的 [can_flow] 条件阻止，而隐式流则由要求
    [if] 和 [while] 的布尔条件必须为公开表达式来阻止。 *)

Reserved Notation "L '|-cf-' c" (at level 40).

Inductive cf_well_typed (L:label_map) : com -> Prop :=
  | CFWT_Com :
      L |-cf- <{ skip }>
  | CFWT_Asgn : forall X a la,
      L |-a- a \in la ->
      can_flow la (L X) = true ->
      L |-cf- <{ X := a }>
  | CFWT_Seq : forall c1 c2,
      L |-cf- c1 ->
      L |-cf- c2 ->
      L |-cf- <{ c1 ; c2 }>
  | CFWT_If : forall b c1 c2,
      L |-b- b \in public ->
      L |-cf- c1 ->
      L |-cf- c2 ->
      L |-cf- <{ if b then c1 else c2 end }>
  | CFWT_While : forall b c1,
      L |-b- b \in public ->
      L |-cf- c1 ->
      L |-cf- <{ while b do c1 end }>

where "L '|-cf-' c" := (cf_well_typed L c).

(* ================================================================= *)
(** ** [cf_well_typed] 的类型检查器 *)

Fixpoint cf_type_checker (L:label_map) (c:com) : bool :=
  match c with
  | <{ skip }> => true
  | <{ X := a }> => can_flow (label_of_aexp L a) (L X)
  | <{ c1 ; c2 }> => cf_type_checker L c1 && cf_type_checker L c2
  | <{ if b then c1 else c2 end }> =>
      (label_of_bexp L b =? public) &&
      cf_type_checker L c1 && cf_type_checker L c2
  | <{ while b do c1 end }> =>
      (label_of_bexp L b =? public) && cf_type_checker L c1
  end.

(** 该类型检查器相对于 [cf_well_typed] 关系是可靠且完备的（但如前所述，
    它相对于非干扰性不可能是完备的）。 *)

Lemma cf_type_checker_sound : forall L c,
  cf_type_checker L c = true ->
  L |-cf- c.
Proof.
  intros L c. induction c; simpl in *; econstructor;
    try rewrite andb_true_iff in *; try tauto;
    eauto using label_of_aexp_sound, label_of_bexp_sound.
  - destruct H as [H1 H2]. rewrite andb_true_iff in H1; try tauto.
    destruct H1 as [H11 H12]. apply label_eqb_eq in H11.
    rewrite <- H11. apply label_of_bexp_sound.
  - destruct H as [H1 H2]. rewrite andb_true_iff in H1; tauto.
  - destruct H as [H1 H2]. apply label_eqb_eq in H1.
    rewrite <- H1. apply label_of_bexp_sound.
Qed.

(** 上述证明使用了 [econstructor] 策略，它可视为 [constructor]
    与 [eapply] 的结合。与 [constructor] 类似，它会自动应用第一个能成功
    匹配目标的构造子；与 [eapply] 类似，所应用构造子的全称量化变量不必立即
    全部实例化，而可以留作存在性变量，待后续步骤（如 [eassumption] 或
    [eauto]）再行实例化。本章将大量使用该策略，并配合 [eexists] 一同使用；
    [eexists] 通过引入存在性变量，推迟为存在量词提供见证。 *)

Lemma cf_type_checker_complete : forall L c,
  cf_type_checker L c = false ->
  ~(L |-cf- c).
Proof.
  intros L c H Hc. induction Hc; simpl in *;
    try rewrite andb_false_iff in *;
    try tauto; try congruence.
  - apply label_of_aexp_unique in H0.
    rewrite H0 in *. congruence.
  - destruct H; eauto. rewrite andb_false_iff in H.
    destruct H; eauto. rewrite label_eqb_neq in H.
    apply label_of_bexp_unique in H0. congruence.
  - destruct H; eauto. rewrite label_eqb_neq in H.
    apply label_of_bexp_unique in H0. congruence.
Qed.

(** 值得注意的是，尽管我们的类型检查器相对于 [cf_well_typed] 关系是
    可靠且完备的，但该关系本身只是非干扰性的可靠过近似（下文将予证明），而非
    完备刻画。因此，类型检查器相对于非干扰性同样不完备，但它仍为证明非干扰性
    提供了一种高效手段。首先，我们用该类型检查器通过计算来证明或反驳具体程序的
    [cf_well_typed] 关系： *)

(* ================================================================= *)
(** ** 满足 [cf_well_typed] 的安全程序： *)

Example cf_wt_secure_com :
  LXP |-cf- <{ X := X+1;  (* 检查：can_flow public public（通过！） *)
               Y := X+Y*2 (* 检查：can_flow secret secret（通过！） *)
             }>.
Proof. apply cf_type_checker_sound. reflexivity. Qed.

(* ================================================================= *)
(** ** 被 [cf_well_typed] 阻止的显式流： *)

Example not_cf_wt_insecure_com1 :
  ~(LXP |-cf- <{ X := Y+1;  (* 检查：can_flow secret public（失败！） *)
                 Y := X+Y*2 (* 检查：can_flow secret secret（通过！） *)
               }>).
Proof. apply cf_type_checker_complete. reflexivity. Qed.

(* ================================================================= *)
(** ** 被 [cf_well_typed] 阻止的隐式流： *)

Example not_cf_wt_insecure_com2 :
  ~(LXP |-cf- <{ if Y=0  (* 检查：L |-b- Y=0 \in public（失败！） *)
                 then Y := 42
                 else X := X+1 (* <- 有害的隐式流！ *)
                 end }>).
Proof. apply cf_type_checker_complete. reflexivity. Qed.

(* ================================================================= *)
(** ** [cf_well_typed] 所强制保证的非干扰性 *)

(** 我们先给出几条将公开等价性与状态更新联系起来的引理：在两个状态中为同一变量
    赋以【相同】的值，或者在任一侧（或在两侧以【任意】两个值）更新一个【机密】
    变量，都会保持两个状态的公开等价性。 *)

Lemma pub_equiv_update_same : forall L s1 s2 x v,
  pub_equiv L s1 s2 ->
  pub_equiv L (x !-> v; s1) (x !-> v; s2).
Proof.
  intros L s1 s2 x v Heq y Hy. unfold t_update.
  (* 两侧仅在 [else] 分支中有所不同 *)
  rewrite (Heq y Hy). reflexivity.
Qed.

Lemma pub_equiv_update_secret_l : forall L s1 s2 x v,
  pub_equiv L s1 s2 ->
  L x = secret ->
  pub_equiv L (x !-> v; s1) s2.
Proof.
  intros L s1 s2 x v Heq Hx y Hy.
  (* 机密变量 [x] 不可能是公开变量 [y] *)
  assert (Hxy : x <> y).
  { intro Hc. subst. rewrite Hy in Hx. discriminate Hx. }
  rewrite (t_update_neq _ _ _ _ _ Hxy). apply Heq. apply Hy.
Qed.

Lemma pub_equiv_update_secret_r : forall L s1 s2 x v,
  pub_equiv L s1 s2 ->
  L x = secret ->
  pub_equiv L s1 (x !-> v; s2).
Proof.
  intros L s1 s2 x v Heq Hx. apply pub_equiv_sym.
  apply pub_equiv_update_secret_l.
  - apply pub_equiv_sym. apply Heq.
  - apply Hx.
Qed.

Lemma pub_equiv_update_secret : forall L s1 s2 x v1 v2,
  pub_equiv L s1 s2 ->
  L x = secret ->
  pub_equiv L (x !-> v1; s1) (x !-> v2; s2).
Proof.
  intros L s1 s2 x v1 v2 Heq Hx.
  apply pub_equiv_update_secret_l.
  - apply pub_equiv_update_secret_r.
    + apply Heq.
    + apply Hx.
  - apply Hx.
Qed.

(** 下面证明所有满足 [cf_well_typed] 的命令都满足 [noninterferent]： *)

Theorem cf_well_typed_noninterferent : forall L c,
  L |-cf- c ->
  noninterferent_com L c.
Proof.
  intros L c Hwt s1 s2 s1' s2' Heq Heval1 Heval2.
  generalize dependent s2'. generalize dependent s2.
  induction Heval1; intros s2 Heq s2' Heval2;
    inversion Heval2; inversion Hwt; subst.
  - (* Skip *) assumption.
  - (* Asgn *)
    apply can_flow_true_iff in H8.
    destruct H8 as [Hla | Hx].
    + (* la = public：两侧为 x 赋以相同的值 *)
      rewrite Hla in H7. rewrite (noninterferent_aexp Heq H7).
      apply pub_equiv_update_same. assumption.
    + (* L x = secret：所赋的值无关紧要 *)
      apply pub_equiv_update_secret; assumption.
  - (* Seq *)
    eapply IHHeval1_2; try eassumption.
    eapply IHHeval1_1; eassumption.
  - (* IfTrue + IfTrue *) eapply IHHeval1; eassumption.
  - (* IfTrue + IfFalse - 矛盾（由定型排除） *)
    rewrite (noninterferent_bexp Heq H10) in H.
    rewrite H in H5. discriminate H5.
  - (* IfFalse + IfTrue - 矛盾（由定型排除） *)
    rewrite (noninterferent_bexp Heq H10) in H.
    rewrite H in H5. discriminate H5.
  - (* IfFalse + IfFalse *) eapply IHHeval1; eassumption.
  - (* WhileFalse + WhileFalse *) assumption.
  - (* WhileFalse + WhileTrue - 矛盾（由定型排除） *)
    rewrite (noninterferent_bexp Heq H9) in H.
    rewrite H in H2. discriminate H2.
  - (* WhileTrue + WhileFalse - 矛盾（由定型排除） *)
    rewrite (noninterferent_bexp Heq H7) in H.
    rewrite H in H4. discriminate H4.
  - (* WhileTrue + WhileTrue *)
    eapply IHHeval1_2; try eassumption. eapply IHHeval1_1; eassumption.
Qed.

(** 回顾 [noninterferent_com] 的定义如下：

forall s1 s2 s1' s2',
  pub_equiv L s1 s2 ->
  s1 =[ c ]=> s1' ->
  s2 =[ c ]=> s2' ->
  pub_equiv L s1' s2'.

   主要直观在于两次执行将「步调一致」地推进，因为所有分支条件都被强制要求为公开的，
   因而在两次执行中总会求值为相同的布尔值。 *)

(** 该证明对 [s1 =[ c ]=> s1'] 做归纳，并对 [s2 =[ c ]=> s2'] 与
    [L |-cf- c] 做反演。下面是非形式化的两种最关键情况的证明梗概：

    - 条件分支情况：[c] 为 [if b then c1 else c2]，且有 [L |-cf- c1]、
      [L |-cf- c2] 与 [L |-b- b \in public]。根据最后这一事实，我们可以应用
      布尔表达式的非干扰性得到 [beval s1 b = beval s2 b]。若两者均为 [true]，
      则对 [c1] 应用归纳假设；若两者均为 [false]，则对 [c2] 应用归纳假设即可得证。

    - 赋值情况：[c] 为 [X := a]，且有 [L |-a- a \in la] 与
      [can_flow la (L X) = true]，由引理 [can_flow_true_iff] 可展开为
      [la = public \/ L X = secret]。

      若 [la = public]，则由算术表达式的非干扰性有 [aeval s1 a = aeval s2 a]，
      因此两侧为 [X] 赋以相同的值；由于初始状态公开等价，最终状态也必然公开等价。
      形式化地，这一情况使用上方的引理 [pub_equiv_update_same]。

      若 [L X = secret]，则在判定最终状态是否满足 [pub_equiv] 时，赋给 [X]
      的值无关紧要。形式化地，这一情况使用上方的引理 [pub_equiv_update_secret]。 *)

(* ================================================================= *)
(** ** 仅就非干扰性而言，[cf_well_typed] 过于严格 *)

(** 尽管我们刚刚证明了 [cf_well_typed] 蕴含非干扰性，但若仅以强制保证非干扰性
    为目标，这个类型系统未免过于严格。例如，下面这个程序仅仅因为根据机密信息
    做了分支，就被该类型系统拒绝了： *)

(** **** 练习： 1 star，标准 (not_cf_wt_noninterferent_com) *)

(** 使用类型检查器证明以下程序不满足 [cf_well_typed]（提示：该证明
    非常简单，若遇阻可参考上方的例子）： *)
Example not_cf_wt_noninterferent_com :
  ~(LXP |-cf- <{ if Y=0 (* 检查：L |-b- Y=0 \in public（失败！） *)
                 then Z := 0
                 else skip
                 end }>).
Proof. (* 在这里填写 *) Admitted.
(** [] *)

(** 然而该程序既不包含显式流，也不包含隐式流（因为被赋值的变量 [Z] 是机密的），
    所以直观上是安全的。 *)

(** 稍加努力我们便能形式化地证明这一点： *)
Example not_cf_wt_noninterferent_com_is_noninterferent:
  noninterferent_com LXP <{ if Y=0
                             then Z := 0
                             else skip
                             end }>.
Proof.
  unfold noninterferent_com.
  intros s1 s2 s1' s2' H red1 red2.
  invert red1; invert red2; invert H6; invert H8.
  - (* 两次运行均对机密变量 [Z] 赋值 *)
    apply pub_equiv_update_secret; [apply H | reflexivity].
  - (* 仅第一次运行对 [Z] 赋值 *)
    apply pub_equiv_update_secret_l; [apply H | reflexivity].
  - (* 仅第二次运行对 [Z] 赋值 *)
    apply pub_equiv_update_secret_r; [apply H | reflexivity].
  - (* 两次运行均未赋值，因此状态保持不变 *)
    apply H.
Qed.

(** 稍后我们将展示，[cf_well_typed] 不仅强制保证非干扰性，还强制保证一种称为
    控制流安全性的安全概念，它能够防范部分侧信道攻击，也是密码学常量时间的基础。 *)

(* ################################################################# *)
(** * 允许基于机密分支的 IFC 类型系统 *)

(** 现在我们研究一种更宽松的非干扰性类型系统，它允许基于机密信息进行分支
    [Volpano et al 1996] (in Bib.v)。

    此时为了阻止隐式流，我们需要追踪当前是否已经基于机密信息做过分支。为此我们
    引入一个【程序计数器标签|Program Counter (PC) Label】（[pc]），用于记录
    执行至当前位置所经历各分支条件的标签（通过并运算合并在一起）。 *)

(**
                      ----------------                      (NIWT_Skip)
                      L ;; pc |-ni- skip

      L |-a- a \in la   can_flow (join pc la) (L X) = true
      ----------------------------------------------------  (NIWT_Asgn)
                     L ;; pc |-ni- X := a

                L ;; pc |-ni- c1    L ;; pc |-ni- c2
                --------------------------------             (NIWT_Seq)
                      L ;; pc |-ni- c1;c2

           L |-b- b \in l    L ;; join pc l |-ni- c1
                             L ;; join pc l |-ni- c2
           ---------------------------------------            (NIWT_If)
              L ;; pc |-ni- if b then c1 else c2 end

              L |-b- b \in l    L ;; join pc l |-ni- c
              --------------------------------------       (NIWT_While)
                L ;; pc |-ni- while b do c end
*)

(** 现在我们允许在 [if] 和 [while] 中根据任意布尔表达式进行分支，但会把分支
    表达式的标签并入 [pc]。随后在赋值规则中，我们要求 [pc] 标签也能流向被赋值
    变量的标签，以继续阻止隐式流。 *)

(** 顺序组合规则也比表面看起来更值得玩味：[c1] 与 [c2] 都在与整个顺序语句
    【相同】的 [pc] 标签下进行类型检查。具体而言，在 [c1] 【内部】基于机密
    分支只会在 [c1] 的各个分支中提升 [pc] 标签；一旦这些分支结束，控制流便会
    重新汇合到同一个程序点，无论先前走了哪个分支，[c2] 都会被执行。因此，
    在原本的 [pc] 标签下对 [c2] 进行类型检查是完全合理的，不受 [c1] 内部分支的
    影响。例如，[[if Y = 0 then Z := 0 else skip end; X := 42]] 是良型的：
    对公开变量 [X] 的赋值发生在控制流重新汇合之后，所以不会泄漏关于机密变量 [Y]
    的任何信息。之所以能如此重置 [pc] 标签，是因为 Imp 仅包含结构化控制流；
    在支持非结构化跳转（如 [goto]）的语言中，追踪 [pc] 标签会困难得多。 *)

Reserved Notation "L ';;' pc '|-ni-' c" (at level 40).

Inductive ni_well_typed (L:label_map) : label -> com -> Prop :=
  | NIWT_Com : forall pc,
      L ;; pc |-ni- <{ skip }>
  | NIWT_Asgn : forall pc X a la,
      L |-a- a \in la ->
      can_flow (join pc la) (L X) = true ->
      L ;; pc |-ni- <{ X := a }>
  | NIWT_Seq : forall pc c1 c2,
      L ;; pc |-ni- c1 ->
      L ;; pc |-ni- c2 ->
      L ;; pc |-ni- <{ c1 ; c2 }>
  | NIWT_If : forall pc b l c1 c2,
      L |-b- b \in l ->
      L ;; (join pc l) |-ni- c1 ->
      L ;; (join pc l) |-ni- c2 ->
      L ;; pc |-ni- <{ if b then c1 else c2 end }>
  | NIWT_While : forall pc b l c1,
      L |-b- b \in l ->
      L ;; (join pc l) |-ni- c1 ->
      L ;; pc |-ni- <{ while b do c1 end }>

where "L ';;' pc '|-ni-' c" := (ni_well_typed L pc c).

(* ================================================================= *)
(** ** [ni_well_typed] 关系的类型检查器 *)

Fixpoint ni_type_checker (L:label_map) (pc:label) (c:com) : bool :=
  match c with
  | <{ skip }> => true
  | <{ X := a }> => can_flow (join pc (label_of_aexp L a)) (L X)
  | <{ c1 ; c2 }> => ni_type_checker L pc c1 && ni_type_checker L pc c2
  | <{ if b then c1 else c2 end }> =>
      ni_type_checker L (join pc (label_of_bexp L b)) c1 &&
      ni_type_checker L (join pc (label_of_bexp L b)) c2
  | <{ while b do c1 end }> =>
      ni_type_checker L (join pc (label_of_bexp L b)) c1
  end.

Lemma ni_type_checker_sound : forall L pc c,
  ni_type_checker L pc c = true ->
  L ;; pc |-ni- c.
Proof.
  intros L pc c. generalize dependent pc.
  induction c; intros pc H; simpl in *; econstructor;
    try rewrite andb_true_iff in *;
    try destruct H; try tauto;
    eauto using label_of_aexp_sound, label_of_bexp_sound.
Qed.

Lemma ni_type_checker_complete : forall L pc c,
  ni_type_checker L pc c = false ->
  ~(L ;; pc |-ni- c).
Proof.
  intros L pc c H Hc. induction Hc; simpl in *;
    try rewrite andb_false_iff in *; try tauto; try congruence.
  - apply label_of_aexp_unique in H0.
    rewrite H0 in *. congruence.
  - destruct H; apply label_of_bexp_unique in H0; subst; eauto.
  - destruct H; apply label_of_bexp_unique in H0; subst; eauto.
Qed.

(** 借助这一更宽松的类型系统，我们可以接受更多先前被 [cf_well_typed] 拒绝的
    非干扰程序，包括上面那个例子的扩展版本： *)

Definition secure_com3 : com :=
  <{ if Y=0 (* 将 pc 标签从 public 提升为 secret *)
     then Z := 0 (* 检查：[can_flow secret secret]（通过！） *)
     else skip
     end;
     X := 42 (* pc 重置为 public；
                检查：[can_flow public public]（通过！） *) }>.

Example secure_com3_ni_well_typed :
  LXP ;; public |-ni- secure_com3.
Proof. apply ni_type_checker_sound. reflexivity. Qed.

(** 同时我们依然阻止了隐式流： *)

Example not_ni_wt_insecure_com2 :
  ~(LXP ;; public |-ni-
    <{ if Y=0  (* 将 pc 标签从 public 提升为 secret *)
       then Y := 42
       else X := X+1 (* 检查：[can_flow secret public]（失败！） *)
       end }>).
Proof. apply ni_type_checker_complete. reflexivity. Qed.

(* ================================================================= *)
(** ** 处理执行不同代码的非同步运行 *)

(** 为了证明上述类型系统尽管允许基于机密分支，却依然能强制保证非干扰性，
    下面的 [different_code] 推论至关重要；它的证明可由下方的基础引理轻松得出： *)

Lemma secret_run : forall L c s s',
  L;; secret |-ni- c ->
  s =[ c ]=> s' ->
  pub_equiv L s s'.
Proof.
  intros L c s s' Hwt Heval. induction Heval; inversion Hwt;
    subst; eauto using pub_equiv_trans, pub_equiv_refl.
  - (* 赋值情况：阻止隐式流的关键所在 *)
    apply pub_equiv_update_secret_r.
    + apply pub_equiv_refl.
    + (* 类型系统禁止在基于机密分支之后对公开变量赋值 *)
      rewrite join_secret_l in H4. apply can_flow_secret_l. apply H4.
Qed.

Corollary different_code : forall L c1 c2 s1 s2 s1' s2',
  L;; secret |-ni- c1 ->
  L;; secret |-ni- c2 ->
  pub_equiv L s1 s2 ->
  s1 =[ c1 ]=> s1' ->
  s2 =[ c2 ]=> s2' ->
  pub_equiv L s1' s2'.
Proof.
  intros L c1 c2 s1 s2 s1' s2' Hwt1 Hwt2 Hequiv Heval1 Heval2.
  eapply secret_run in Hwt1; [| eassumption].
  eapply secret_run in Hwt2; [| eassumption].
  apply pub_equiv_sym in Hwt1.
  eapply pub_equiv_trans; try eassumption.
  eapply pub_equiv_trans; eassumption.
Qed.

(* ================================================================= *)
(** ** 证明 [ni_well_typed] 命令满足非干扰性 *)

Theorem ni_well_typed_noninterferent : forall L pc c,
  L;; pc |-ni- c ->
  noninterferent_com L c.
Proof.
  intros L pc c Hwt s1 s2 s1' s2' Heq Heval1 Heval2.
  generalize dependent s2'. generalize dependent s2.
  generalize dependent pc.
  induction Heval1; intros pc Hwt s2 Heq s2' Heval2;
    inversion Heval2; inversion Hwt; subst.
  - assumption.
  - (* Asgn *)
    apply can_flow_true_iff in H9. destruct H9 as [Hla | Hx].
    + (* la = public：两侧为 x 赋以相同的值 *)
      apply join_public in Hla. destruct Hla as [_ Hla]. subst.
      rewrite (noninterferent_aexp Heq H8).
      apply pub_equiv_update_same. assumption.
    + (* L x = secret：所赋的值无关紧要 *)
      apply pub_equiv_update_secret; assumption.
  - eapply IHHeval1_2; try eassumption. eapply IHHeval1_1; eassumption.
  - (* if true-true *)
    eapply IHHeval1; eassumption.
  - (* if true-false *) destruct l.
    + rewrite (noninterferent_bexp Heq H11) in H.
      rewrite H in H5. discriminate H5.
    + repeat rewrite join_secret_r in *.
      eapply different_code with (c1:=c1) (c2:=c2); eassumption.
  - (* if false-true *) destruct l.
    + rewrite (noninterferent_bexp Heq H11) in H.
      rewrite H in H5. discriminate H5.
    + repeat rewrite join_secret_r in *.
      eapply different_code with (c1:=c2) (c2:=c1); eassumption.
  - (* if false-false *)
    eapply IHHeval1; eassumption.
  - (* while false-false *) assumption.
  - (* while false-true *) destruct l.
    + rewrite (noninterferent_bexp Heq H10) in H.
      rewrite H in H2. discriminate H2.
    + repeat rewrite join_secret_r in *.
      eapply different_code
        with (c1:=<{skip}>) (c2:=<{c;while b do c end}>);
        repeat (try eassumption; try econstructor).
  - (* while true-false *) destruct l.
    + rewrite (noninterferent_bexp Heq H8) in H.
      rewrite H in H4. discriminate H4.
    + repeat rewrite join_secret_r in *.
      eapply different_code
        with (c1:=<{c;while b do c end}>) (c2:=<{skip}>);
        repeat (try eassumption; try econstructor).
  - (* while true-true *)
    eapply IHHeval1_2; try eassumption. eapply IHHeval1_1; eassumption.
Qed.

(** 这份非干扰性证明依然相对简洁，因为所有因机密信息而走向不同分支的情况，
    都可以统一交给 [different_code] 引理处理。

    让非干扰性证明保持简洁的另一关键因素，在于我们为 Imp 采用的是大步语义。 *)

(* ################################################################# *)
(** * 终止敏感非干扰性的类型系统 *)

(** 上文使用的非干扰性概念是「终止不敏感的」。若进一步拒绝依赖于机密信息的
    循环条件，我们实际上可以强制保证【终止敏感非干扰性|Termination-Sensitive
    Noninterference】（TSNI），在该模型下攻击者还能观察到程序是否终止。 *)

(** 因此我们可以证明 [cf_well_typed] 强制保证 TSNI，但该定型关系过于严格，
    因为在 TSNI 下我们仍可允许 if-then-else 条件依赖于机密信息。于是我们定义
    另一个仅禁止【循环】条件依赖机密信息的类型系统 [Volpano and Smith 1997] (in Bib.v)。 *)

(** 我们只需更新 [ni_well_typed] 中的 while 规则。下面是原先用于
    【终止不敏感非干扰性|Termination-Insensitive Noninterference】（TINI）的规则：

              L |-b- b \in l    L ;; join pc l |-ni- c
              --------------------------------------       (NIWT_While)
                L ;; pc |-ni- while b do c end

    下面是用于终止敏感非干扰性（TSNI）的新规则：

          L |-b- b \in public    L ;; public |-ts- c
          ------------------------------------------       (TSWT_While)
             L ;; public |-ts- while b do c end

   除了要求 [b] 的标签为 [public] 之外，该规则还要求一旦通过 if-then-else
   基于机密信息进行了分支（即 [pc=secret]），就不允许再出现 while 循环。 *)

Reserved Notation "L ';;' pc '|-ts-' c" (at level 40).

Inductive ts_well_typed (L:label_map) : label -> com -> Prop :=
  | TSWT_Com : forall pc,
      L;; pc |-ts- <{ skip }>
  | TSWT_Asgn : forall pc X a la,
      L |-a- a \in la ->
      can_flow (join pc la) (L X) = true ->
      L;; pc |-ts- <{ X := a }>
  | TSWT_Seq : forall pc c1 c2,
      L;; pc |-ts- c1 ->
      L;; pc |-ts- c2 ->
      L;; pc |-ts- <{ c1 ; c2 }>
  | TSWT_If : forall pc b l c1 c2,
      L |-b- b \in l ->
      L;; (join pc l) |-ts- c1 ->
      L;; (join pc l) |-ts- c2 ->
      L;; pc |-ts- <{ if b then c1 else c2 end }>
  | TSWT_While : forall b c1,
      L |-b- b \in public -> (* <-- 新增 *)
      L;; public |-ts- c1 -> (* <-- 仅限 pc=public *)
      L;; public |-ts- <{ while b do c1 end }>

where "L ';;' pc '|-ts-' c" := (ts_well_typed L pc c).

(* ================================================================= *)
(** ** TSNI 类型检查器 *)

(** 在下面的练习中，你将为上述 TSNI 类型系统编写一个类型检查器，并证明该
    类型检查器的可靠性与完备性。 *)

(** **** 练习： 2 stars，标准 (ts_type_checker) *)
Fixpoint ts_type_checker (L:label_map) (pc:label) (c:com) : bool :=
  match c with
  | <{ skip }> => true
  | <{ X := a }> => can_flow (join pc (label_of_aexp L a)) (L X)
  | <{ c1 ; c2 }> => ts_type_checker L pc c1 && ts_type_checker L pc c2
  | <{ if b then c1 else c2 end }> =>
      ts_type_checker L (join pc (label_of_bexp L b)) c1 &&
      ts_type_checker L (join pc (label_of_bexp L b)) c2
  (* 在这里填写 *)
   | _ => false (* <--- 在此添加针对 while 的类型检查代码 *)
    end.
(** [] *)

(** **** 练习： 2 stars，标准 (ts_type_checker_sound) *)
Lemma ts_type_checker_sound : forall L pc c,
  ts_type_checker L pc c = true ->
  L ;; pc |-ts- c.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (ts_type_checker_complete) *)
Lemma ts_type_checker_complete : forall L pc c,
  ts_type_checker L pc c = false ->
  ~(L ;; pc |-ts- c).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 借助这一终止敏感类型系统，我们得以拒绝那些仅靠终止行为本身就泄漏机密信息
    的程序： *)

Print termination_leak.
(* =  <{ if Y = 0                    (* Y 是机密变量 *)
         then while true do skip end (* 若 Y = 0 则永不终止 *)
         else skip                   (* 若 Y <> 0 则立即终止 *)
         end }>. *)

(** 先前的终止不敏感类型系统会接受该程序： *)

Example ni_termination_leak :
  LXP ;; public |-ni- termination_leak.
Proof. apply ni_type_checker_sound. reflexivity. Qed.

(** 但新的终止敏感类型系统会拒绝它，你可以用自己编写的类型检查器来证明这一点： *)

(** **** 练习： 1 star，标准 (not_ts_non_termination_com) *)
Example not_ts_non_termination_com :
  ~(LXP ;; public |-ts- termination_leak).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 我们在 [Noninterference] 中将 TSNI 定义如下： *)

Print tsni_com_R.
(* fun R L c => *)
(*   forall s1 s2 s1', *)
(*   R c s1 s1' -> *)
(*   pub_equiv L s1 s2 -> *)
(*   (exists s2', R c s2 s2' /\ pub_equiv L s1' s2'). *)

(** 我们只需将该定义中的关系 [R] 实例化为 [ceval]： *)

Definition tsni_com := tsni_com_R ceval.

(* ================================================================= *)
(** ** [tsni] 的等价刻画 *)

(** 为了证明终止敏感类型系统的安全性，我们依赖 [tsni] 的一种等价刻画： *)

Definition pub_equiv_equiterminating L c := forall s1 s1',
  s1 =[ c ]=> s1' ->
  forall s2, pub_equiv L s1 s2 ->
  exists s2', s2 =[ c ]=> s2'.

Definition tsni_alt L c :=
  noninterferent_com L c /\ pub_equiv_equiterminating L c.

Lemma tsni_com_tsni_alt_same: forall L c,
  tsni_com L c <-> tsni_alt L c.
Proof.
  unfold tsni_com, tsni_com_R, tsni_alt. split.
  (* tsni_com -> tsni_alt *)
  - intros H. split.
    + (* noninterferent *)
      unfold noninterferent_com.
      intros s1 s2 s1' s2' PEQ E1 E2.
      eapply H in E1; eauto. destruct E1 as [s2'' [E2' PEQ']].
      (* [tsni] 的定义要求 Imp 具有确定性。 *)
      eapply ceval_deterministic in E2; eauto. subst. eauto.
    + (* pub_equiv_equiterminating *)
      unfold pub_equiv_equiterminating. intros s1 s1' E1 s2 PEQ1.
      eapply H in E1; eauto. destruct E1 as [s2' [E2 PEQ2]].
      eexists. eassumption.
  (* tsni_alt -> tsni_com *)
  - intros [NI EQT] s1 s2 s1' E1 PEQ.
    specialize (EQT s1 s1' E1 s2 PEQ). destruct EQT as [s2' E].
    specialize (NI s1 s2 s1' s2' PEQ E1 E).
    exists s2'. split; auto.
Qed.

(* ================================================================= *)
(** ** 先证明 [ts_well_typed] 强制保证 [noninterference] *)

(** 我们首先证明 [ts_well_typed] 蕴含 [ni_well_typed]，从而由前文定理立即可得
    （终止不敏感的）[noninterference]。 *)

Theorem ts_well_typed_ni_well_typed : forall L c pc,
  L;; pc |-ts- c ->
  L;; pc |-ni- c.
Proof.
  intros L c pc H. induction H; econstructor; eassumption.
Qed.

Theorem ts_well_typed_noninterferent : forall L c,
  L;; public |-ts- c ->
  noninterferent_com L c.
Proof.
  intros L c H. apply ts_well_typed_ni_well_typed in H.
  apply ni_well_typed_noninterferent in H. apply H.
Qed.

(* ================================================================= *)
(** ** 利用该结论证明 [ts_well_typed] 强制保证等终止性 *)

(** 接着我们证明 [L;; secret |-ts- c] 能保证 [c] 从任意初始状态出发都会终止： *)

Lemma ts_secret_run_terminating : forall L c s,
  L;; secret |-ts- c ->
  exists s', s =[ c ]=> s'.
Proof.
  intros L c s Hwt. remember secret as l.
  generalize dependent s. induction Hwt; intro s.
  - eexists. econstructor.
  - eexists. econstructor. reflexivity.
  - destruct (IHHwt1 Heql s) as  [s' IH1].
    destruct (IHHwt2 Heql s') as [s'' IH2].
    eexists. econstructor; eassumption.
  - rewrite Heql in *. rewrite join_secret_l in *.
    destruct (IHHwt1 Logic.eq_refl s) as [s1 IH1].
    destruct (IHHwt2 Logic.eq_refl s) as [s2 IH2].
    destruct (beval s b) eqn:Heq; eexists; econstructor; eassumption.
  - discriminate Heql.
Qed.

(** 我们据此证明 [ts_well_typed] 蕴含【等终止性|Equitermination】。
    该证明需要用到 [ts_well_typed_noninterferent]，否则在 [E_Seq] 与
    [E_WhileTrue] 两种情况下归纳无法顺利推进： *)

Print pub_equiv_equiterminating. (* [[
= fun L c => forall s1 s1',
    s1 =[ c ]=> s1' ->
    forall s2, pub_equiv L s1 s2 ->
    exists s2', s2 =[ c ]=> s2'. ]]
*)

Theorem ts_wt_pub_equiv_equiterminating : forall L c,
  L;; public |-ts- c ->
  pub_equiv_equiterminating L c.
Proof.
  intros L C Hwt s1 s1' Heval.
  induction Heval; intros s2 Heq; inversion Hwt; subst.
  - eexists. constructor.
  - eexists. econstructor. reflexivity.
  - destruct (IHHeval1 H2 _ Heq) as [s2' IH1].
    assert (Heq' : pub_equiv L st' s2').
    { eapply ts_well_typed_noninterferent;
        [ | eassumption | eassumption | eassumption]. assumption. }
    destruct (IHHeval2 H3 _ Heq') as [s2'' IH2].
    eexists. econstructor; eassumption.
  - rewrite join_public_l in *. destruct l.
    + destruct (IHHeval H5 _ Heq) as [s2' IH1].
      eexists. apply E_IfTrue; [ | eassumption ].
      * eapply noninterferent_bexp in Heq; [ | eassumption ]. congruence.
    + eapply ts_secret_run_terminating in H5. destruct H5 as [s1' H5].
      eapply ts_secret_run_terminating in H6. destruct H6 as [s2' H6].
      destruct (beval s2 b) eqn:Heq2; eexists; econstructor; eassumption.
  - rewrite join_public_l in *. destruct l.
    + destruct (IHHeval H6 _ Heq) as [s2' IH1].
      eexists. apply E_IfFalse; [ | eassumption ].
      * eapply noninterferent_bexp in Heq; [ | eassumption ]. congruence.
    + eapply ts_secret_run_terminating in H5. destruct H5 as [s1' H5].
      eapply ts_secret_run_terminating in H6. destruct H6 as [s2' H6].
      destruct (beval s2 b) eqn:Heq2; eexists; econstructor; eassumption.
  - eapply noninterferent_bexp in Heq; [ | eassumption ].
    eexists. apply E_WhileFalse. congruence.
  - destruct (IHHeval1 H3 _ Heq) as [s2' IH1].
    assert (Heq' : pub_equiv L st' s2').
    { eapply ts_well_typed_noninterferent;
        [ | eassumption | eassumption | eassumption]. assumption. }
    destruct (IHHeval2 Hwt _ Heq') as [s2'' IH2].
    eapply noninterferent_bexp in Heq; [ | eassumption ].
    eexists. eapply E_WhileTrue; try congruence; eassumption.
Qed.

(* ================================================================= *)
(** ** 综合上述结论证明 [ts_well_typed] 强制保证 [tsni] *)

(** 最后，（终止不敏感的）非干扰性与等终止性合在一起，直接蕴含 [tsni]： *)

Corollary ts_well_typed_tsni : forall L c,
  L;; public |-ts- c ->
  tsni_com L c.
Proof.
  intros L c Hwt. apply tsni_com_tsni_alt_same. split.
  - apply ts_well_typed_noninterferent. assumption.
  - eapply ts_wt_pub_equiv_equiterminating. assumption.
Qed.

(** **** 练习： 2 stars，标准 (cf_well_typed_tsni) *)

(** 本章开头引入的严格关系 [cf_well_typed] 比 [ts_well_typed] 更强：它不仅
    禁止循环条件依赖机密信息，还禁止任何基于机密信息的分支。请证明任意满足
    [cf_well_typed] 的命令在 [public] 的 [pc] 标签下也都满足 [ts_well_typed]
    （提示：该证明一行即可完成）。 *)

Theorem cf_well_typed_ts_well_typed : forall L c,
  L |-cf- c ->
  L;; public |-ts- c.
Proof.
  (* 在这里填写 *) Admitted.

(** 利用这一结论推导出 [cf_well_typed] 同样强制保证 [tsni]： *)

Corollary cf_well_typed_tsni : forall L c,
  L |-cf- c ->
  tsni_com L c.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 程序划分（选学） *)

(** 在 [Noninterference] 中我们证明了每个满足非干扰性的函数都可以拆分为
    一个仅使用公开输入计算公开输出的公开部分，以及一个机密部分（见
    [noninterferent_splittable]）。安全多执行（SME）以动态方式利用了这一性质：
    将原封不动的程序运行两遍，其中一遍传入虚拟的机密输入。
    【程序划分|Program Partitioning】则以语法方式实现类似的拆分：它为公开部分
    生成一个甚至完全不提及机密信息的程序。这一思想曾在分布式程序领域得到研究，
    其中公开部分可以直接运行在不受信任的主机上 [Zdancewic et al 2002] (in Bib.v)
    [Fournet et al 2009] (in Bib.v)。这里我们为 Imp 形式化该思想的一个极简变体，
    展示对于满足 [ni_well_typed] 的程序，朴素的语法切片就足以胜任。事实上它
    还能做到更多：程序划分为所有满足 [ni_well_typed] 的程序提供了一种
    【完全透明|Fully Transparent】的强制执行机制，而 SME 的完全透明性则要求程序
    满足更强的 TSNI 性质（[tsni_transparent_sme_com]）。

    公开切片仅保留程序中标签可以流向 [public] 的部分，并将其他所有部分（包括
    整个带有机密守卫的条件语句与循环）替换为 [skip]： *)

Fixpoint pub_slice (L:label_map) (c:com) : com :=
  match c with
  | <{ skip }> => <{ skip }>
  | <{ x := a }> =>
      if can_flow (L x) public then <{ x := a }> else <{ skip }>
  | <{ c1 ; c2 }> => <{ pub_slice L c1 ; pub_slice L c2 }>
  | <{ if b then c1 else c2 end }> =>
      if can_flow (label_of_bexp L b) public
      then <{ if b then pub_slice L c1 else pub_slice L c2 end }>
      else <{ skip }>
  | <{ while b do c1 end }> =>
      if can_flow (label_of_bexp L b) public
      then <{ while b do pub_slice L c1 end }>
      else <{ skip }>
  end.

(** 在 [pub_slice] 中，我们检测 [can_flow (L x) public] 而非直接比较标签
    是否相等，因为这种表述可以自然推广到更丰富的标签格：在层级 [l] 处的切片会
    保留所有标签能流向 [l] 的程序部分，正如前文引用的分布式程序划分工作所做的那样。
    在只有两个标签的情形下，能流向 [public] 就等价于本身为 [public]，如下方引理
    所记录的： *)

Lemma can_flow_public : forall {l},
  can_flow l public = true -> l = public.
Proof. destruct l; [reflexivity | discriminate]. Qed.

(** 让我们看看在仅 [X] 为公开的标签映射 [LXP] 下，[pub_slice] 对前文几个
    示例程序会生成什么结果。老朋友 [termination_leak] 满足 [ni_well_typed]，
    我们可以用类型检查器证明这一点： *)

Print termination_leak.
(* = <{ if Y = 0
        then while true do skip end
        else skip end }> *)

Example termination_leak_ni_well_typed :
  LXP ;; public |-ni- termination_leak.
Proof. apply ni_type_checker_sound. reflexivity. Qed.

(** 它的公开切片将整个程序都丢弃了：由于守卫条件是机密的，整个条件语句（包括
    其中的循环）都被替换为 [skip]： *)

Definition pub_slice_termination_leak : com :=
  <{ skip }>.

Lemma pub_slice_termination_leak_check :
  pub_slice LXP termination_leak = pub_slice_termination_leak.
Proof. reflexivity. Qed.

(** 对于同时包含公开操作的程序，只有由机密守卫保护的部分会被丢弃。回顾
    [secure_com3]，它虽然基于机密分支但依然满足 [ni_well_typed]（见
    [secure_com3_ni_well_typed]）：其整个条件语句都被替换为 [skip]，
    而公开赋值则得以保留： *)

Print secure_com3.
(* = <{ if Y=0 then Z := 0 else skip end; X := 42 }> *)

Definition pub_slice_secure_com3 : com :=
  <{ skip; X := 42 }>.

Lemma pub_slice_secure_com3_check :
  pub_slice LXP secure_com3 = pub_slice_secure_com3.
Proof. reflexivity. Qed.

(** **** 练习： 1 star，标准，可选 (pub_slice_secure_com)

    请显式写出 [pub_slice] 为 [Noninterference] 中的示例 [secure_com]
    所生成的程序，并用该变换检验你的答案： *)

Print secure_com.
(* = <{ X := X+1; Y := (X-1)+Y*2 }> *)

(** 该示例同样满足 [ni_well_typed]： *)

Example secure_com_ni_well_typed :
  LXP ;; public |-ni- secure_com.
Proof. apply ni_type_checker_sound. reflexivity. Qed.

Definition pub_slice_secure_com : com
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Lemma pub_slice_secure_com_check :
  pub_slice LXP secure_com = pub_slice_secure_com.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 对满足 [ni_well_typed] 的程序而言，整块丢弃由机密守卫保护的条件语句与循环
    是完全正当的：它们的 [pc] 约束保证了在机密守卫下只能对机密变量赋值，这正是
    我们在 [secret_run] 中证明的限制性质。由此得到下面的正确性定理，其中切片
    可以从任意在公开变量上与原初始状态 [s] 一致的状态 [t] 出发运行，从而明确
    表明切片仅需公开输入。若将 [pub_slice] 视为把程序编译为公开切片的编译器，
    这就是在公开等价意义下的【前向编译器正确性|Forward Compiler Correctness】
    结果：原程序的每一次运行都对应编译后程序的一次运行： *)

Theorem pub_slice_fwd_correct : forall L c s s' t,
  L ;; public |-ni- c ->
  s =[ c ]=> s' ->
  pub_equiv L s t ->
  exists t', t =[ pub_slice L c ]=> t' /\ pub_equiv L s' t'.
Proof.
  intros L c s s' t Hwt0 Heval.
  generalize dependent t. generalize dependent Hwt0.
  induction Heval
    as [ s | s a n x Hae
       | c1 c2 s s1 s2 Hev1 IH1 Hev2 IH2
       | s s' b c1 c2 Hbv Hev IH
       | s s' b c1 c2 Hbv Hev IH
       | b s c1 Hbv
       | s s1 s2 b c1 Hbv Hev1 IH1 Hev2 IH2 ];
    intros Hwt t Ht;
    inversion Hwt
      as [ pc | pc X a' la Ha Hflow
         | pc c1' c2' Hc1 Hc2
         | pc b' l c1' c2' Hb Hc1 Hc2
         | pc b' l c1' Hb Hc1 ]; subst; simpl.
  - (* E_Skip *) exists t. split; [constructor | assumption].
  - (* E_Asgn *)
    destruct (L x) eqn:HLx; simpl.
    + (* L x = public *)
      simpl in Hflow. apply can_flow_public in Hflow. subst la.
      exists (x !-> aeval t a; t). split.
      * apply E_Asgn. reflexivity.
      * rewrite (noninterferent_aexp Ht Ha).
        apply pub_equiv_update_same. assumption.
    + (* L x = secret *)
      exists t. split; [constructor |].
      apply pub_equiv_update_secret_l; assumption.
  - (* E_Seq *)
    edestruct IH1 as [t1 [He1 Hq1]]; eauto.
    edestruct IH2 as [t2 [He2 Hq2]]; eauto.
    exists t2. split; [eapply E_Seq; eauto | assumption].
  - (* E_IfTrue *)
    apply label_of_bexp_unique in Hb as Hlab.
    rewrite <- Hlab. destruct l; simpl.
    + (* 公开守卫 *)
      edestruct IH as [t' [He Hq]]; eauto.
      exists t'. split; [| assumption].
      apply E_IfTrue; [| assumption].
      rewrite <- (noninterferent_bexp Ht Hb). assumption.
    + (* 机密守卫 *)
      exists t. split; [constructor |].
      assert (Hconf : pub_equiv L s s')
        by (eapply secret_run; [exact Hc1 | assumption]).
      eapply pub_equiv_trans;
        [apply pub_equiv_sym; eassumption | assumption].
  - (* E_IfFalse *)
    apply label_of_bexp_unique in Hb as Hlab.
    rewrite <- Hlab. destruct l; simpl.
    + edestruct IH as [t' [He Hq]]; eauto.
      exists t'. split; [| assumption].
      apply E_IfFalse; [| assumption].
      rewrite <- (noninterferent_bexp Ht Hb). assumption.
    + exists t. split; [constructor |].
      assert (Hconf : pub_equiv L s s')
        by (eapply secret_run; [exact Hc2 | assumption]).
      eapply pub_equiv_trans;
        [apply pub_equiv_sym; eassumption | assumption].
  - (* E_WhileFalse *)
    apply label_of_bexp_unique in Hb as Hlab.
    rewrite <- Hlab. destruct l; simpl.
    + exists t. split; [| assumption].
      apply E_WhileFalse.
      rewrite <- (noninterferent_bexp Ht Hb). assumption.
    + exists t. split; [constructor | assumption].
  - (* E_WhileTrue *)
    apply label_of_bexp_unique in Hb as Hlab.
    rewrite <- Hlab. destruct l; simpl.
    + (* 公开守卫 *)
      edestruct IH1 as [t1 [He1 Hq1]]; eauto.
      edestruct IH2 as [t2 [He2 Hq2]]; eauto.
      simpl in He2. rewrite <- Hlab in He2. simpl in He2.
      exists t2. split; [| assumption].
      eapply E_WhileTrue; [| eassumption | eassumption].
      rewrite <- (noninterferent_bexp Ht Hb). assumption.
    + (* 机密守卫 *)
      exists t. split; [constructor |].
      assert (Hwtsec : L ;; secret |-ni- <{ while b do c1 end }>).
      { eapply NIWT_While; [eassumption |]. exact Hc1. }
      assert (Hfull : s =[ while b do c1 end ]=> s2)
        by (eapply E_WhileTrue; eauto).
      assert (Hconf : pub_equiv L s s2)
        by (eapply secret_run; eassumption).
      eapply pub_equiv_trans;
        [apply pub_equiv_sym; eassumption | assumption].
Qed.

(** 允许切片从任意公开等价状态 [t] 出发运行的这一普遍性，正是
    [pub_slice_fwd_correct] 所蕴含的安全意义：由于 [t] 在机密变量上可以与
    [s] 任意不同，即便在完全没有机密信息的状态上运行，切片依然能计算出正确的
    公开输出。这正是程序划分之所以有意义的根本原因：公开部分可以运行在从未接收
    机密信息的主机上。具体而言，我们可以用 [Noninterference] 中的
    [split_state] 将所有机密变量清零；正如我们在那一章的 [pub_equiv_split_state]
    中所证，该操作保持公开等价性。 *)

(** **** 练习： 1 star，标准，可选 (pub_slice_fwd_correct_split)

    通过实例化 [pub_slice_fwd_correct]，证明当切片在机密变量已清零的状态上
    运行时，它依然能计算出与原程序相同的公开输出： *)

Corollary pub_slice_fwd_correct_split : forall L c s s',
  L ;; public |-ni- c ->
  s =[ c ]=> s' ->
  exists t',
    split_state s L public =[ pub_slice L c ]=> t' /\
    pub_equiv L s' t'.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** [pub_slice_fwd_correct] 中的 [ni_well_typed] 假设不可省去，甚至不能弱化为
    语义非干扰性。回顾本章开头的 [secure_com2]，它满足非干扰性（见
    [noninterference_secure_com2]），但不满足 [ni_well_typed]，因为它在机密
    守卫下对公开变量 [X] 赋了值： *)

Print secure_com2.
(* = <{ if Y = 0 then X := Y else X := 0 end }> *)

(** 它的公开切片会丢弃整个带有机密守卫的条件语句： *)

Lemma pub_slice_secure_com2 :
  pub_slice LXP secure_com2 = <{ skip }>.
Proof. reflexivity. Qed.

(** 然而该切片并不正确：[secure_com2] 总是以 [X = 0] 结束（我们在
    [secure_com2_leaves_X_eq_0] 中证明了这一点），而切片 [skip] 保持 [X] 不变，
    因此从满足 [X = 1] 的状态出发，两者的最终状态并不公开等价： *)

Lemma pub_slice_secure_com2_incorrect :
  ~ (forall s s' t',
       s =[ secure_com2 ]=> s' ->
       s =[ pub_slice LXP secure_com2 ]=> t' ->
       pub_equiv LXP s' t').
Proof.
  intros H.
  assert (Hc : (X !-> 1) =[ secure_com2 ]=> (X !-> 0; X !-> 1)).
  { apply E_IfTrue; [reflexivity |]. apply E_Asgn. reflexivity. }
  assert (Hs : (X !-> 1) =[ pub_slice LXP secure_com2 ]=> (X !-> 1)).
  { rewrite pub_slice_secure_com2. constructor. }
  specialize (H _ _ _ Hc Hs X Logic.eq_refl).
  discriminate H.
Qed.

(** 有趣的是，问题并不出在安全性上：[secure_com2] 满足非干扰性，而且由于没有
    循环，它甚至可以视为状态上的函数，在 [Noninterference] 的意义下是语义
    可拆分的。问题实际上出在简单的【语法】切片上：它无法看出两个分支碰巧计算了
    相同的公开结果；能够发现这一点的划分机制只需直接用 [X := 0] 作为公开部分，
    就能在不提及任何机密的情况下计算出正确的公开输出。不过，识别这类语义巧合
    超出了语法变换的能力范围，因此 [pub_slice] 的正确性必须依赖类型系统，由后者
    保守地拒绝这类程序。 *)

(** 我们也可以由两部分重新拼装出原程序的行为：将切片最终状态中的公开变量与原运行
    最终状态中的机密变量合并，便能精确还原原程序的最终状态。这使程序划分不仅安全，
    而且实用。这正是 [noninterferent_splittable] 中等式
    [f pi si = (pf pi, sf pi si)] 的程序级对应物：最终状态分解为公开部分与
    机密部分，前者由切片仅凭公开输入算出（切片可从任意在公开变量上与 [s] 一致的
    状态 [t] 出发运行，例如在机密变量存有任意无关值的不受信任主机上），后者则
    取自原运行。下面的证明还利用了 Imp 求值的确定性，将给定的切片运行与
    [pub_slice_fwd_correct] 构造出的运行联系起来。 *)

Corollary pub_slice_merge : forall L c s s' t t',
  L ;; public |-ni- c ->
  s =[ c ]=> s' ->
  pub_equiv L s t ->
  t =[ pub_slice L c ]=> t' ->
  merge_states t' s' L = s'.
Proof.
  intros L c s s' t t' Hwt Hev Hpe Hevp.
  destruct (pub_slice_fwd_correct L c s s' t Hwt Hev Hpe)
    as [t'' [Hevp' Hq]].
  assert (t' = t''). { eapply ceval_deterministic; eauto. }
  subst t'.
  apply merge_state_pub_equiv. apply pub_equiv_sym. assumption.
Qed.

(** 将 [t] 实例化为机密变量清零后的状态，正好得到 [Noninterference] 中
    [sme_com] 的做法：将一份代码运行在机密清零的状态上并保留其公开结果，将另一份
    代码运行在完整状态上并保留其机密结果，再将两者合并。唯一区别在于此处第一份
    运行的是公开切片而非整个程序。下方推论对应 SME 透明性结果
    [somewhat_transparent_sme_com] 证明中的关键一步：合并结果精确还原了原最终状态： *)

Corollary pub_slice_split_merge : forall L c s ss ps,
  L ;; public |-ni- c ->
  s =[ c ]=> ss ->
  split_state s L public =[ pub_slice L c ]=> ps ->
  merge_states ps ss L = ss.
Proof.
  intros L c s ss ps Hwt Hev Hevp.
  assert (Hpe : pub_equiv L s (split_state s L public)).
  { apply pub_equiv_sym. apply pub_equiv_split_state. }
  apply (pub_slice_merge L c s ss (split_state s L public) ps
           Hwt Hev Hpe Hevp).
Qed.

(** 更进一步，我们可以仿照 [Noninterference] 中 [sme_com] 的风格，
    将划分执行封装为初始状态与最终状态之间的关系： *)

Print sme_com. (* [[
= fun L c s s' => exists ps ss, split_state s L public =[ c ]=> ps /\
    s =[ c ]=> ss /\
    merge_states ps ss L = s'. ]]
*)

Definition partition_com (L:label_map) (c:com) (s s':state) : Prop :=
  exists ps ss, split_state s L public =[ pub_slice L c ]=> ps /\
    s =[ c ]=> ss /\
    merge_states ps ss L = s'.

From Stdlib Require Import FunctionalExtensionality.

(** **** 练习： 2 stars，标准，可选 (noninterferent_com_partition)

    作为一种【强制执行机制|Enforcement Mechanism】，安全性应当对所有程序成立，
    而不仅限于良型程序。事实确乎如此：对【任意】程序 [c]（即便是不安全的程序），
    [partition_com L] 都是一个满足非干扰性的求值关系。直观上，公开输出由切片在
    机密清零的状态上计算得出，因此任意两个公开等价的初始状态必然产生完全相同的
    公开输出。请仿照 [Noninterference] 中 [noninterferent_com_sme] 的证明
    来证明此定理： *)

Theorem noninterferent_com_partition : forall L c,
  noninterferent_com_R (partition_com L) L c.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 对于满足 [ni_well_typed] 的程序，划分执行是一种【完全透明|Fully Transparent】
    的强制执行机制：它与原程序具有完全相同的行为。直观上，一次划分执行无非是原程序
    的一次运行加上切片的一次运行，而我们前面的结果已经将两者关联起来。在从左到右
    的方向上，每当原程序终止时，[pub_slice_fwd_correct_split] 保证了切片也存在
    对应运行；在从右到左的方向上，[pub_slice_split_merge] 表明合并结果恰好落回
    原运行的最终状态。相比之下，对于 SME，非干扰程序仅满足从右到左的方向
    （[somewhat_transparent_sme_com]）；从左到右的方向需要 TSNI
    （[tsni_transparent_sme_com]），因为 SME 的公开副本运行的是整个程序，即便
    原运行正常终止，它在机密清零的状态上也可能发散（例如 [termination_leak] 在
    [Y <> 0] 时便是如此）。切片虽然也可能发散，但只会在受公开条件控制的循环中发散，
    而这类循环在清零状态上的行为与原运行完全一致。 *)

Theorem transparent_partition_com : forall L c,
  L ;; public |-ni- c ->
  forall s s', s =[ c ]=> s' <-> partition_com L c s s'.
Proof.
  intros L c Hwt s s'. unfold partition_com. split.
  - intros Hev.
    destruct (pub_slice_fwd_correct_split L c s s' Hwt Hev)
      as [ps [Hp Hpe]].
    exists ps. exists s'. split.
    + assumption.
    + split.
      * assumption.
      * apply merge_state_pub_equiv. apply pub_equiv_sym.
        assumption.
  - intros [ps [ss [Hp [Hs Hm]]]]. subst s'.
    rewrite (pub_slice_split_merge L c s ss ps Hwt Hs Hp).
    assumption.
Qed.

(** 由于划分执行与原程序具有完全相同的行为，它自然也继承了原程序的安全性。例如，
    对于满足 [ts_well_typed] 的程序，普通执行满足 TSNI（[ts_well_typed_tsni]），
    因此划分执行也免费满足 TSNI。（但对其他所有程序而言，[partition_com] 仍然
    不强制保证 TSNI：只有在原程序终止时才存在划分执行，而对不安全程序来说，终止性
    可能依赖于机密信息。） *)

Corollary tsni_com_partition : forall L c,
  L ;; public |-ts- c ->
  tsni_com_R (partition_com L) L c.
Proof.
  intros L c Hwt.
  assert (Hni : L ;; public |-ni- c).
  { apply ts_well_typed_ni_well_typed. assumption. }
  unfold tsni_com_R. intros s1 s2 s1' Hp1 Heq.
  apply transparent_partition_com in Hp1; try assumption.
  destruct (ts_well_typed_tsni L c Hwt s1 s2 s1' Hp1 Heq)
    as [s2' [Hev2 Heq']].
  exists s2'. split.
  - apply transparent_partition_com; assumption.
  - assumption.
Qed.

(** 到目前为止，切片只有在原程序陪伴下才可信赖：一次 [partition_com] 执行总是
    伴随着原程序的一次运行，而且我们此前的所有结论都把原程序的运行当作前提条件
    （即便是 [tsni_com_partition]，其中的 [ts_well_typed] 假设也只是为了保证
    原程序本身满足 TSNI）。那么切片能否独当一面呢？也就是说，我们能否【仅】根据
    切片的一次运行，推断出原程序的行为，从而使切片从划分执行中的一个正确【组件】，
    变为原程序在公开侧的正确【替代品】？为此我们需要 [pub_slice_fwd_correct] 的
    逆命题：从切片的一次运行重构出原程序的一次匹配运行。

    与前向方向类似，这一重构同样需要定型假设；但此前足以支撑所有正确性与透明性
    结果的 [ni_well_typed] 在此处不够强。症结恰恰在于刚才促成透明性的那条性质。
    方才我们依赖的是「只要原程序终止，切片就会终止」；但这一蕴含仅单向成立：由于
    切片丢弃了包含循环的机密守卫代码，在原程序不终止时切片仍可能终止。例如，前文
    看到 [termination_leak] 的切片仅仅是 [skip]，它总是终止，而
    [termination_leak] 本身在 [Y = 0] 时会无限循环。与本章大多数结果一样，前向
    编译器正确性因此是终止不敏感的。

    对于满足 [ts_well_typed] 的程序，情况则大为改观：机密守卫下的循环被禁止，
    且机密守卫下的代码必定终止（我们已在 [ts_secret_run_terminating] 中证明）。
    这使我们能够从切片的任意终止运行重构出原程序的一次运行。为证明这一结论，
    我们先给出三条针对 [ts_well_typed] 的简单反演引理： *)

Lemma ts_asgn_inv : forall L pc x a,
  L ;; pc |-ts- <{ x := a }> ->
  can_flow (join pc (label_of_aexp L a)) (L x) = true.
Proof.
  intros L pc x a H.
  inversion H as [ pc0 | pc0 X0 a0 la Ha Hf | pc0 ca cb Hca Hcb
    | pc0 b0 l ca cb Hb Hca Hcb | b0 ca Hb Hca ]; subst.
  erewrite <- label_of_aexp_unique; eassumption.
Qed.

Lemma ts_if_inv : forall L pc b c1 c2,
  L ;; pc |-ts- <{ if b then c1 else c2 end }> ->
  L ;; join pc (label_of_bexp L b) |-ts- c1 /\
  L ;; join pc (label_of_bexp L b) |-ts- c2.
Proof.
  intros L pc b c1 c2 H.
  inversion H as [ pc0 | pc0 X0 a0 la Ha Hf | pc0 ca cb Hca Hcb
    | pc0 b0 l ca cb Hb Hca Hcb | b0 ca Hb Hca ]; subst.
  apply label_of_bexp_unique in Hb. subst. auto.
Qed.

Lemma ts_while_inv : forall L pc b c1,
  L ;; pc |-ts- <{ while b do c1 end }> ->
  label_of_bexp L b = public /\ L ;; public |-ts- c1.
Proof.
  intros L pc b c1 H.
  inversion H as [ pc0 | pc0 X0 a0 la Ha Hf | pc0 ca cb Hca Hcb
    | pc0 b0 l ca cb Hb Hca Hcb | b0 ca Hb Hca ]; subst.
  apply label_of_bexp_unique in Hb.
  split; [symmetry; assumption | assumption].
Qed.

(** 下面的定理为满足 [ts_well_typed] 的程序给出了所承诺的逆命题：从切片在某个
    与 [s] 公开等价的状态 [t] 上出发的任意终止运行，我们都能重构出原程序从 [s]
    出发的一次运行，其最终状态与切片的最终状态公开等价。用编译器的术语来说，这是
    一条【后向编译器正确性|Backward Compiler Correctness】结果：编译后程序的
    每一次运行都对应原程序的一次运行。在 [SpecCT] 一章中，我们还将为另一项
    与安全相关的程序变换证明一条后向编译器正确性定理。本证明通过对切片的求值导出式
    做归纳，逐步重建原程序的对应运行： *)

Theorem pub_slice_bwd_correct : forall L c s t t',
  L ;; public |-ts- c ->
  t =[ pub_slice L c ]=> t' ->
  pub_equiv L s t ->
  exists s', s =[ c ]=> s' /\ pub_equiv L s' t'.
Proof.
  intros L c s t t' Hwt0 Heval.
  remember (pub_slice L c) as cw eqn:Hc0.
  generalize dependent s.
  generalize dependent Hwt0. generalize dependent c.
  induction Heval
    as [ t | t a n x Hae
       | cw1 cw2 t t1 t2 Hev1 IH1 Hev2 IH2
       | t t' b cw1 cw2 Hbv Hev IH
       | t t' b cw1 cw2 Hbv Hev IH
       | b t cw1 Hbv
       | t t1 t2 b cw1 Hbv Hev1 IH1 Hev2 IH2 ];
    intros c Hc Hwt s Hs;
    destruct c as [| X A | C1 C2 | B C1 C2 | B C1];
    simpl in Hc; try discriminate;
    try (destruct (can_flow (L X) public); discriminate);
    try (destruct (can_flow (label_of_bexp L B) public); discriminate).
  - (* E_Skip / skip *)
    exists s. split; [constructor | assumption].
  - (* E_Skip / 被丢弃的赋值 *)
    destruct (can_flow (L X) public) eqn:HX; [discriminate |].
    exists (X !-> aeval s A; s). split.
    + apply E_Asgn. reflexivity.
    + apply pub_equiv_update_secret_l; [assumption |].
      destruct (L X); [discriminate | reflexivity].
  - (* E_Skip / 被丢弃的 if（机密守卫） *)
    destruct (can_flow (label_of_bexp L B) public) eqn:Hg;
      [discriminate |].
    apply ts_if_inv in Hwt. destruct Hwt as [HcA HcB].
    destruct (label_of_bexp L B) eqn:Hlab; [discriminate |].
    simpl in HcA, HcB.
    destruct (beval s B) eqn:Hbv.
    + destruct (ts_secret_run_terminating L C1 s HcA)
        as [s' Hrun].
      exists s'. split; [apply E_IfTrue; assumption |].
      assert (Hconf : pub_equiv L s s').
      { eapply secret_run; [| eassumption].
        apply ts_well_typed_ni_well_typed. exact HcA. }
      eapply pub_equiv_trans;
        [apply pub_equiv_sym; eassumption | assumption].
    + destruct (ts_secret_run_terminating L C2 s HcB)
        as [s' Hrun].
      exists s'. split; [apply E_IfFalse; assumption |].
      assert (Hconf : pub_equiv L s s').
      { eapply secret_run; [| eassumption].
        apply ts_well_typed_ni_well_typed. exact HcB. }
      eapply pub_equiv_trans;
        [apply pub_equiv_sym; eassumption | assumption].
  - (* E_Skip / 被丢弃的 while：对 [ts_well_typed] 而言不可能出现 *)
    destruct (can_flow (label_of_bexp L B) public) eqn:Hg;
      [discriminate |].
    apply ts_while_inv in Hwt. destruct Hwt as [Hlab _].
    rewrite Hlab in Hg. discriminate.
  - (* E_Asgn / 保留的赋值 *)
    destruct (can_flow (L X) public) eqn:HX; [| discriminate].
    inversion Hc; subst; clear Hc.
    apply ts_asgn_inv in Hwt. simpl in Hwt.
    apply can_flow_public in HX. rewrite HX in Hwt.
    apply can_flow_public in Hwt.
    assert (Ha : L |-a- A \in public).
    { rewrite <- Hwt. apply label_of_aexp_sound. }
    exists (X !-> aeval s A; s). split.
    + apply E_Asgn. reflexivity.
    + rewrite (noninterferent_aexp Hs Ha).
      apply pub_equiv_update_same. assumption.
  - (* E_Seq *)
    inversion Hc; subst; clear Hc.
    inversion Hwt; subst.
    edestruct IH1 as [s1 [R1 Q1]]; eauto.
    edestruct IH2 as [s2 [R2 Q2]]; eauto.
    exists s2. split; [eapply E_Seq; eauto | assumption].
  - (* E_IfTrue / 保留的 if *)
    destruct (can_flow (label_of_bexp L B) public) eqn:Hg;
      [| discriminate].
    inversion Hc; subst; clear Hc.
    apply ts_if_inv in Hwt. destruct Hwt as [HcA HcB].
    apply can_flow_public in Hg. rewrite Hg in HcA, HcB.
    simpl in HcA, HcB.
    assert (Hb : L |-b- B \in public).
    { rewrite <- Hg. apply label_of_bexp_sound. }
    edestruct IH as [s' [R Q]]; eauto.
    exists s'. split; [| assumption].
    apply E_IfTrue; [| assumption].
    rewrite (noninterferent_bexp Hs Hb). assumption.
  - (* E_IfFalse / 保留的 if *)
    destruct (can_flow (label_of_bexp L B) public) eqn:Hg;
      [| discriminate].
    inversion Hc; subst; clear Hc.
    apply ts_if_inv in Hwt. destruct Hwt as [HcA HcB].
    apply can_flow_public in Hg. rewrite Hg in HcA, HcB.
    simpl in HcA, HcB.
    assert (Hb : L |-b- B \in public).
    { rewrite <- Hg. apply label_of_bexp_sound. }
    edestruct IH as [s' [R Q]]; eauto.
    exists s'. split; [| assumption].
    apply E_IfFalse; [| assumption].
    rewrite (noninterferent_bexp Hs Hb). assumption.
  - (* E_WhileFalse / 保留的 while *)
    destruct (can_flow (label_of_bexp L B) public) eqn:Hg;
      [| discriminate].
    inversion Hc; subst; clear Hc.
    apply ts_while_inv in Hwt. destruct Hwt as [Hlab HcB].
    assert (Hb : L |-b- B \in public).
    { rewrite <- Hlab. apply label_of_bexp_sound. }
    exists s. split; [| assumption].
    apply E_WhileFalse.
    rewrite (noninterferent_bexp Hs Hb). assumption.
  - (* E_WhileTrue / 保留的 while *)
    destruct (can_flow (label_of_bexp L B) public) eqn:Hg;
      [| discriminate].
    inversion Hc; subst; clear Hc.
    pose proof Hwt as Hwt0.
    apply ts_while_inv in Hwt0. destruct Hwt0 as [Hlab HcB].
    assert (Hb : L |-b- B \in public).
    { rewrite <- Hlab. apply label_of_bexp_sound. }
    edestruct IH1 as [s1 [R1 Q1]]; eauto.
    edestruct (IH2 <{ while B do C1 end }>)
      as [s2 [R2 Q2]]; eauto.
    + simpl. rewrite Hg. reflexivity.
    + exists s2. split; [| assumption].
      eapply E_WhileTrue; [| eassumption | eassumption].
      rewrite (noninterferent_bexp Hs Hb). assumption.
Qed.

(** 将 [pub_slice_fwd_correct] 与其逆命题 [pub_slice_bwd_correct] 合在一起，
    便得到一条关联 [ts_well_typed] 程序与其公开切片的 TSNI 风格保证（风格与
    [Noninterference] 中的 TSNI 定义一致）：一方的每次终止运行都对应另一方
    的一次运行，且两者的最终状态公开等价： *)

Corollary pub_slice_tsni : forall L c s t,
  L ;; public |-ts- c ->
  pub_equiv L s t ->
  (forall s', s =[ c ]=> s' ->
     exists t', t =[ pub_slice L c ]=> t' /\ pub_equiv L s' t') /\
  (forall t', t =[ pub_slice L c ]=> t' ->
     exists s', s =[ c ]=> s' /\ pub_equiv L s' t').
Proof.
  intros L c s t Hwt Hpe. split.
  - intros s' Hev.
    apply (pub_slice_fwd_correct L c s s' t
      (ts_well_typed_ni_well_typed _ _ _ Hwt) Hev Hpe).
  - intros t' Hevp.
    apply (pub_slice_bwd_correct L c s t t' Hwt Hevp Hpe).
Qed.

(** **** 练习： 2 stars，标准，可选 (pub_slice_equiterminating)

    特别地，若忽略最终状态，满足 [ts_well_typed] 的程序与其公开切片在完全相同
    的公开输入上终止。请通过对上方推论 [pub_slice_tsni] 进行投影来推导此结论： *)

Corollary pub_slice_equiterminating : forall L c s t,
  L ;; public |-ts- c ->
  pub_equiv L s t ->
  ((exists s', s =[ c ]=> s') <->
   (exists t', t =[ pub_slice L c ]=> t')).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 小结一下，本节的结果共同勾勒出如下脉络：

    - 对【所有】程序（即便是不安全的程序），划分执行都满足非干扰性
      （[noninterferent_com_partition]）：这使程序划分成为一种强制执行机制。

    - 对满足 [ni_well_typed] 的程序，切片是一个正确的【组件】：如 [partition_com]
      那样将它与原程序并排运行不会改变任何行为（[transparent_partition_com]），
      因此划分执行也继承了原程序的所有安全保证，例如对 [ts_well_typed] 程序
      满足 TSNI（[tsni_com_partition]）。

    - 对满足 [ts_well_typed] 的程序，切片更是原程序在公开侧的正确【替代品】：
      它以相同的终止行为计算出相同的公开输出（[pub_slice_tsni]），因此完全可以
      独立运行以获取公开输出。 *)

(* ################################################################# *)
(** * 控制流安全性 *)

(** 尤其对于密码学代码，人们还担忧【侧信道|Side Channel】攻击，例如通过程序的
    执行时间泄漏机密信息。执行不同的指令序列往往会导致不同的执行时间。此外，
    大多数处理器都带有指令缓存，使得执行已缓存指令比未缓存指令更快。为了防范这类
    时间攻击，密码学代码通常在编写时完全避免基于机密信息进行分支。

    为了在高层形式化这一要求，我们引入一种称为【控制流安全性|Control Flow Security】
    （CF 安全性，有时也称 PC 安全性 [Molnar et al 2005] (in Bib.v)）的安全概念，
    它假定程序的分支决定对攻击者可见。更精确地说，我们对 [Imp] 的操作语义进行插桩，
    以同步记录程序的控制流决定。 *)

Definition branches := list bool.

(* ================================================================= *)
(** ** 带分支记录的插桩语义

                     ---------------------                       (CFE_Skip)
                     st =[ skip ]=> st, []

                       aeval st a = n
               -----------------------------------               (CFE_Asgn)
               st =[ x := a ]=> (x !-> n ; st), []

      st  =[ c1 ]=> st', bs1   st' =[ c2 ]=> st'', bs2
      ------------------------------------------------            (CFE_Seq)
               st =[ c1;c2 ]=> st'', (bs1++bs2)

            beval st b = true     st =[ c1 ]=> st', bs1
        -------------------------------------------------      (CFE_IfTrue)
        st =[ if b then c1 else c2 end ]=> st', true::bs1

            beval st b = false    st =[ c2 ]=> st', bs2
       --------------------------------------------------     (CFE_IfFalse)
       st =[ if b then c1 else c2 end ]=> st', false::bs2

 st =[ if b then (c; while b do c end) else skip end ]=> st', bs
 -------------------------------------------------------------  (CFE_While)
           st =[ while b do c end ]=> st', bs
*)

Reserved Notation
         "st '=[' c ']=>' st' , bs"
         (at level 40, c custom com at level 99,
          st constr, st' constr at next level).

Inductive cf_ceval : com -> state -> state -> branches -> Prop :=
  | CFE_Skip : forall st,
      st =[ skip ]=> st, []
  | CFE_Asgn  : forall st a n x,
      aeval st a = n ->
      st =[ x := a ]=> (x !-> n ; st), []
  | CFE_Seq : forall c1 c2 st st' st'' bs1 bs2,
      st  =[ c1 ]=> st', bs1  ->
      st' =[ c2 ]=> st'', bs2 ->
      st  =[ c1 ; c2 ]=> st'', (bs1++bs2)
  | CFE_IfTrue : forall st st' b c1 c2 bs1,
      beval st b = true ->
      st =[ c1 ]=> st', bs1 ->
      st =[ if b then c1 else c2 end]=> st', (true::bs1)
  | CFE_IfFalse : forall st st' b c1 c2 bs1,
      beval st b = false ->
      st =[ c2 ]=> st', bs1 ->
      st =[ if b then c1 else c2 end]=> st', (false::bs1)
  | CFE_While : forall b st st' os c,
      (* 巧妙技巧：将 while 归约为 if 加 while 求值 *)
      st =[ if b then c; while b do c end else skip end ]=> st', os ->
      st =[ while b do c end ]=> st', os

  where "st =[ c ]=> st' , bs" := (cf_ceval c st st' bs).

Lemma cf_ceval_ceval : forall c st st' bs,
  st =[ c ]=> st', bs ->
  st =[ c ]=> st'.
Proof.
  intros c st st' bs H. induction H; try (econstructor; eassumption).
  - (* 需要为 while 技巧提供合理性证明 *)
    inversion IHcf_ceval.
    + inversion H6. subst. eapply E_WhileTrue; eauto.
    + subst. invert H6. eapply E_WhileFalse; eauto.
Qed.

(* ================================================================= *)
(** ** 控制流安全性定义 *)

(** 借助上述插桩语义，我们定义控制流（CF）安全性： *)

Definition cf_secure L c := forall s1 s2 s1' s2' bs1 bs2,
  pub_equiv L s1 s2 ->
  s1 =[ c ]=> s1', bs1 ->
  s2 =[ c ]=> s2', bs2 ->
  bs1 = bs2.

(** 控制流安全性与非干扰性大体正交：它并不关联最终状态，而是要求程序的分支决定
    独立于机密信息。 *)

(* ================================================================= *)
(** ** 控制流安全性证明 *)

(** 我们严格版本的 [cf_well_typed] 关系同时强制保证非干扰性（正如我们在本章开头
    所证）与控制流安全性，如下所示： *)

Theorem cf_well_typed_cf_secure : forall L c,
  L |-cf- c ->
  cf_secure L c.
Proof.
  intros L c Hwt s1 s2 s1' s2' bs1 bs2 Heq Heval1 Heval2.
  generalize dependent s2'. generalize dependent s2.
  generalize dependent bs2.
  induction Heval1; intros bs2' s2 Heq s2' Heval2;
    inversion Heval2; inversion Hwt; subst.
  - reflexivity.
  - reflexivity.
  - destruct (IHHeval1_1 H8 bs0 s2 Heq st'0 H1).
    (* 顺序组合情况的证明确实依赖非干扰性 *)
    assert (Heq': pub_equiv L st' st'0).
    { eapply cf_ceval_ceval in Heval1_1.
      eapply cf_ceval_ceval in H1.
      eapply cf_well_typed_noninterferent with (c:=c1); eauto. }
    erewrite IHHeval1_2; eauto.
  - f_equal. eapply IHHeval1; try eassumption.
  - rewrite (noninterferent_bexp Heq H11) in H.
    rewrite H in H6. discriminate H6.
  - rewrite (noninterferent_bexp Heq H11) in H.
    rewrite H in H6. discriminate H6.
  - f_equal. eapply IHHeval1; eassumption.
  - eapply IHHeval1; try eassumption. repeat constructor; eassumption.
Qed.

(** 与前文的等终止性证明类似，该证明依赖于「定型蕴含非干扰性」，否则顺序组合情况
    下的归纳无法推进（间接也影响 while 情况，因为在插桩语义中，while 会求值为
    一次循环展开与剩余循环的顺序组合）。 *)

(** 最后值得一提的是，控制流安全性构成了我们在 [SpecCT] 一章中定义
    【密码学常量时间|Cryptographic Constant-Time】的基础。 *)

(** 下图总结了本章介绍的各个类型系统、它们之间的强弱关系以及它们所强制保证的
    语义安全概念。位于最顶层、强度更高的是密码学常量时间，我们将在下一章
    [SpecCT] 中学习它。

       typing               |          semantic security
                            |        state         observations
   -------------------------+--------------------------------------
                            |
    cct_well_typed  --------|-------------------->  cct_secure
        :                   |                           :
        v                   |                           v
    cf_well_typed  ---------|-------------------->  cf_secure
        |                   |
        v                   |
    ts_well_typed  ---------|------>   tsni
        |                   |           |
        v                   |           v
    ni_well_typed  ---------|------>  noninterferent
*)

(** **** 练习： 4 stars，标准 (cf_well_typed_ts_cf_secure) *)

(** 我们也可以定义一种更强的、终止敏感版本的控制流安全性： *)

Definition ts_cf_secure L c := forall s1 s2 s1' bs1,
  pub_equiv L s1 s2 ->
  s1 =[ c ]=> s1', bs1 ->
  exists s2', s2 =[ c ]=> s2', bs1.

(** 在本练习中，你需要证明 [cf_well_typed] 也蕴含 [ts_cf_secure]。
    若充分利用上方规则 [CFE_While] 将 while 求值归约为顺序组合与 [if-then-else]
    的手法，while 情况其实会相当容易。 *)

Theorem cf_well_typed_ts_cf_secure : forall L c,
  L |-cf- c ->
  ts_cf_secure L c.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 练习：添加公开输出 *)

Module OUTPUT.

(** **** 练习： 5 stars，标准 (public_outputs) *)

(** 截至目前我们所考虑的简单指令式语言 Imp 并没有输出操作。然而在实践中，
    程序通常需要产生公开可观察的输出。在本练习中，我们为语言扩展一条输出命令，
    并为这类程序引入一项额外的安全性质。 *)

Definition outputs := list nat.

Inductive com : Type :=
  | Skip
  | Asgn (x : string) (a : aexp)
  | Seq (c1 c2 : com)
  | If (b : bexp) (c1 c2 : com)
  | While (b : bexp) (c : com)
  | Output (a: aexp). (* <-- 新增 *)

Open Scope com_scope.

Notation "'skip'"  :=
  Skip (in custom com at level 0) : com_scope.
Notation "x := y"  :=
  (Asgn x y)
    (in custom com at level 0, x constr at level 0,
      y custom com at level 85, no associativity) : com_scope.
Notation "x ; y" :=
  (Seq x y)
    (in custom com at level 90, right associativity) : com_scope.
Notation "'if' x 'then' y 'else' z 'end'" :=
  (If x y z)
    (in custom com at level 89, x custom com at level 99,
     y at level 99, z at level 99) : com_scope.
Notation "'while' x 'do' y 'end'" :=
  (While x y)
    (in custom com at level 89, x custom com at level 99,
     y at level 99) : com_scope.

Notation "'output' x" :=
  (Output x)
    (in custom com at level 89, x at level 99) : com_scope.

Check <{ skip }>.
Check <{ output 42 }>.

Reserved Notation
         "st '=[' c ']=>' st' , os"
         (at level 40, c custom com at level 99,
          st constr, st' constr at next level).

(** 我们修改命令求值以显式追踪输出。不再使用先前的求值关系 [st =[ c ]=> st']，
    而是采用下方的关系 [st =[ c ]=> st', os]，其中 [os] 表示求值过程中产生的
    输出序列。 *)

Inductive oceval : com -> state -> state -> outputs -> Prop :=
  | OE_Skip : forall st,
      st =[ skip ]=> st, []
  | OE_Asgn  : forall st a n x,
      aeval st a = n ->
      st =[ x := a ]=> (x !-> n ; st), []
  | OE_Seq : forall c1 c2 st st' st'' os1 os2,
      st  =[ c1 ]=> st', os1  ->
      st' =[ c2 ]=> st'', os2 ->
      st  =[ c1 ; c2 ]=> st'', (os1++os2)
  | OE_If : forall st st' b c1 c2 os,
      (* 技巧：用一条规则同时覆盖两个 if 分支 *)
      let c := if (beval st b) then c1 else c2 in
      st =[ c ]=> st', os ->
      st =[ if b then c1 else c2 end]=> st', os
  | OE_While : forall b st st' os c,
      (* 技巧：将 while 归约为 if 加 while 求值 *)
      st =[ if b then c; while b do c end else skip end ]=> st', os ->
      st =[ while b do c end ]=> st', os
  | OE_Output : forall st a n, (* <-- 新增 *)
      aeval st a = n ->
      st =[ output a ]=> st, [n]
  where "st =[ c ]=> st' , os" := (oceval c st st' os).

(** 原先仅比较最终状态的非干扰性定义，无法保证公开可观察输出的安全性。

    尽管下面的 [output_insecure_com1] 和 [output_insecure_com2] 明显通过输出
    泄漏了机密信息，它们依然满足非干扰性。 *)

Definition noninterferent L c := forall s1 s2 s1' os1 s2' os2,
  pub_equiv L s1 s2 ->
  s1 =[ c ]=> s1', os1 ->
  s2 =[ c ]=> s2', os2 ->
  pub_equiv L s1' s2'.

Definition output_insecure_com1 : com :=
  <{ output Y }>.

Lemma noninterferent_output_insecure_com1 :
  noninterferent LXP output_insecure_com1.
Proof.
  unfold noninterferent. intros.
  invert H0. invert H1. auto.
Qed.

Definition output_insecure_com2 : com :=
  <{ if Y=0 then (output 1) else skip end }>.

Lemma noninterferent_output_insecure_com2 :
  noninterferent LXP output_insecure_com2.
Proof.
  unfold noninterferent. intros.
  invert H0. invert H1. simpl in *.
  destruct (s1 Y), (s2 Y);
  simpl in *; subst c c0; invert H8; invert H7; auto.
Qed.

(** 受控制流安全性启发，我们定义一项【输出安全性|Output Security】性质。
    它不像非干扰性那样关联最终状态，而是要求程序的输出独立于机密信息。 *)

Definition output_secure L c := forall s1 s2 s1' os1 s2' os2,
  pub_equiv L s1 s2 ->
  s1 =[ c ]=> s1', os1 ->
  s2 =[ c ]=> s2', os2 ->
  os1 = os2.

(** 该性质禁止输出依赖于机密信息的程序： *)

Lemma output_insecure_output_insecure_com1 :
  ~ output_secure LXP output_insecure_com1.
Proof.
  unfold output_secure, output_insecure_com1.
  intro Hc.

  set (s1 := Y !-> 0).
  set (s2 := Y !-> 1).

  specialize (Hc s1 s2).

  assert (PEQUIV: pub_equiv LXP s1 s2).
  { clear Hc. intros x H. apply LXP_public in H. subst. reflexivity. }

  specialize (Hc s1 [0] s2 [1] PEQUIV). subst s1 s2.

  assert (Hcontra: [0] = [1]).
  { eapply Hc; econstructor; simpl; auto. }

  discriminate Hcontra.
Qed.

Lemma output_insecure_output_insecure_com2 :
  ~ output_secure LXP output_insecure_com2.
Proof.
  unfold output_secure, output_insecure_com2.
  intro Hc.

  set (s1 := Y !-> 0).
  set (s2 := Y !-> 1).

  specialize (Hc s1 s2).

  assert (PEQUIV: pub_equiv LXP s1 s2).
  { clear Hc. intros x H. apply LXP_public in H. subst. reflexivity. }

  specialize (Hc s1 [1] s2 [] PEQUIV). subst s1 s2.

  assert (Hcontra: [1] = []).
  { eapply Hc.
    - repeat econstructor; simpl; auto.
    - eapply OE_If; simpl; auto. econstructor. }

  discriminate Hcontra.
Qed.

(** 在接下来的任务中，你将定义一个同时强制保证非干扰性与输出安全性的类型系统。
    随后，你需要编写对应的类型检查器，并证明它相对于该类型系统是可靠且完备的。
    最后，证明你的类型系统同时蕴含非干扰性与输出安全性。

    即使无法证明全部内容，每一个标有 [Admitted] 的引理和定理都会计入部分得分。 *)

Reserved Notation "L ';;' pc '|-ni-' c" (at level 40).

Inductive oni_well_typed (L:label_map) : label -> com -> Prop :=
  | ONIWT_Com : forall pc,
      L ;; pc |-ni- <{ skip }>
  | ONIWT_Asgn : forall pc X a la,
      L |-a- a \in la ->
      can_flow (join pc la) (L X) = true ->
      L ;; pc |-ni- <{ X := a }>
  | ONIWT_Seq : forall pc c1 c2,
      L ;; pc |-ni- c1 ->
      L ;; pc |-ni- c2 ->
      L ;; pc |-ni- <{ c1 ; c2 }>
  | ONIWT_If : forall pc b l c1 c2,
      L |-b- b \in l ->
      L ;; (join pc l) |-ni- c1 ->
      L ;; (join pc l) |-ni- c2 ->
      L ;; pc |-ni- <{ if b then c1 else c2 end }>
  | ONIWT_While : forall pc b l c1,
      L |-b- b \in l ->
      L ;; (join pc l) |-ni- c1 ->
      L ;; pc |-ni- <{ while b do c1 end }>
  (* 在这里填写 *)
      (* <--- 在此添加针对 output 的新定型规则 *)

where "L ';;' pc '|-ni-' c" := (oni_well_typed L pc c).

Fixpoint oni_type_checker (L:label_map) (pc:label) (c:com) : bool :=
  match c with
  | <{ skip }> => true
  | <{ X := a }> => can_flow (join pc (label_of_aexp L a)) (L X)
  | <{ c1 ; c2 }> => oni_type_checker L pc c1 && oni_type_checker L pc c2
  | <{ if b then c1 else c2 end }> =>
      oni_type_checker L (join pc (label_of_bexp L b)) c1 &&
      oni_type_checker L (join pc (label_of_bexp L b)) c2
  | <{ while b do c1 end }> =>
      oni_type_checker L (join pc (label_of_bexp L b)) c1
  (* 在这里填写 *)
   | _ => false (* <--- 在此添加针对 output 的新类型检查代码 *)
    end.

Lemma oni_type_checker_sound : forall L pc c,
  oni_type_checker L pc c = true ->
  L ;; pc |-ni- c.
Proof.
  intros L pc c. generalize dependent pc.
  induction c; intros pc H; simpl in *; try econstructor;
    try repeat rewrite andb_true_iff in *;
    try destruct H; try tauto;
    eauto using label_of_aexp_sound, label_of_bexp_sound.
  (* 在这里填写 *) Admitted.

Lemma oni_type_checker_complete : forall L pc c,
  oni_type_checker L pc c = false ->
  ~(L ;; pc |-ni- c).
Proof.
  intros L pc c H Hc. induction Hc; simpl in *;
    try rewrite andb_false_iff in *; try tauto; try congruence.
  - apply label_of_aexp_unique in H0.
    rewrite H0 in *. congruence.
  - destruct H; apply label_of_bexp_unique in H0; subst; eauto.
  - apply label_of_bexp_unique in H0. subst. auto.
  (* 在这里填写 *) Admitted.

Example not_ni_wt_output1 :
  ~(LXP ;; public |-ni- output_insecure_com1).
Proof.
  (* 在这里填写 *) Admitted.

Example not_ni_wt_output2 :
  ~(LXP ;; public |-ni- output_insecure_com2).
Proof.
  (* 在这里填写 *) Admitted.

(** 非干扰性的证明与 [ni_well_typed] 的证明结构相同： *)

Lemma secret_run : forall L c s s' os,
  L;; secret |-ni- c ->
  s =[ c ]=> s', os ->
  pub_equiv L s s'.
Proof.
  intros L c s s' os Hwt Heval. induction Heval; inversion Hwt;
    subst; eauto using pub_equiv_trans, pub_equiv_refl.
  - (* 赋值情况：阻止隐式流的关键所在 *)
    apply pub_equiv_update_secret_r.
    + apply pub_equiv_refl.
    + (* 类型系统禁止对公开变量赋值 *)
      rewrite join_secret_l in H4. apply can_flow_secret_l. apply H4.
  - simpl in *. destruct (beval st b); eapply IHHeval; eauto.
  - rewrite join_secret_l in H3.
    eapply IHHeval. econstructor; eauto; simpl; econstructor; eauto.
Qed.

Corollary different_code : forall L c1 c2 s1 s2 s1' s2' os1 os2,
  L;; secret |-ni- c1 ->
  L;; secret |-ni- c2 ->
  pub_equiv L s1 s2 ->
  s1 =[ c1 ]=> s1', os1 ->
  s2 =[ c2 ]=> s2', os2 ->
  pub_equiv L s1' s2'.
Proof.
  intros L c1 c2 s1 s2 s1' s2' os1 os2 Hwt1 Hwt2 Hequiv Heval1 Heval2.
  eapply secret_run in Hwt1; [| eassumption].
  eapply secret_run in Hwt2; [| eassumption].
  apply pub_equiv_sym in Hwt1.
  eapply pub_equiv_trans; try eassumption.
  eapply pub_equiv_trans; eassumption.
Qed.

Theorem oni_well_typed_noninterferent : forall L pc c,
  L;; pc |-ni- c ->
  noninterferent L c.
Proof.
  intros L pc c Hwt s1 s2 s1' os1 s2' os2 Heq Heval1 Heval2.
  generalize dependent s2'. generalize dependent os2.
  generalize dependent s2.
  generalize dependent pc.
  induction Heval1; intros pc Hwt s2 Heq os2' s2' Heval2;
    invert Heval2; auto.
  - (* Asgn *) invert Hwt.
    apply can_flow_true_iff in H3. destruct H3 as [Hla | Hx].
    + (* la = public：两侧为 x 赋以相同的值 *)
      apply join_public in Hla. destruct Hla as [_ Hla]. subst.
      rewrite (noninterferent_aexp Heq H2).
      apply pub_equiv_update_same. assumption.
    + (* L x = secret：所赋的值无关紧要 *)
      apply pub_equiv_update_secret; assumption.
  - (* Seq *) invert Hwt. eapply IHHeval1_2; try eassumption.
    eapply IHHeval1_1; eassumption.
  (* 我们对规则 OE_If 和 OE_While 的定义使得剩余情况不应太难
     （我们的参考证明在这些情况中共用了 15 行） *)
  (* 在这里填写 *) Admitted.

(** 为了证明 [output_secure]，你可以使用一条与 [different_code] 类似但针对输出的
    推论： *)

Lemma secret_run_no_output : forall L c s s' os,
  L;; secret |-ni- c ->
  s =[ c ]=> s', os ->
  os = [].
Proof.
  (* 在这里填写 *) Admitted.

Corollary different_code_no_output : forall L c1 c2 s1 s2 s1' s2' os1 os2,
  L;; secret |-ni- c1 ->
  L;; secret |-ni- c2 ->
  pub_equiv L s1 s2 ->
  s1 =[ c1 ]=> s1', os1 ->
  s2 =[ c2 ]=> s2', os2 ->
  os1 = os2.
Proof.
  intros L c1 c2 s1 s2 s1' s2' os1 os2 Hwt1 Hwt2 Hequiv Heval1 Heval2.
  eapply secret_run_no_output in Hwt1; [| eassumption].
  eapply secret_run_no_output in Hwt2; [| eassumption].
  subst. auto.
Qed.

Theorem oni_well_typed_output_secure : forall L pc c,
  L;; pc |-ni- c ->
  output_secure L c.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

End OUTPUT.

(* 2026-12-11 18:08 *)
