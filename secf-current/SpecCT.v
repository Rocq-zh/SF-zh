(** * SpecCT: 密码学常量时间与推测常量时间 *)


Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From Stdlib Require Import Strings.String.
From SECF Require Import Maps.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Arith.EqNat.
From Stdlib Require Import Arith.PeanoNat. Import Nat.
From Stdlib Require Import Lia.
From Stdlib Require Import List. Import ListNotations.
Set Default Goal Selector "!".
Ltac invert H := inversion H; subst; clear H.

(** 本章首先介绍【密码学常量时间|Cryptographic Constant-Time】（CCT）编程规范，
    我们将使用一个简单的【类型系统|Type System】来静态强制执行该规范。然而，仅靠这一
    静态规范并不足以保护密码学程序免受【推测执行|Speculative Execution】攻击，例如
    【Spectre（幽灵漏洞）|Spectre】[Kocher et al 2019] (in Bib.v)。为了在这种更强大的攻击者模型
    下保护 CCT 程序，我们进一步引入一种名为【推测加载加固|Speculative Load Hardening】
    （SLH）的【程序变换|Program Transformation】。我们将形式化证明，受 SLH 保护的 CCT
    程序能够满足【推测常量时间|Speculative Constant-Time】安全性。 *)

(* ################################################################# *)
(** * 密码学常量时间 *)

(** 密码学常量时间（CCT）是一种广泛部署于密码学实现中的软件对策，用于抵御【时间侧信道|
    Timing Side-Channel】攻击，例如防止密码学密钥泄漏 [Barthe et al 2019] (in Bib.v)。

    在 CCT 规范中，每个程序输入都必须标记为公开（public）或机密（secret）。直观上，
    即便在带有指令缓存和数据缓存的处理器上，程序的执行时间也不应依赖于机密输入。

    然而，我们并不希望显式地对执行时间或缓存建模，因为：
    - 要准确建模非常困难；
    - 这会引入过多关于具体编译器（如 Clang/LLVM 20.1.6）和硬件微架构（如 Intel Core
      i7-8650U）的极底层细节。 *)

(** 相反，CCT 采用一种【更抽象的泄漏模型|More Abstract Leakage Model】，该模型简单假设：
    - 【程序执行的所有分支都会泄漏】：
      - 因为程序所走的路径会极大影响执行耗时；
      - 这与 [StaticIFC] 中的控制流（CF）安全模型完全一致。
    - 【所有访问的内存地址都会泄漏】：
      - 因为时间攻击也可以利用数据缓存命中与未命中之间的延迟差异。
    - 【影响可变时间操作执行耗时的操作数都会泄漏】：
      - 作为练习，我们将在后文添加一个会泄漏两个操作数的除法操作。
*)

(** 为了保证在该【泄漏模型|Leakage Model】下的安全性，CCT 编程规范要求：

    - 【程序的控制流不依赖于机密信息】：
      - 直观上，这防止了不同程序路径的执行时间直接依赖于机密信息：

        if Wsecret then ... slow computation ... else skip

    - 【访问的内存地址不依赖于机密信息】：
      - 直观上，这防止了机密地址泄漏到数据缓存中：

        Vsecret <- AP[Wsecret]

    - 【可变时间操作所泄漏的操作数不依赖于机密信息】：
      - 这防止了通过除法等操作泄漏机密信息：

        Usecret := div Vsecret Wsecret
*)

(** 为了对依赖机密信息的内存访问建模，我们将通过添加数组来使 Imp 语言更贴近现实。 *)

(** 我们需要这样的扩展，因为原始 Imp 中的变量访问都会映射到固定位置的内存操作，
    因而不可能依赖机密信息，从而在原始 Imp 中，所有控制流（CF）良型程序都会平凡地满足
    CCT 安全性。相反，数组索引是在运行时计算的，这使得访问的内存地址可能依赖机密信息，
    从而令带数组的 Imp 中的 CCT 安全性变得非平凡。

    上面我们已经看到了一个满足 CF 安全性（因为没有任何分支）但不满足 CCT 安全性（因为
    基于机密信息访问了内存）的简单程序：

        Vsecret <- AP[Wsecret]
*)

(* ================================================================= *)
(** ** 添加常量时间条件表达式与重构表达式 *)

(** 不过首先，我们添加一个以常量时间执行的条件表达式 [b ? e1 : e2]（例如通过编译为
    特殊的常量时间条件传送指令来实现）。如我们在练习中将看到的，这种【常量时间条件|
    Constant-Time Conditional】可用于修复某些违反 CCT 的不安全程序，同时也将在本章后文
    的 SLH 对策中发挥作用。 *)

(** 从技术上讲，将此类条件表达式添加到 Imp 算术表达式中会使算术表达式依赖于布尔
    表达式，但布尔表达式本身已经依赖于算术表达式。 *)

(** 为避免算术表达式和布尔表达式的定义成为互归纳定义，我们干脆去掉布尔表达式，改用算术
    表达式来编码布尔值。我们用自然数编码布尔值的方式类似于 C 语言：零表示假，非零表示真。 *)

(** 我们还用下方的 [binop] 枚举重构了二元运算符的语义，以消除 Imp 中的重复与冗余： *)

Inductive binop : Type :=
  | BinPlus | BinMinus | BinMult | BinEq | BinLe | BinAnd | BinImpl.

(** 我们直接在自然数上定义 [binop] 的语义，并注意允许「真」的其他表示形式（即任意非零
    自然数）。 *)

Definition not_zero (n : nat) : bool := negb (n =? 0).
Definition bool_to_nat (b : bool) : nat := if b then 1 else 0.

Definition eval_binop (o:binop) (n1 n2 : nat) : nat :=
  match o with
  | BinPlus => n1 + n2
  | BinMinus => n1 - n2
  | BinMult => n1 * n2
  | BinEq => bool_to_nat (n1 =? n2)
  | BinLe => bool_to_nat (n1 <=? n2)
  | BinAnd => bool_to_nat (not_zero n1 && not_zero n2)
  | BinImpl => bool_to_nat (negb (not_zero n1) || not_zero n2)
  end.

Inductive exp : Type :=
  | ANum (n : nat)
  | AId (x : string)
  | ABin (o : binop) (e1 e2 : exp) (* <--- 已重构 *)
  | ACTIf (b : exp) (e1 e2 : exp). (* <--- 新增 *)

(** 关于常量时间条件表达式最重要的一点在于：它们属于表达式，因此不会产生任何【观测|
    Observation】。 *)

(** 我们编码了此前所有的算术和布尔运算： *)

Definition APlus := ABin BinPlus.
Definition AMinus := ABin BinMinus.
Definition AMult := ABin BinMult.
Definition BTrue := ANum 1.
Definition BFalse := ANum 0.
Definition BAnd := ABin BinAnd.
Definition BImpl := ABin BinImpl.
Definition BNot b := BImpl b BFalse.
Definition BOr e1 e2 := BImpl (BNot e1) e2.
Definition BEq := ABin BinEq.
Definition BNeq e1 e2 := BNot (BEq e1 e2).
Definition BLe := ABin BinLe.
Definition BGt e1 e2 := BNot (BLe e1 e2).
Definition BLt e1 e2 := BGt e2 e1.

Hint Unfold eval_binop : core.
Hint Unfold APlus AMinus AMult : core.
Hint Unfold BTrue BFalse : core.
Hint Unfold BAnd BImpl BNot BOr BEq BNeq BLe BGt BLt : core.

(** 表达式所用的记法与 Imp 中相同，除了新增的记法 [be ? e1 : e2]： *)
Definition U : string := "U".
Definition V : string := "V".
Definition W : string := "W".
Definition X : string := "X".
Definition Y : string := "Y".
Definition Z : string := "Z".
Definition AP : string := "AP".
Definition AS : string := "AS".

Coercion AId : string >-> exp.
Coercion ANum : nat >-> exp.

Declare Custom Entry com.
Declare Scope com_scope.

Notation "<{ e }>" := e (at level 0, e custom com at level 99) : com_scope.
Notation "( x )" := x (in custom com, x at level 99) : com_scope.
Notation "x" := x (in custom com at level 0, x constr at level 0) : com_scope.
Notation "f x .. y" := (.. (f x) .. y)
                  (in custom com at level 0, only parsing,
                  f constr at level 0, x constr at level 9,
                  y constr at level 9) : com_scope.
Notation "x + y"   := (APlus x y) (in custom com at level 50, left associativity).
Notation "x - y"   := (AMinus x y) (in custom com at level 50, left associativity).
Notation "x * y"   := (AMult x y) (in custom com at level 40, left associativity).
Notation "'true'"  := true (at level 1).
Notation "'true'"  := BTrue (in custom com at level 0).
Notation "'false'" := false (at level 1).
Notation "'false'" := BFalse (in custom com at level 0).
Notation "x <= y"  := (BLe x y) (in custom com at level 70, no associativity).
Notation "x > y"   := (BGt x y) (in custom com at level 70, no associativity).
Notation "x < y"   := (BLt x y) (in custom com at level 70, no associativity).
Notation "x = y"   := (BEq x y) (in custom com at level 70, no associativity).
Notation "x <> y"  := (BNeq x y) (in custom com at level 70, no associativity).
Notation "x && y"  := (BAnd x y) (in custom com at level 80, left associativity).
Notation "'~' b"   := (BNot b) (in custom com at level 75, right associativity).

Open Scope com_scope.

Notation "be '?' e1 ':' e2"  := (ACTIf be e1 e2) (* <-- 新增 *)
                 (in custom com at level 85, no associativity).

(* ================================================================= *)
(** ** 添加数组 *)

(** 现在回到向命令中添加数组加载与存储操作： *)

Inductive com : Type :=
  | Skip
  | Asgn (x : string) (e : exp)
  | Seq (c1 c2 : com)
  | If (be : exp) (c1 c2 : com)
  | While (be : exp) (c : com)
  | ALoad (x : string) (a : string) (i : exp) (* <--- 新增 *)
  | AStore (a : string) (i : exp) (e : exp)  (* <--- 新增 *).


Notation "<{{ e }}>" := e (at level 0, e custom com at level 99) : com_scope.
Notation "( x )" := x (in custom com, x at level 99) : com_scope.
Notation "x" := x (in custom com at level 0, x constr at level 0) : com_scope.
Notation "f x .. y" := (.. (f x) .. y)
                  (in custom com at level 0, only parsing,
                  f constr at level 0, x constr at level 9,
                  y constr at level 9) : com_scope.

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
    (in custom com at level 89, x custom com at level 99, y at level 99) : com_scope.

Notation "x '<-' a '[' i ']'" := (ALoad x a i) (* <--- 新增 *)
     (in custom com at level 0, x constr at level 0,
      a constr at level 0, i custom com at level 85,
      no associativity) : com_scope.
Notation "a '[' i ']'  '<-' e"  := (AStore a i e) (* <--- 新增 *)
     (in custom com at level 0, a constr at level 0,
      i custom com at level 85, e custom com at level 85,
         no associativity) : com_scope.

Definition state := total_map nat.
Definition mem := total_map (list nat). (* <--- 新增 *)

Fixpoint eval (s : state) (e: exp) : nat :=
  match e with
  | ANum n => n
  | AId x => s x
  | ABin b e1 e2 => eval_binop b (eval s e1) (eval s e2)
  | <{b ? e1 : e2}> => if not_zero (eval s b) then eval s e1
                           (* ^- 新增 -> *)    else eval s e2
  end.

(** 下面两个显而易见的引理将在证明中派上用场： *)

Lemma not_zero_eval_S : forall b n s,
  eval s b = S n ->
  not_zero (eval s b) = true.
Proof. intros b n s H. rewrite H. reflexivity. Qed.

Lemma not_zero_eval_O : forall b s,
  eval s b = O ->
  not_zero (eval s b) = false.
Proof. intros b s H. rewrite H. reflexivity. Qed.

(** 对于数组加载，我们将使用 Rocq 标准库中的 [nth] 函数，其最后一个参数是【越界|
    Out-Of-Bounds】访问时的默认值（我们的语义会进行检查以阻止此类访问，并传入 [0] 作为
    默认值）： *)

Check nth : forall {A : Type}, nat -> list A -> A -> A.

(** 我们还定义了一个数组更新操作，用于下文的数组存储语义： *)

Fixpoint upd (i:nat) (ns:list nat) (n:nat) : list nat :=
  match i, ns with
  | 0, _ :: ns' => n :: ns'
  | S i', n' :: ns' => n' :: upd i' ns' n
  | _, [] => ns
  end.

(** 我们为读取和更新数组指定索引位置引入直观的记法： *)

Notation "ns '.[' i ']'" := (nth i ns 0)
  (at level 2, left associativity, format "ns .[ i ]").
Notation "ns '.[' i '<-' n ']'" := (upd i ns n)
  (at level 2, left associativity, format "ns .[ i  <-  n ]").

(* ================================================================= *)
(** ** 为语义插桩以记录观测 *)

(** 除了在 CF 安全模型中可观测的布尔分支之外，在 CCT 安全性中，数组加载和存储所访问的
    数组与索引也是可观测的： *)

Inductive observation : Type :=
  | OBranch (b : bool)
  | OALoad (a : string) (i : nat)
  | OAStore (a : string) (i : nat).

Definition obs := list observation.

(** 直观上，变量如同机器寄存器（访问不可观测），而数组如同内存（访问的数组与索引均可观测）。 *)

(** 我们定义一个【插桩操作语义|Instrumented Operational Semantics】，用于产生这些观测
    （[os]）：

    <(s, m)> =[ c ]=> <(s', m', os)>

    除了将 [nat] 值赋给变量的【状态|State】（[s]）之外，该语义还包含将值列表赋给数组的
    【内存|Memory】（[m]）。
*)

(**

          --------------------------------- (CTE_Skip)
          <(s, m)> =[ skip ]=> <(s, m, [])>

                      eval s e = n
      -------------------------------------------- (CTE_Asgn)
      <(s, m)> =[ x := e ]=> <(x !-> n; s, m, [])>

            <(s, m)> =[ c1 ]=> <(s', m', os1)>
            <(s', m')> =[ c2 ]=> <(s'', m'', os2)>
      ------------------------------------------------- (CTE_Seq)
      <(s, m)>  =[ c1 ; c2 ]=> <(s'', m'', os1 ++ os2)>

   let c := if not_zero (eval s be) then c1 else c2 in
        <(s,m)> =[ c ]=> <(s',m',os1)>
 ------------------------------------------------------- (CTE_If)
  <(s, m)> =[ if be then c1 else c2 end]=>
    <(s', m', [OBranch (not_zero (eval s be))] ++ os1)>
*)

(**

  <(s,m)> =[ if be then (c; while be do c end)
                   else skip end ]=> <(s',m',os)>
  ----------------------------------------------- (CTE_While)
    <(s,m)> =[ while be do c end ]=> <(s',m',os)>

       eval s ie = i       i < length (m a)
      --------------------------------------- (CTE_ALoad)
      <(s, m)> =[ x <- a[ie] ]=>
        <(x!->(m a).[i]; s, m, [OALoad a i])>

  eval s e = n     eval s ie = i    i < length (m a)
  -------------------------------------------------- (CTE_AStore)
      <(s, m)> =[ a[ie] <- e ]=>
        <(s, a!->(m a).[i <- n]; m, [OAStore a i])>
*)

(** 该语义使用了两个技巧来简化本文件中的证明：
    - 我们在前提中使用 Rocq 的 [let] 和 [if-then-else]，从而只用单条 [if] 规则（而非
      Imp 中的两条）。
    - 我们通过将 [while be do c end] 展开一步来求值，从而只用单条 [while] 规则（而非
      Imp 中的两条）：[[
      if be then (c; while be do c end) else skip end
*)

(** 形式化定义如下： *)
Reserved Notation
         "'<(' s , m ')>' '=[' c ']=>' '<(' s' , m' , os ')>'"
         (at level 40, c custom com at level 99,
          s constr, m constr, s' constr, m' constr at next level).

Inductive cteval : com -> state -> mem -> state -> mem -> obs -> Prop :=
  | CTE_Skip : forall s m,
      <(s , m)> =[ skip ]=> <(s, m, [])>
  | CTE_Asgn  : forall s m e n x,
      eval s e = n ->
      <(s, m)> =[ x := e ]=> <(x !-> n; s, m, [])>
  | CTE_Seq : forall c1 c2 s m s' m' s'' m'' os1 os2,
      <(s, m)> =[ c1 ]=> <(s', m', os1)>  ->
      <(s', m')> =[ c2 ]=> <(s'', m'', os2)> ->
      <(s, m)>  =[ c1 ; c2 ]=> <(s'', m'', os1++os2)>
  | CTE_If : forall s m s' m' be c1 c2 os1, (* <- 技巧：单条 if 规则 *)
      let c := if not_zero (eval s be) then c1 else c2 in
      <(s, m)> =[ c ]=> <(s', m', os1)> ->
      <(s, m)> =[ if be then c1 else c2 end]=>
      <(s', m', [OBranch (not_zero (eval s be))] ++ os1)>
  | CTE_While : forall b s m s' m' os c,
      <(s,m)> =[ if b then (c; while b do c end) else skip end ]=>
        <(s', m', os)> -> (* <^- 技巧：展开循环，单条 while 规则 *)
      <(s,m)> =[ while b do c end ]=> <(s', m', os)>
  | CTE_ALoad : forall s m x a ie i,
      eval s ie = i ->
      i < length (m a) ->
      <(s, m)> =[ x <- a[ie] ]=> <(x !-> (m a).[i]; s, m, [OALoad a i])>
  | CTE_AStore : forall s m a ie i e n,
      eval s e = n ->
      eval s ie = i ->
      i < length (m a) ->
      <(s, m)> =[ a[ie] <- e ]=> <(s, a !-> (m a).[i <- n]; m, [OAStore a i])>

  where "<( s , m )> =[ c ]=> <( s' , m' , os )>" := (cteval c s m s' m' os).

Hint Constructors cteval : core.

(* ================================================================= *)
(** ** 常量时间安全性定义 *)

(** 为定义 CCT 安全性，我们首先复用 [Noninterference] 与 [StaticIFC] 中的
    若干定义，并将 [pub_equiv] 泛化，使其同时适用于状态与内存。 *)

(** 注意，标签本身是一个独立的归纳类型。使用 [l1 =? l2] 来比较两个标签，并使用下方的
    引理 [label_eqb_eq] 和 [label_eqb_neq] 对此类比较进行推理。 *)

Inductive label : Type :=
  | public
  | secret.

Definition label_map := total_map label.

Definition label_eqb (l1 l2 : label) : bool :=
  match l1, l2 with
  | public, public | secret, secret => true
  | _, _ => false
  end.

Declare Scope label_scope.
Infix "=?" := label_eqb : label_scope.
Delimit Scope label_scope with label.
Open Scope label_scope.

Lemma label_eqb_refl : forall {l : label}, (l =? l) = true.
Proof. intros [|]; reflexivity. Qed.

Lemma label_eqb_eq : forall {l1 l2 : label},
  (l1 =? l2) = true <-> l1 = l2.
Proof.
  intros [|] [|]; split; intros H; try reflexivity; discriminate H.
Qed.

Lemma label_eqb_spec : forall l1 l2 : label,
  reflect (l1 = l2) (l1 =? l2).
Proof.
  intros [|] [|]; constructor; (reflexivity || discriminate).
Qed.

Lemma label_eqb_neq : forall {l1 l2 : label},
  (l1 =? l2) = false <-> l1 <> l2.
Proof.
  intros l1 l2. destruct (label_eqb_spec l1 l2) as [Heq | Hneq].
  - split.
    + intros H. discriminate H.
    + intros H. exfalso. apply H. apply Heq.
  - split.
    + intros _. apply Hneq.
    + intros _. reflexivity.
Qed.
Definition pub_equiv (L : total_map label) {X:Type} (s1 s2 : total_map X) :=
  forall x:string, L x = public -> s1 x = s2 x.

Lemma pub_equiv_refl :
  forall {X:Type} (L : total_map label) (s : total_map X),
  pub_equiv L s s.
Proof. intros X L s x Hx. reflexivity. Qed.

Lemma pub_equiv_sym :
  forall {X:Type} (L : total_map label) (s1 s2 : total_map X),
  pub_equiv L s1 s2 ->
  pub_equiv L s2 s1.
Proof.
  unfold pub_equiv. intros X L s1 s2 H x Px.
  rewrite H; auto.
Qed.

Lemma pub_equiv_trans :
  forall {X:Type} (L : total_map label) (s1 s2 s3 : total_map X),
  pub_equiv L s1 s2 ->
  pub_equiv L s2 s3 ->
  pub_equiv L s1 s3.
Proof.
  unfold pub_equiv. intros X L s1 s2 s3 H12 H23 x Px.
  rewrite H12; try rewrite H23; auto.
Qed.

Lemma pub_equiv_update_secret :
  forall {X: Type} (L : total_map label) (s1 s2 : total_map X)
         (x: string) (e1 e2: X),
  pub_equiv L s1 s2 ->
  L x = secret ->
  pub_equiv L (x !-> e1; s1) (x !-> e2; s2).
Proof.
  unfold pub_equiv. intros X L s1 s2 x e H Pe Px y Py.
  destruct (String.eqb_spec x y) as [Hxy | Hxy]; subst.
  - rewrite Px in Py. discriminate.
  - repeat rewrite t_update_neq; auto.
Qed.

Lemma pub_equiv_update_public :
  forall {X: Type} (L : total_map label) (s1 s2 : total_map X)
         (x: string) {e1 e2: X},
  pub_equiv L s1 s2 ->
  e1 = e2 ->
  pub_equiv L (x !-> e1; s1) (x !-> e2; s2).
Proof.
  unfold pub_equiv. intros X L s1 s2 x e1 e2 H Eq y Py.
  destruct (String.eqb_spec x y) as [Hxy | Hxy]; subst.
  - repeat rewrite t_update_eq; auto.
  - repeat rewrite t_update_neq; auto.
Qed.

(** 若攻击者在程序执行期间观测到的内容不依赖于机密信息，则该程序满足 CCT 安全性。
    我们的形式化方式类似于 CF 安全性：若两个初始状态在 [L] 标记为公开的变量上一致，且
    两个初始内存在 [LA] 标记为公开的数组上一致，则两次运行必须产生完全相同的观测。 *)

Definition cct_secure L LA c :=
  forall s1 s2 m1 m2 s1' s2' m1' m2' os1 os2,
    pub_equiv L s1 s2 ->
    pub_equiv LA m1 m2 ->
    <(s1, m1)> =[ c ]=> <(s1', m1', os1)> ->
    <(s2, m2)> =[ c ]=> <(s2', m2', os2)> ->
    os1 = os2.

(* ================================================================= *)
(** ** 满足 CF 安全性但不满足 CCT 安全性的示例程序 *)

(** 假定 [W] 和 [V] 为机密变量，以下程序平凡地满足 CF 安全性，因为它完全没有分支。
    但它并不满足 CCT 安全性。 *)

Definition cct_insecure_load :=
   <{{ V <- AP[W] }}> .

(** 下面我们对此加以证明。首先，定义本章中用于此类示例的变量与数组标签映射： *)

Definition LXYZpub : label_map :=
  (X!-> public; Y!-> public; Z!-> public; __ !-> secret).

Definition LAPpub : label_map :=
  (AP!-> public; __ !-> secret).

(** 接着是与前几章类似的几个辅助引理： *)

Lemma LXYZpub_public : forall x,
  LXYZpub x = public -> x = X \/ x = Y \/ x = Z.
Proof.
  unfold LXYZpub. intros x Hxyz.
  destruct (String.eqb_spec x X); auto.
  rewrite t_update_neq in Hxyz; auto.
  destruct (String.eqb_spec x Y); auto.
  rewrite t_update_neq in Hxyz; auto.
  destruct (String.eqb_spec x Z); auto.
  rewrite t_update_neq in Hxyz; auto.
  rewrite t_apply_empty in Hxyz. discriminate.
Qed.

Lemma LAPpub_public : forall a, LAPpub a = public -> a = AP.
Proof.
  unfold LAPpub. intros a Ha.
  destruct (String.eqb_spec a AP); auto.
  rewrite t_update_neq in Ha; auto. discriminate Ha.
Qed.

Lemma LXYZpubXYZ : forall x,
  x = X \/ x = Y \/ x = Z -> LXYZpub x = public.
Proof.
  intros x Hx.
  destruct Hx as [HX | HYZ]; subst.
  - reflexivity.
  - destruct HYZ as [HY | HZ]; subst; reflexivity.
Qed.

(** 最后，我们可以从语义上证明 [cct_insecure_load] 不满足 CCT 安全性，因为不同的 [W]
    值会产生不同的 [OALoad] 观测： *)

Example cct_insecure_load_is_not_cct_secure :
  ~ (cct_secure LXYZpub LAPpub cct_insecure_load).
Proof.
  unfold cct_secure, cct_insecure_load; intros CTSEC.
  remember (W !-> 1; __ !-> 0) as s1.
  remember (W !-> 2; __ !-> 0) as s2.
  remember (AP !-> [1;2;3]; __ !-> []) as m.
  specialize (CTSEC s1 s2 m m).

  assert (Contra: [OALoad AP 1] = [OALoad AP 2]).
  { eapply CTSEC; subst.
    (* 公开变量等价 *)
    - apply pub_equiv_update_secret; auto.
      apply pub_equiv_refl.
    (* 公开数组等价 *)
    - apply pub_equiv_refl.
    - eapply CTE_ALoad; simpl; auto.
    - eapply CTE_ALoad; simpl; auto. }

  discriminate.
Qed.

(** **** 练习： 2 stars，标准 (cct_insecure_store_is_not_cct_secure)

    证明以下程序同样不满足 CCT 安全性，即便写入的目标是一个机密数组。 *)
Definition cct_insecure_store :=
   <{{ AS[W] <- 42 }}> .

Example cct_insecure_store_is_not_cct_secure :
  ~ (cct_secure LXYZpub LAPpub cct_insecure_store).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 密码学常量时间编程的类型系统 *)

(** 在我们的 CCT 类型系统中，常量时间条件表达式的结果标签只需对所涉三个表达式的标签取
    上确界（join）：

        L |- be \in l   L |- e1 \in l1    L |- e2 \in l2
        ------------------------------------------------- (T_CTIf)
             L |- be?e1:e2 \in join l (join l1 l2)

    其余表达式的规则是标准的，而且得益于此前的重构，规则数量大幅减少：

            -----------------   (T_Num)
            L |- n \in public

            ----------------   (T_Id)
            L |- X \in (L X)

       L |- e1 \in l1      L |- e2 \in l2
      -----------------------------------   (T_Bin)
       L |- (e1 `op` e2) \in (join l1 l2)
*)

(** 我们再次引入 [StaticIFC] 中的若干定义，供下文形式化使用。 *)

Definition join (l1 l2 : label) : label :=
  match l1 with
  | public => l2
  | secret => secret
  end.

Lemma join_public : forall {l1 l2},
  join l1 l2 = public -> l1 = public /\ l2 = public.
Proof. intros [|] [|] H; try discriminate H; auto. Qed.

Lemma join_public_l : forall {l},
  join public l = l.
Proof. reflexivity. Qed.

Definition can_flow (l1 l2 : label) : bool :=
  match l1, l2 with
  | secret, public => false
  | _, _ => true
  end.

Lemma can_flow_secret_l : forall {l},
  can_flow secret l = true -> l = secret.
Proof.
  intros l H. destruct l.
  - discriminate H.
  - reflexivity.
Qed.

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

(** 标签指派判断的形式化定义如下： *)

Reserved Notation "L '|-' a \in l" (at level 40).

Inductive exp_has_label (L:label_map) : exp -> label -> Prop :=
  | T_Num : forall n,
       L |- (ANum n) \in public
  | T_Id : forall X,
       L |- (AId X) \in (L X)
  | T_Bin : forall op e1 l1 e2 l2,
       L |- e1 \in l1 ->
       L |- e2 \in l2 ->
       L |- (ABin op e1 e2) \in (join l1 l2)
  | T_CTIf : forall be l e1 l1 e2 l2,
       L |- be \in l ->
       L |- e1 \in l1 ->
       L |- e2 \in l2 ->
       L |- <{ be ? e1 : e2 }> \in (join l (join l1 l2))

where "L '|-' e '\in' l" := (exp_has_label L e l).

Hint Constructors exp_has_label : core.

(** 得益于重构，我们只需一条表达式的【非干扰性|Noninterference】定理： *)

Theorem noninterferent_exp : forall {L s1 s2 e},
  pub_equiv L s1 s2 ->
  L |- e \in public ->
  eval s1 e = eval s2 e.
Proof.
  intros L s1 s2 e Heq Ht. remember public as l.
  generalize dependent Heql.
  induction Ht; simpl; intros.
  - reflexivity.
  - eapply Heq; auto.
  - eapply join_public in Heql.
    destruct Heql as [HP1 HP2]. subst.
    rewrite IHHt1, IHHt2; reflexivity.
  - eapply join_public in Heql.
    destruct Heql as [HP HP']. subst.
    eapply join_public in HP'.
    destruct HP' as [HP1 HP2]. subst.
    rewrite IHHt1, IHHt2, IHHt3; reflexivity.
Qed.

(** 所有命令的规则都与 [StaticIFC] 中的 [cf_well_typed] 相同，仅新增了 [CCT_ALoad]
    和 [CCT_AStore]。 *)

(**
                         ------------------                 (CCT_Skip)
                         L ;; LA |-ct- skip

             L |- e \in l    can_flow l (L X) = true
             -----------------------------------------      (CCT_Asgn)
                       L ;; LA |-ct- X := e

               L ;; LA |-ct- c1    L ;; LA |-ct- c2
               ------------------------------------          (CCT_Seq)
                       L ;; LA |-ct- c1;c2
*)
(**
  L |- be \in public    L ;; LA |-ct- c1    L ;; LA |-ct- c2
  ---------------------------------------------------------- (CCT_If)
             L ;; LA |-ct- if be then c1 else c2 end

                L |- be \in public    L ;; LA |-ct- c
                -------------------------------------       (CCT_While)
                  L ;; LA |-ct- while be do c end

      L |- i \in public   can_flow (LA a) (L x) = true
      --------------------------------------------------   (CCT_ALoad)
                  L ;; LA |-ct- x <- a[i]

L |- i \in public   L |- e \in l   can_flow l (LA a) = true
--------------------------------------------------------------- (CCT_AStore)
                   L ;; LA |-ct- a[i] <- e
*)

(** 形式化定义如下： *)
Reserved Notation "L ';;' LA '|-ct-' c" (at level 40).

Inductive cct_well_typed (L LA:label_map) : com -> Prop :=
  | CCT_Skip :
      L ;; LA |-ct- <{{ skip }}>
  | CCT_Asgn : forall X e l,
      L |- e \in l ->
      can_flow l (L X) = true ->
      L ;; LA |-ct- <{{ X := e }}>
  | CCT_Seq : forall c1 c2,
      L ;; LA |-ct- c1 ->
      L ;; LA |-ct- c2 ->
      L ;; LA |-ct- <{{ c1 ; c2 }}>
  | CCT_If : forall b c1 c2,
      L |- b \in public ->
      L ;; LA |-ct- c1 ->
      L ;; LA |-ct- c2 ->
      L ;; LA |-ct- <{{ if b then c1 else c2 end }}>
  | CCT_While : forall b c1,
      L |- b \in public ->
      L ;; LA |-ct- c1 ->
      L ;; LA |-ct- <{{ while b do c1 end }}>
  | CCT_ALoad : forall x a i,
      L |- i \in public ->
      can_flow (LA a) (L x) = true ->
      L ;; LA |-ct- <{{ x <- a[i] }}>
  | CCT_AStore : forall a i e l,
      L |- i \in public ->
      L |- e \in l ->
      can_flow l (LA a) = true ->
      L ;; LA |-ct- <{{ a[i] <- e }}>

where "L ;; LA '|-ct-' c" := (cct_well_typed L LA c).

Hint Constructors cct_well_typed : core.

(* ================================================================= *)
(** ** CCT 类型检查器 *)

(** 遵循 [StaticIFC] 中的做法，我们也针对上述 CCT 类型系统定义一个类型检查器。
    为表达式计算标签十分直接： *)

Fixpoint label_of_exp (L:label_map) (e:exp) : label :=
  match e with
  | ANum n => public
  | AId X => L X
  | ABin _ e1 e2 =>  join (label_of_exp L e1) (label_of_exp L e2)
  | <{ be ? e1 : e2 }> => join (label_of_exp L be)
                               (join (label_of_exp L e1)
                                     (label_of_exp L e2))
  end.

Lemma label_of_exp_sound : forall L e,
  L |- e \in label_of_exp L e.
Proof.
  intros L e. induction e; constructor; eauto. Qed.

Lemma label_of_exp_unique : forall L e l,
  L |- e \in l ->
  l = label_of_exp L e.
Proof.
  intros L e l H.
  induction H; simpl in *; subst; auto.
Qed.

(** 对于命令而言，新增的情况只有两种数组操作：检查索引表达式是否为公开的，以及数值是否
    按数组的标签 [LA a] 合法流动。 *)

Fixpoint cct_typechecker (L LA:label_map) (c:com) : bool :=
  match c with
  | <{{ skip }}> => true
  | <{{ X := e }}> => can_flow (label_of_exp L e) (L X)
  | <{{ c1 ; c2 }}> => cct_typechecker L LA c1 && cct_typechecker L LA c2
  | <{{ if b then c1 else c2 end }}> =>
      (label_of_exp L b =? public) &&
      cct_typechecker L LA c1 && cct_typechecker L LA c2
  | <{{ while b do c1 end }}> =>
      (label_of_exp L b =? public) && cct_typechecker L LA c1
  | <{{ X <- a[i] }}> => (label_of_exp L i =? public) &&
                           can_flow (LA a) (L X)
  | <{{ a[i] <- e }}> => (label_of_exp L i =? public) &&
                         can_flow (label_of_exp L e) (LA a)
  end.

Theorem cct_typechecker_sound : forall L LA c,
  cct_typechecker L LA c = true ->
  L ;; LA |-ct- c.
Proof.
  intros L LA c. induction c; simpl in *; econstructor;
    try rewrite andb_true_iff in *; try tauto;
    eauto using label_of_exp_sound.
  - destruct H as [H1 H2].
    rewrite andb_true_iff in H1; try tauto.
    destruct H1 as [H11 H12]. apply label_eqb_eq in H11.
    rewrite <- H11. apply label_of_exp_sound.
  - destruct H as [H1 H2]. rewrite andb_true_iff in H1; tauto.
  - destruct H as [H1 H2]. apply label_eqb_eq in H1.
    rewrite <- H1. apply label_of_exp_sound.
  - destruct H as [H1 H2]. apply label_eqb_eq in H1.
    rewrite <- H1. eapply label_of_exp_sound.
  - destruct H as [H1 H2]. apply label_eqb_eq in H1.
    rewrite <- H1. eapply label_of_exp_sound.
  - destruct H as [H1 H2]. auto.
Qed.

Theorem cct_typechecker_complete : forall L LA c,
  cct_typechecker L LA c = false ->
  ~ (L ;; LA |-ct- c).
Proof.
  intros L LA c H Hc. induction Hc; simpl in *;
    try rewrite andb_false_iff in *;
    try tauto; try congruence.
  - apply label_of_exp_unique in H0.
    subst. congruence.
  - destruct H; eauto. rewrite andb_false_iff in H.
    destruct H; eauto. rewrite label_eqb_neq in H.
    apply label_of_exp_unique in H0. congruence.
  - destruct H; eauto. rewrite label_eqb_neq in H.
    apply label_of_exp_unique in H0. congruence.
  - destruct H; eauto; try congruence.
    rewrite label_eqb_neq in H.
    apply label_of_exp_unique in H0. congruence.
  - destruct H; eauto.
    + rewrite label_eqb_neq in H.
      apply label_of_exp_unique in H0. congruence.
    + apply label_of_exp_unique in H1.
      subst. congruence.
Qed.

(** 最后，我们用类型检查器证明上面的示例 [cct_insecure_load] 和 [cct_insecure_store]
    都是非良型的。 *)

Print LXYZpub. (* [[
= (X!-> public; Y!-> public; Z!-> public; __ !-> secret) ]]
*)
Print cct_insecure_load. (* [[
= <{{ V <- AP[W] }}> ]]
*)
Print cct_insecure_store. (* [[
= <{{ AS[W] <- 42 }}> ]]
*)

Theorem cct_insecure_load_ill_typed :
  ~(LXYZpub ;; LAPpub |-ct- cct_insecure_load).
Proof. apply cct_typechecker_complete. reflexivity. Qed.

Theorem cct_insecure_store_ill_typed :
  ~(LXYZpub ;; LAPpub |-ct- cct_insecure_store).
Proof. apply cct_typechecker_complete. reflexivity. Qed.

(* ================================================================= *)
(** ** 非干扰性引理 *)

(** 为证明类型系统的安全性，我们首先证明它保证了非干扰性。鉴于完全禁止对机密信息做分支，
    这并不困难。 *)

Lemma cct_well_typed_noninterferent :
  forall L LA c s1 s2 m1 m2 s1' s2' m1' m2' os1 os2,
  L ;; LA |-ct- c ->
  pub_equiv L s1 s2 ->
  pub_equiv LA m1 m2 ->
  <(s1, m1)> =[ c ]=> <(s1', m1', os1)> ->
  <(s2, m2)> =[ c ]=> <(s2', m2', os2)> ->
  pub_equiv L s1' s2' /\ pub_equiv LA m1' m2'.
Proof.
  intros L LA c s1 s2 m1 m2 s1' s2' m1' m2' os1 os2
    Hwt Heq Haeq Heval1 Heval2.
  generalize dependent s2'. generalize dependent s2.
  generalize dependent m2'. generalize dependent m2.
  generalize dependent os2.
  induction Heval1;
    intros os2' m2 Haeq m2' s2 Heq s2' Heval2;
    inversion Heval2; inversion Hwt; subst.
  (* 大多数情况与 [cf_well_typed] 类似 *)
  - split; auto.
  - split; auto. destruct l.
    + rewrite (noninterferent_exp Heq H10).
      eapply pub_equiv_update_public; auto.
    + apply can_flow_secret_l in H11.
      eapply pub_equiv_update_secret; auto.
  - edestruct IHHeval1_2; eauto.
    + eapply IHHeval1_1; eauto.
    + eapply IHHeval1_1; eauto.
  - eapply IHHeval1; eauto.
    + subst c. destruct (eval s be); simpl; auto.
    + subst c c4.
      rewrite (noninterferent_exp Heq H11); eauto.
  - eapply IHHeval1; eauto.
  - (* 新增情况：ALoad *)
    split; eauto.
    erewrite noninterferent_exp; eauto.
    destruct (LA a) eqn:LAa.
    + eapply pub_equiv_update_public; auto.
      eapply Haeq in LAa. rewrite LAa. reflexivity.
    + apply can_flow_secret_l in H15.
      eapply pub_equiv_update_secret; auto.
  - (* 新增情况：AStore *)
    split; eauto.
    destruct (LA a) eqn:LAa; simpl in *.
    + eapply Haeq in LAa. rewrite LAa.
      destruct l; [|discriminate].
      eapply pub_equiv_update_public; auto.
      repeat erewrite (noninterferent_exp Heq); auto.
    + eapply pub_equiv_update_secret; auto.
Qed.

(** 上述证明紧密遵循 [cf_well_typed_noninterferent]，只是增加了数组操作的情况。
    对于数组存储，我们证明内存保持公开等价。 *)

(* ================================================================= *)
(** ** 定理：由定型保证的密码学常量时间安全性 *)

Print cct_secure. (* [[
= fun L LA c =>
    forall s1 s2 m1 m2 s1' s2' m1' m2' os1 os2,
      pub_equiv L s1 s2 ->
      pub_equiv LA m1 m2 ->
      <(s1, m1)> =[ c ]=> <(s1', m1', os1)> ->
      <(s2, m2)> =[ c ]=> <(s2', m2', os2)> ->
      os1 = os2. ]]
*)

Theorem cct_well_typed_secure : forall L LA c,
  L ;; LA |-ct- c ->
  cct_secure L LA c.
Proof.
  unfold cct_secure.
  intros L LA c Hwt s1 s2 m1 m2 s1' s2' m1' m2' os1 os2
    Heq Haeq Heval1 Heval2.
  generalize dependent s2'. generalize dependent s2.
  generalize dependent m2'. generalize dependent m2.
  generalize dependent os2.
  induction Heval1; intros os2' a2 Haeq a2' s2 Heq s2' Heval2;
    inversion Heval2; inversion Hwt; subst.
  - reflexivity.
  - reflexivity.
  - erewrite IHHeval1_2; [erewrite IHHeval1_1 | | | |];
      try reflexivity; try eassumption.
    + eapply cct_well_typed_noninterferent with (c:=c1); eauto.
    + eapply cct_well_typed_noninterferent with (c:=c1); eauto.
  - rewrite (noninterferent_exp Heq H11).
    f_equal; auto. eapply IHHeval1; eauto.
    + subst c. destruct (eval s be); simpl; auto.
    + subst c c4.
      rewrite (noninterferent_exp Heq H11); eauto.
  - eapply IHHeval1; eauto.
  - (* 新增情况：ALoad *)
    f_equal. f_equal. eapply noninterferent_exp; eassumption.
  - (* 新增情况：AStore *)
    f_equal. f_equal. eapply noninterferent_exp; eassumption.
Qed.

(** 大多数证明情况都与 [StaticIFC] 中 [cf_well_typed] 的安全性证明类似。特别地，
    两个证明都利用非干扰性来处理顺序执行的情况。

    这里唯一新增的是数组操作的情况，它们直接由 [noninterferent_exp] 得出，因为 CCT
    类型系统要求数组索引必须为公开的。

    可见，我们为 CCT 安全性所做的一切（插桩语义、类型系统以及安全性证明）只是对 CF 安全
    性的简单自然扩展，而 CF 安全性本身也十分简洁。 *)

(** 然而，正是这个简单的类型系统形式化了在实践中广泛使用的 CCT 编程规范。 *)

(** 本章的类型系统也可视作高保障密码学语言 Jasmin [Jasmin] (in Bib.v) 所实现的常量时间
    检查器 [Shivakumar et al 2022] (in Bib.v) 的简化版本：在 Jasmin 中，分支条件与数组索引同样
    必须为公开的，运算符结果的标签也取各参数标签的上确界。主要区别在于 Jasmin 的类型系统
    是【流敏感|Flow-Sensitive】的：变量没有固定标签，每次赋值都会将目标变量的标签更新为
    所赋表达式的标签。Jasmin 的类型系统还额外支持【降级|Declassification】、
    【标签推导|Label Inference】和函数。其类型系统还有一个变体 [Shivakumar et al 2023b] (in Bib.v)，
    用于对手动经 SLH 加固的代码强制执行推测常量时间安全性；本章后文将针对自动经 SLH 加固
    的代码研究这一性质。 *)

(* ================================================================= *)
(** ** 练习：修复 CCT 违规 *)

(** 类型检查器能够【检测】CCT 违规，但我们往往也可以【修复】这些不安全的程序：常量时间
    条件表达式 [be ? e1 : e2] 使我们能将依赖机密的控制流与内存访问转化为依赖机密的
    【数据流|Data Flow】，而后者根本不会产生任何观测。 *)

(** 首先考虑以下程序，它根据机密变量 [W] 进行分支： *)

Definition cct_insecure_branch : com :=
  <{{ if W = 0 then V := 42 else skip end }}>.

(** 该程序不满足 CCT 安全性：分支会通过 [OBranch] 观测立即将机密条件 [W = 0] 泄漏给
    攻击者。相应地，类型检查器也会拒绝此程序： *)

Theorem cct_insecure_branch_ill_typed :
  ~(LXYZpub ;; LAPpub |-ct- cct_insecure_branch).
Proof. apply cct_typechecker_complete. reflexivity. Qed.

(** **** 练习： 3 stars，标准 (fixing_cct_insecure_branch)

    修复这个程序：定义一个功能等价且不依赖机密分支的程序，改用常量时间条件表达式为 [V]
    赋值。 *)

Definition cct_fixed_branch : com
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 证明你的程序能够通过类型检查器： *)

Lemma cct_fixed_branch_well_typed :
  cct_typechecker LXYZpub LAPpub cct_fixed_branch = true.
Proof.
  (* 在这里填写 *) Admitted.

(** 随后，由类型检查器的可靠性和我们的安全性定理，安全性便免费成立： *)

Corollary cct_fixed_branch_secure :
  cct_secure LXYZpub LAPpub cct_fixed_branch.
Proof.
  apply cct_well_typed_secure. apply cct_typechecker_sound.
  apply cct_fixed_branch_well_typed.
Qed.

(** 再证明你的程序与原不安全程序功能等价：它到达相同的终止状态与内存（两程序仅观测可能
    不同）。 *)

Lemma cct_fixed_branch_equiv : forall s m s' m' os,
  <(s, m)> =[ cct_insecure_branch ]=> <(s', m', os)> ->
  exists os', <(s, m)> =[ cct_fixed_branch ]=> <(s', m', os')>.
Proof.
  (* 在这里填写 *) Admitted.

(** 注意，只有这两条性质【结合】起来才能保证你的程序是正确的修复，因此你需要同时完成
    两者才能获得本题分数。 *)

Lemma cct_fixed_branch_spec :
  cct_typechecker LXYZpub LAPpub cct_fixed_branch = true /\
  (forall s m s' m' os,
    <(s, m)> =[ cct_insecure_branch ]=> <(s', m', os)> ->
    exists os', <(s, m)> =[ cct_fixed_branch ]=> <(s', m', os')>).
Proof.
  split.
  - apply cct_fixed_branch_well_typed.
  - apply cct_fixed_branch_equiv.
Qed.
(** [] *)

(** **** 练习： 4 stars，高级 (fixing_cct_insecure_load)

    回顾 [cct_insecure_load]，它从公开数组 [AP] 的【机密】索引 [W] 处加载数据，从而
    通过 [OALoad] 观测泄漏该索引： *)

Print cct_insecure_load. (* [[
= <{{ V <- AP[W] }}> ]]
*)

(** 该程序同样可以修复：使用公开索引从数组的【所有】位置加载数据，再用常量时间条件
    表达式选出正确的值。 *)

(** 为 [cct_insecure_load] 定义一个修复版本。为简单起见，假设数组 [AP] 长度为 2，因而
    机密索引 [W] 只能为 0 或 1。由于表达式不能读取数组，请使用公开变量 [X] 和 [Y] 作为
    临时变量来保存数组加载的结果。 *)

Definition cct_fixed_load : com
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 证明你的程序能够通过类型检查器： *)

Lemma cct_fixed_load_well_typed :
  cct_typechecker LXYZpub LAPpub cct_fixed_load = true.
Proof.
  (* 在这里填写 *) Admitted.

(** 最后，证明只要数组 [AP] 恰好有两个元素，你的程序就会为 [V] 计算出与
    [cct_insecure_load] 相同的值。允许你的程序修改临时变量 [X] 和 [Y] 并产生不同的
    观测，但必须保持数组内存不变。

    提示：
    - 先对 [cct_insecure_load] 的求值做反演；这会告诉你机密索引 [s W] 处于数组边界
      之内。
    - 若要对具体变量的状态查询和更新进行计算，可以先 [unfold t_update] 再 [simpl]。
    - 最后，对机密索引 [s W] 的可能取值做分类讨论：由于在边界内，它只能是 [0] 或 [1]。 *)

Lemma cct_fixed_load_correct : forall s m a0 a1 s' os,
  m AP = [a0; a1] ->
  <(s, m)> =[ cct_insecure_load ]=> <(s', m, os)> ->
  exists s'' os',
    <(s, m)> =[ cct_fixed_load ]=> <(s'', m, os')> /\
    s'' V = s' V.
Proof.
  (* 在这里填写 *) Admitted.

(** 同样地，只有上述两条性质的合取才能保证你的程序是正确的修复，从而获得本题分数： *)

Lemma cct_fixed_load_spec :
  cct_typechecker LXYZpub LAPpub cct_fixed_load = true /\
  (forall s m a0 a1 s' os,
    m AP = [a0; a1] ->
    <(s, m)> =[ cct_insecure_load ]=> <(s', m, os)> ->
    exists s'' os',
      <(s, m)> =[ cct_fixed_load ]=> <(s'', m, os')> /\
      s'' V = s' V).
Proof.
  split.
  - apply cct_fixed_load_well_typed.
  - apply cct_fixed_load_correct.
Qed.
(** [] *)

(** 上述练习阐明了密码学实现中常量时间数组查找的基本思想。然而，对于 AES 的 S-盒
    这类大型数组，扫描每个表项太慢了，因此实际实现要么使用 SIMD 指令将扫描向量化，
    要么完全避免以机密为索引的数组访问（例如位切片或硬件 AES）。 *)

(** **** 练习： 4 stars，高级，可选 (fixing_cct_insecure_store)

    回顾 [cct_insecure_store]，它向机密数组 [AS] 的【机密】索引 [W] 写入数据，从而
    通过 [OAStore] 观测泄漏该索引： *)

Print cct_insecure_store. (* [[
= <{{ AS[W] <- 42 }}> ]]
*)

(** 该程序同样可以修复，但比 [cct_insecure_load] 略复杂一些。由于存储操作必须保持
    【其余】数组单元不变，而我们的表达式无法读取数组，因此我们先将每个单元【加载】到
    临时变量中，再用公开索引写回【所有】单元，仅在目标单元写入新值（通过常量时间条件
    表达式选择）。注意，由于我们从机密数组 [AS] 加载数据，这些临时变量必须是【机密】
    变量。 *)

(** 定义这样一个修复后的程序，仍假设 [AS] 长度为 2。你可以使用机密变量 [U] 和 [V] 作为
    临时变量。 *)

Definition cct_fixed_store : com
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 证明你的程序能够通过类型检查器： *)

Lemma cct_fixed_store_well_typed :
  cct_typechecker LXYZpub LAPpub cct_fixed_store = true.
Proof.
  (* 在这里填写 *) Admitted.

(** 最后，证明只要 [AS] 恰好有两个元素，你的程序更新数组 [AS] 的方式就与
    [cct_insecure_store] 相同。这一次存储操作保持状态不变而修改内存，因此（与
    [cct_fixed_load] 对偶）允许你的程序修改临时变量并产生不同的观测，只要数组 [AS]
    的最终结果一致即可。

    该证明与上方的 [cct_fixed_load_correct] 非常相似，如有需要可参考那里的提示。 *)

Lemma cct_fixed_store_correct : forall s m a0 a1 s' m' os,
  m AS = [a0; a1] ->
  <(s, m)> =[ cct_insecure_store ]=> <(s', m', os)> ->
  exists s'' m'' os',
    <(s, m)> =[ cct_fixed_store ]=> <(s'', m'', os')> /\
    m'' AS = m' AS.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 在密码学代码中，以机密为索引的存储较少出现。若确有需要，上述练习中的修复方法能够
    防止泄漏索引，只是代价比加载的修复方法更高。 *)

(* ================================================================= *)
(** ** 练习：添加除法（非常量时间操作） *)

(** CCT 规范还禁止将机密信息传递给非常量时间的操作。例如，除法的执行时间往往取决于
    两个操作数的值。就像纸上的长除法一样，硬件逐位计算商，因此商的位数越多，除法通常
    耗时越长。在本练习中，我们将添加一条新的除法命令 [x := e1 div e2]，补充相应的
    求值规则与定型规则，并将安全性证明扩展至新增的除法情况。 *)

Module Div.

Inductive com : Type :=
| Skip
| Asgn (x : string) (e : exp)
| Seq (c1 c2 : com)
| If (be : exp) (c1 c2 : com)
| While (be : exp) (c : com)
| ALoad (x : string) (a : string) (i : exp)
| AStore (a : string) (i : exp) (e : exp)
| Div (x: string) (e1 e2: exp). (* <--- 新增 *)

Open Scope com_scope.

(** 原有命令的记法与此前相同： *)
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
    (in custom com at level 89, x custom com at level 99, y at level 99) : com_scope.
Notation "x '<-' a '[' i ']'" := (ALoad x a i)
     (in custom com at level 0, x constr at level 0,
      a constr at level 0, i custom com at level 85,
      no associativity) : com_scope.
Notation "a '[' i ']'  '<-' e"  := (AStore a i e)
     (in custom com at level 0, a constr at level 0,
      i custom com at level 85, e custom com at level 85,
         no associativity) : com_scope.

(** 除法的记法： *)
Notation "x := y 'div' z" := (* <--- 新增 *)
  (Div x y z)
    (in custom com at level 0, x constr at level 0,
        y custom com at level 85, z custom com at level 85,
        no associativity) : com_scope.

Inductive observation : Type :=
| OBranch (b : bool)
| OALoad (a : string) (i : nat)
| OAStore (a : string) (i : nat)
| ODiv (n1 n2: nat). (* <--- 新增 *)

Definition obs := list observation.

(** 我们在大步操作语义中添加一条产生 [ODiv] 观测的新规则：

               eval s e1 = n1     eval s e2 = n2
------------------------------------------------------------------ (CTE_Div)
<(s,m)> =[x := e1 div e2]=> <(x!->(n1/n2);s,m,[ODiv n1 n2])>

   形式化定义如下，其中仅最后一条规则是新增的：
*)

Reserved Notation
         "'<(' s , m ')>' '=[' c ']=>' '<(' s' , m' , os ')>'"
         (at level 40, c custom com at level 99,
          s constr, m constr, s' constr, m' constr at next level).

Inductive cteval : com -> state -> mem -> state -> mem -> obs -> Prop :=
  | CTE_Skip : forall s m,
      <(s , m)> =[ skip ]=> <(s, m, [])>
  | CTE_Asgn  : forall s m e n x,
      eval s e = n ->
      <(s, m)> =[ x := e ]=> <(x !-> n; s, m, [])>
  | CTE_Seq : forall c1 c2 s m s' m' s'' m'' os1 os2,
      <(s, m)> =[ c1 ]=> <(s', m', os1)>  ->
      <(s', m')> =[ c2 ]=> <(s'', m'', os2)> ->
      <(s, m)>  =[ c1 ; c2 ]=> <(s'', m'', os1++os2)>
  | CTE_If : forall s m s' m' be c1 c2 os1,
      let c := if not_zero (eval s be) then c1 else c2 in
      <(s, m)> =[ c ]=> <(s', m', os1)> ->
      <(s, m)> =[ if be then c1 else c2 end]=>
      <(s', m', [OBranch (not_zero (eval s be))] ++ os1)>
  | CTE_While : forall b s m s' m' os c,
      <(s,m)> =[ if b then (c; while b do c end) else skip end ]=>
        <(s', m', os)> ->
      <(s,m)> =[ while b do c end ]=> <(s', m', os)>
  | CTE_ALoad : forall s m x a ie i,
      eval s ie = i ->
      i < length (m a) ->
      <(s, m)> =[ x <- a[ie] ]=> <(x !-> (m a).[i]; s, m, [OALoad a i])>
  | CTE_AStore : forall s m a ie i e n,
      eval s e = n ->
      eval s ie = i ->
      i < length (m a) ->
      <(s, m)> =[ a[ie] <- e ]=> <(s, a !-> (m a).[i <- n]; m, [OAStore a i])>
  | CTE_Div : forall s m e1 n1 e2 n2 x, (* <--- 新增 *)
      eval s e1 = n1 ->
      eval s e2 = n2 ->
      <(s, m)> =[ x := e1 div e2  ]=> <(x !-> (n1 / n2)%nat; s, m, [ODiv n1 n2] )>

  where "<( s , m )> =[ c ]=> <( s' , m' , os )>" := (cteval c s m s' m' os).

Hint Constructors cteval : core.

(** **** 练习： 1 star，标准 (cct_well_typed_div)

    为下方的 [cct_well_typed] 添加一条新的除法定型规则。
    你的规则应当防止通过观测泄漏机密的除法操作数。 *)

Reserved Notation "L ';;' LA '|-ct-' c" (at level 40).

Inductive cct_well_typed (L LA:label_map) : com -> Prop :=
  | CCT_Skip :
      L ;; LA |-ct- <{{ skip }}>
  | CCT_Asgn : forall X e l,
      L |- e \in l ->
      can_flow l (L X) = true ->
      L ;; LA |-ct- <{{ X := e }}>
  | CCT_Seq : forall c1 c2,
      L ;; LA |-ct- c1 ->
      L ;; LA |-ct- c2 ->
      L ;; LA |-ct- <{{ c1 ; c2 }}>
  | CCT_If : forall b c1 c2,
      L |- b \in public ->
      L ;; LA |-ct- c1 ->
      L ;; LA |-ct- c2 ->
      L ;; LA |-ct- <{{ if b then c1 else c2 end }}>
  | CCT_While : forall b c1,
      L |- b \in public ->
      L ;; LA |-ct- c1 ->
      L ;; LA |-ct- <{{ while b do c1 end }}>
  | CCT_ALoad : forall x a i,
      L |- i \in public ->
      can_flow (LA a) (L x) = true ->
      L ;; LA |-ct- <{{ x <- a[i] }}>
  | CCT_AStore : forall a i e l,
      L |- i \in public ->
      L |- e \in l ->
      can_flow l (LA a) = true ->
      L ;; LA |-ct- <{{ a[i] <- e }}>
(* 在这里填写 *)
   (* <--- 在此添加新的定型规则 *)
  where "L ;; LA '|-ct-' c" := (cct_well_typed L LA c).
(* 不要修改下面这行： *)
Definition manual_grade_for_cct_well_typed_div : option (nat*string) := None.
(** [] *)

Hint Constructors cct_well_typed : core.

(** **** 练习： 2 stars，标准 (cct_well_typed_div_noninterferent)

    将「良型蕴含非干扰性」的证明扩展至 [div] 情况。 *)

Theorem cct_well_typed_div_noninterferent :
  forall L LA c s1 s2 m1 m2 s1' s2' m1' m2' os1 os2,
  L ;; LA |-ct- c ->
  pub_equiv L s1 s2 ->
  pub_equiv LA m1 m2 ->
  <(s1, m1)> =[ c ]=> <(s1', m1', os1)> ->
  <(s2, m2)> =[ c ]=> <(s2', m2', os2)> ->
  pub_equiv L s1' s2' /\ pub_equiv LA m1' m2'.
Proof.
  intros L LA c s1 s2 m1 m2 s1' s2' m1' m2' os1 os2
    Hwt Heq Haeq Heval1 Heval2.
  generalize dependent s2'. generalize dependent s2.
  generalize dependent m2'. generalize dependent m2.
  generalize dependent os2.
  induction Heval1;
    intros os2' m2 Haeq m2' s2 Heq s2' Heval2;
    inversion Heval2; inversion Hwt; subst.
  - split; auto.
  - split; auto. destruct l.
    + rewrite (noninterferent_exp Heq H10).
      eapply pub_equiv_update_public; auto.
    + apply can_flow_secret_l in H11.
      eapply pub_equiv_update_secret; auto.
  - edestruct IHHeval1_2; eauto.
    + eapply IHHeval1_1; eauto.
    + eapply IHHeval1_1; eauto.
  - eapply IHHeval1; eauto.
    + subst c. destruct (eval s be); simpl; auto.
    + subst c c4.
      rewrite (noninterferent_exp Heq H11); eauto.
  - eapply IHHeval1; eauto.
  - split; eauto.
    erewrite noninterferent_exp; eauto.
    destruct (LA a) eqn:LAa.
    + eapply pub_equiv_update_public; auto.
      eapply Haeq in LAa. rewrite LAa. reflexivity.
    + apply can_flow_secret_l in H15.
      eapply pub_equiv_update_secret; auto.
  - split; eauto.
    destruct (LA a) eqn:LAa; simpl in *.
    + eapply Haeq in LAa. rewrite LAa.
      destruct l; [|discriminate].
      eapply pub_equiv_update_public; auto.
      repeat erewrite (noninterferent_exp Heq); auto.
    + eapply pub_equiv_update_secret; auto.
(* 在这里填写 *) Admitted.
(** [] *)

(** 我们需要为新的命令定义重新定义 [cct_secure]： *)
Definition cct_secure L LA c :=
  forall s1 s2 m1 m2 s1' s2' m1' m2' os1 os2,
    pub_equiv L s1 s2 ->
    pub_equiv LA m1 m2 ->
    <(s1, m1)> =[ c ]=> <(s1', m1', os1)> ->
    <(s2, m2)> =[ c ]=> <(s2', m2', os2)> ->
    os1 = os2.

(** **** 练习： 2 stars，标准 (cct_well_typed_div_secure)

    重新证明该类型系统的 CCT 安全性。提示：若该证明无法顺利完成，你可能需要回头修正
    你的除法规则。 *)
Theorem cct_well_typed_div_secure : forall L LA c,
  L ;; LA |-ct- c ->
  cct_secure L LA c.
Proof.
  unfold cct_secure.
  intros L LA c Hwt s1 s2 m1 m2 s1' s2' m1' m2' os1 os2
    Heq Haeq Heval1 Heval2.
  generalize dependent s2'. generalize dependent s2.
  generalize dependent m2'. generalize dependent m2.
  generalize dependent os2.
  induction Heval1; intros os2' a2 Haeq a2' s2 Heq s2' Heval2;
    inversion Heval2; inversion Hwt; subst.
  - reflexivity.
  - reflexivity.
  - erewrite IHHeval1_2; [erewrite IHHeval1_1 | | | |];
      try reflexivity; try eassumption.
    + eapply cct_well_typed_div_noninterferent with (c:=c1); eauto.
    + eapply cct_well_typed_div_noninterferent with (c:=c1); eauto.
  - rewrite (noninterferent_exp Heq H11).
    f_equal; auto. eapply IHHeval1; eauto.
    + subst c. destruct (eval s be); simpl; auto.
    + subst c c4.
      rewrite (noninterferent_exp Heq H11); eauto.
  - eapply IHHeval1; eauto.
  - f_equal. f_equal. eapply noninterferent_exp; eassumption.
  - f_equal. f_equal. eapply noninterferent_exp; eassumption.
  (* 在这里填写 *) Admitted.
(** [] *)
End Div.

(* ################################################################# *)
(** * 推测常量时间 *)

(** 本章的第二部分基于 Spectre Declassified 论文 [Shivakumar et al 2023a] (in Bib.v) 的简化
    版本（例如不含降级）。与该论文一样，我们仅关注一类称为 Spectre v1
    [Kocher et al 2019] (in Bib.v) 的推测执行攻击。 *)

(* ================================================================= *)
(** ** CCT 程序在推测执行下可能不安全 *)

(** 下方代码中出现的所有变量和数组（[X]、[Y]、[AP]）都是【公开】的，因此这段代码遵守
    CCT 规范；但在推测执行下，它却并不安全。 *)

Definition spec_insecure_prog :=
  <{{ if Y < 3 then (* <- 当 Y >= 3 时，该检查可能发生错误推测！ *)
        X <- AP[Y]; (* <- 推测性的越界访问将【一个机密值】加载到公开变量 X 中 *)
        if X <= 5   (* <- 推测性地泄漏 X *)
        then X := 5
        else skip end
      else skip end }}> .

(** 公开数组 [AP] 的大小为 [3]，且我们检查了索引是否越界，但现代处理器仍可能预测
    [Y < 3] 为真，并在 [Y >= 3] 的情况下提前开始执行 then 分支。假设我们还存在一个
    机密数组 [AS]，尽管代码中甚至没有提及它，其内容仍可能在推测执行下被泄漏。 *)

Example spec_insecure_prog_is_ct_well_typed :
  LXYZpub ;; LAPpub |-ct- spec_insecure_prog.
Proof. apply cct_typechecker_sound. reflexivity. Qed.

(** 以下是这个例子的一个更贴近现实的版本： *)

Definition spec_insecure_prog_2 :=
  <{{ X := 0;
      Y := 0;
      while Y < 3 do
        Z <- AP[Y];
        X := X + Z;
        Y := Y + 1
      end;
      if X <= 5 then X := 5 else skip end }}> .

Example spec_insecure_prog_2_is_ct_well_typed :
  LXYZpub ;; LAPpub |-ct- spec_insecure_prog_2.
Proof. apply cct_typechecker_sound. reflexivity. Qed.

(** 程序中提及的所有变量和数组同样都是公开的，因此该程序也遵守 CCT 规范，但在推测
    执行下同样不安全。 *)

(** 我们将在本章末尾回到这个更贴近现实的程序，并证明它确实是不安全的。 *)

(* ================================================================= *)
(** ** 推测语义 *)

(** 为了推理针对此类 Spectre v1 攻击的安全性，我们将引入一种【推测语义|Speculative
    Semantics】。该语义使用与前文相同的 CCT 观测（[OBranch]、[OALoad] 和 [OAStore]）
    来对泄漏建模。 *)

(** 更有趣的是，为了对推测执行建模，我们在语义中加入了由攻击者提供的【指示|Direction】，
    用以控制推测行为： *)

Inductive direction :=
| DStep  (* 攻击者选择正确的分支 *)
| DForce (* 攻击者强迫我们走错误的分支 *)
| DLoad (a : string) (i : nat)   (* 用于推测性的越界数组读取 *)
| DStore (a : string) (i : nat). (* 攻击者选择数组与索引 *)

Definition dirs := list direction.

(** 这为我们提供了一个非常高层的推测模型，抽象掉了编译器、分支预测器、内存布局、推测
    窗口、回滚等底层细节，同时力求过近似攻击者的能力。

    这正是 Jasmin 语言所采用的推测模型。 *)

(** 相比于以观测作为输出的 CCT 语义，我们现在将指示作为输入加入到求值判断中，并追踪一个
    【错误推测位|Misspeculation Bit】 [b]。 *)

(**

  ----------------------------------------- (Spec_Skip)
  <(s,m,b,[])> =[skip]=> <(s,m,b,[])>

                 eval s e = n
   ----------------------------------------------- (Spec_Asgn)
   <(s,m,b,[])> =[x:=e]=> <(x!->n;s,m,b,[])>

     <(s,m,b,ds1)> =[c1]=> <(s',m',b',os1)>
   <(s',m',b',ds2)> =[c2]=> <(s'',m'',b'',os2)>
------------------------------------------------------------ (Spec_Seq)
<(s,m,b,ds1++ds2)> =[c1;c2]=> <(s'',m'',b'',os1++os2)>

  <(s,m,b,ds)> =[ if be then (c; while be do c end)
                        else skip end ]=> <(s',m',b',os)>
----------------------------------------------------------- (Spec_While)
<(s,m,b,ds)> =[ while be do c end ]=> <(s',m',b',os)>

*)

(** 若攻击者发出 [DStep] 指示，则与此前一样执行正确的 if 分支：

   let c := if not_zero (eval s be) then c1 else c2 in
       <(s,m,b,ds)> =[ c ]=> <(s',m',b',os1)>
 ---------------------------------------------------------- (Spec_If)
 <(s,m,b, DStep::ds)> =[ if be then c1 else c2 end ]=>
   <(s',m',b', [OBranch (not_zero (eval s be))]++os1)>
*)

(** 若攻击者发出 [DForce] 指示，则执行错误的 if 分支：

   let c := if not_zero (eval s be) then c2 else c1 in
     <(s,m,true,ds)> =[ c ]=> <(s',m',true,os1)>
---------------------------------------------------------- (Spec_If_F)
<(s,m,b, DForce::ds)> =[ if be then c1 else c2 end ]=>
  <(s',m',true, [OBranch (not_zero (eval s be))]++os1)>

    在发生此类【错误推测|Misspeculation】时，我们还将 [b] 置为 [true]。
*)

(** 若攻击者发出 [DStep]，则与此前一样从正确数组（[a]）的正确索引（[i]）处加载：

      eval s ie = i      i < length(m a)
 ------------------------------------------ (Spec_ALoad)
 <(s, m, b, [DStep])> =[ x <- a[ie] ]=>
 <(x !-> (m a).[i]; s, m, b, [OALoad a i])>
*)

(** 若我们已经处于错误推测状态（[b=true]）且本次加载越界，攻击者还可以发出
    [DLoad a' i']，随后我们便从数组 [a'] 的位置 [i'] 处加载数据：

eval s ie = i   i >= length(m a)   i' < length(m a')
---------------------------------------------------- (Spec_ALoad_U)
  <(s, m, true, [DLoad a' i'])> =[ x <- a[ie] ]=>
  <(x !-> (m a').[i']; s, m, true, [OALoad a i])>
*)

(** 存储规则与加载规则非常相似：

 eval s e = n    eval s ie = i    i < length(m a)
----------------------------------------------------------- (Spec_AStore)
    <(s, m, b, [DStep])> =[ a[ie] <- e ]=>
    <(s, a !-> (m a).[i <- n]; m, b, [OAStore a i])>

        eval s e = n     eval s ie = i
      i >= length(m a)   i' < length(m a')
----------------------------------------------------------- (Spec_AStore_U)
 <(s, m, true, [DStore a' i'])> =[ a[ie] <- e ]=>
 <(s, a' !-> (m a').[i' <- n]; m, true, [OAStore a i])>
*)

(** 这些数组访问规则抽象掉了数组在底层内存中的实际布局，同时过近似了攻击者的能力。 *)

(** 越界存储允许攻击者将机密信息写入公开数组，从而使后续即使是边界内的公开加载也能
    读出机密信息。 *)

Definition spec_insecure_store_then_load :=
  <{{ if Y < 2 then (* <- 当 Y >= 2 时，该检查可能发生错误推测！ *)
        AS[Y] <- W; (* <- 推测性的越界存储可将机密值 W 写入公开数组 AP 的索引 0 处 *)
        X <- AP[0]; (* <- 随后这次边界内的公开加载会将机密值读入 X *)
        if X <= 5 then X := 5 else skip end (* <- 推测性地泄漏 X *)
      else skip end }}>.

(** 推测语义的形式化定义如下： *)

Reserved Notation
  "'<(' s , m , b , ds ')>' '=[' c ']=>' '<(' s' , m' , bb , os ')>'"
  (at level 40, c custom com at level 99,
   s constr, m constr, s' constr, m' constr at next level).

Inductive spec_eval : com -> state -> mem -> bool -> dirs ->
                             state -> mem -> bool -> obs -> Prop :=
  | Spec_Skip : forall s m b,
      <(s, m, b, [])> =[ skip ]=> <(s, m, b, [])>
  | Spec_Asgn  : forall s m b e n x,
      eval s e = n ->
      <(s, m, b, [])> =[ x := e ]=> <(x !-> n; s, m, b, [])>
  | Spec_Seq : forall c1 c2 s m b s' m' b' s'' m'' b'' os1 os2 ds1 ds2,
      <(s, m, b, ds1)> =[ c1 ]=> <(s', m', b', os1)>  ->
      <(s', m', b', ds2)> =[ c2 ]=> <(s'', m'', b'', os2)> ->
      <(s, m, b, ds1++ds2)>  =[ c1 ; c2 ]=> <(s'', m'', b'', os1++os2)>
  | Spec_If : forall s m b s' m' b' be c1 c2 os1 ds,
      let c := (if (not_zero (eval s be)) then c1 else c2) in
      <(s, m, b, ds)> =[ c ]=> <(s', m', b', os1)> ->
      <(s, m, b, DStep :: ds)> =[ if be then c1 else c2 end ]=>
      <(s', m', b', [OBranch (not_zero (eval s be))] ++ os1)>
  | Spec_If_F : forall s m b s' m' be c1 c2 os1 ds,
      let c := (if (not_zero (eval s be)) then c2 else c1) in
      (* ^- 分支互换 *)
      <(s, m, true, ds)> =[ c ]=> <(s', m', true, os1)> ->
      <(s, m, b, DForce :: ds)> =[ if be then c1 else c2 end ]=>
      <(s', m', true, [OBranch (not_zero (eval s be))] ++ os1)>
  | Spec_While : forall be s m b ds s' m' b' os c,
      <(s, m, b, ds)> =[ if be then (c; while be do c end) else skip end ]=>
      <(s', m', b', os)> ->
      <(s, m, b, ds)> =[ while be do c end ]=> <(s', m', b', os)>
  | Spec_ALoad : forall s m b x a ie i,
      eval s ie = i ->
      i < length (m a) ->
      <(s, m, b, [DStep])> =[ x <- a[ie] ]=>
      <(x !-> (m a).[i]; s, m, b, [OALoad a i])>
  | Spec_ALoad_U : forall s m x a ie i a' i',
      eval s ie = i ->
      i >= length (m a) ->
      i' < length (m a') ->
      <(s, m, true, [DLoad a' i'])> =[ x <- a[ie] ]=>
      <(x !-> (m a').[i']; s, m, true, [OALoad a i])>
  | Spec_AStore : forall s m b a ie i e n,
      eval s e = n ->
      eval s ie = i ->
      i < length (m a) ->
      <(s, m, b, [DStep])> =[ a[ie] <- e ]=>
      <(s, a !-> (m a).[i <- n]; m, b, [OAStore a i])>
  | Spec_AStore_U : forall s m a ie i e n a' i',
      eval s e = n ->
      eval s ie = i ->
      i >= length (m a) ->
      i' < length (m a') ->
      <(s, m, true, [DStore a' i'])> =[ a[ie] <- e ]=>
      <(s, a' !-> (m a').[i' <- n]; m, true, [OAStore a i])>

  where "<( s , m , b , ds )> =[ c ]=> <( s' , m' , bb , os )>" :=
    (spec_eval c s m b ds s' m' bb os).

Hint Constructors spec_eval : core.



(* ================================================================= *)
(** ** 推测语义的结构性质 *)

(** 作为热身，我们形式化推测语义的几条结构性质： *)

(** **** 练习： 1 star，标准 (speculation_bit_monotonic) *)

(** 如前所述，我们的推测语义处于很高层次，无需处理检测错误推测与回滚。因此，在我们的
    语义中，一旦错误推测位被置为 true，就会一直保持为 true： *)

Lemma speculation_bit_monotonic :
  forall c s a b ds s' a' b' os,
  <(s, a, b, ds)> =[ c ]=> <(s', a', b', os)> ->
  b = true ->
  b' = true.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 反过来，错误推测不会凭空发生：若一次执行开始时错误推测位未置位，结束时却被置位，
    则攻击者必然传入了 [DForce] 指示。 *)

Lemma speculation_needs_force :
  forall c s a b ds s' a' b' os,
  <(s, a, b, ds)> =[ c ]=> <(s', a', b', os)> ->
  b = false ->
  b' = true ->
  In DForce ds.
Proof.
  intros c s a b ds s' a' b' os Heval Hb Hb'.
  induction Heval; subst; simpl; eauto; try discriminate.
  apply in_or_app. destruct b'; eauto.
Qed.

(** 若不发生推测（即所有指示均为 [DStep] 且错误推测标志初始为 [false]），我们可以从
    [spec_eval] 恢复出顺序执行。 *)

Definition seq_spec_eval (c :com) (s :state) (m :mem)
    (s' :state) (m' :mem) (os :obs) : Prop :=
  exists ds, (forall d, In d ds -> d = DStep) /\
    <(s, m, false, ds)> =[ c ]=> <(s', m', false, os)>.

(** 我们证明这个新的顺序执行定义与旧的 [cteval] 等价。 *)

Lemma cteval_equiv_seq_spec_eval : forall c s m s' m' os,
  seq_spec_eval c s m s' m' os <-> <(s, m)> =[ c ]=> <(s', m', os)>.
Proof.
  intros c s m s' m' os. unfold seq_spec_eval. split; intros H.
  - (* -> *)
    destruct H as [ds [Hstep Heval]].
    induction Heval; try (now econstructor; eauto).
    + (* Spec_Seq *)
      eapply CTE_Seq.
      * eapply IHHeval1. intros d HdIn.
        assert (L: In d ds1 \/ In d ds2) by (left; assumption).
        eapply in_or_app in L. eapply Hstep in L. assumption.
      * eapply IHHeval2. intros d HdIn.
        assert (L: In d ds1 \/ In d ds2) by (right; assumption).
        eapply in_or_app in L. eapply Hstep in L. assumption.
    + (* Spec_If *)
      eapply CTE_If. destruct (eval s be) eqn:Eqbe.
      * eapply IHHeval. intros d HdIn.
        apply (in_cons DStep d) in HdIn.
        apply Hstep in HdIn. assumption.
      * eapply IHHeval. intros d HdIn.
        apply (in_cons DStep d) in HdIn.
        apply Hstep in HdIn. assumption.
    + (* Spec_IF_F；矛盾 *)
      exfalso.
      assert (L: ~(DForce = DStep)) by discriminate.
      apply L. apply (Hstep DForce). apply in_eq.
    + (* Spec_ALoad_U；矛盾 *)
      exfalso.
      assert (L: ~(DLoad a' i' = DStep)) by discriminate.
      apply L. apply (Hstep (DLoad a' i')). apply in_eq.
    + (* Spec_AStore_U；矛盾 *)
      exfalso.
      assert (L: ~(DStore a' i' = DStep)) by discriminate.
      apply L. apply (Hstep (DStore a' i')). apply in_eq.
  - (* <- *)
    induction H.
    + (* CTE_Skip *)
      exists []; split; [| eapply Spec_Skip].
      simpl. intros d Contra; destruct Contra.
    + (* CTE_Asgn *)
      exists []; split; [| eapply Spec_Asgn; assumption].
      simpl. intros d Contra; destruct Contra.
    + (* CTE_Seq *)
      destruct IHcteval1 as [ds1 [Hds1 Heval1]].
      destruct IHcteval2 as [ds2 [Hds2 Heval2]].
      exists (ds1 ++ ds2). split; [| eapply Spec_Seq; eassumption].
      intros d HdIn. apply in_app_or in HdIn.
      destruct HdIn as [Hin1 | Hin2].
      * apply Hds1 in Hin1. assumption.
      * apply Hds2 in Hin2. assumption.
    + (* CTE_If *)
      destruct IHcteval as [ds [Hds Heval]].
      exists (DStep :: ds). split.
      * intros d HdIn. apply in_inv in HdIn.
        destruct HdIn as [Heq | HIn];
          [symmetry; assumption | apply Hds; assumption].
      * subst c. eapply Spec_If. eauto.
    + (* CTE_While *)
      destruct IHcteval as [ds [Hds Heval]].
      exists ds. split; [assumption |].
      eapply Spec_While; assumption.
    + (* CTE_ALoad *)
      exists [DStep]. split.
      * simpl. intros d HdIn.
        destruct HdIn as [Heq | Contra]; [| destruct Contra].
        symmetry. assumption.
      * eapply Spec_ALoad; assumption.
    + (* CTE_AStore *)
      exists [DStep]. split.
      * simpl. intros d HdIn.
        destruct HdIn as [Heq | Contra]; [| destruct Contra].
        symmetry. assumption.
      * eapply Spec_AStore; assumption.
Qed.

(** **** 练习： 1 star，标准 (ct_well_typed_seq_spec_eval_ct_secure)

    利用这一等价性，将我们此前的安全性定理迁移到推测语义上：CCT 良型程序从公开等价的
    状态与内存出发的任意两次顺序执行都会产生相同的观测。注意，该命题本质上就是
    [cct_secure]，只是改用新推测语义下的顺序执行。提示：该推论是我们上面已证结果的
    直接推论。 *)

Corollary ct_well_typed_seq_spec_eval_ct_secure :
  forall L LA c s1 s2 m1 m2 s1' s2' m1' m2' os1 os2,
  L ;; LA |-ct- c ->
  pub_equiv L s1 s2 ->
  pub_equiv LA m1 m2 ->
  seq_spec_eval c s1 m1 s1' m1' os1 ->
  seq_spec_eval c s2 m2 s2' m2' os2 ->
  os1 = os2.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 推测常量时间安全性定义 *)

(** 推测常量时间安全性的定义与 CCT 安全性非常相似，只是应用在推测语义上，且两次执行接收
    相同的指示列表 [ds]： *)

Definition spec_ct_secure L LA c :=
  forall s1 s2 m1 m2 s1' s2' m1' m2' b1' b2' os1 os2 ds,
    pub_equiv L s1 s2 ->
    pub_equiv LA m1 m2 ->
    <(s1, m1, false, ds)> =[ c ]=> <(s1', m1', b1', os1)> ->
    <(s2, m2, false, ds)> =[ c ]=> <(s2', m2', b2', os2)> ->
    os1 = os2.

(** 我们可以用该定义证明第一个示例在推测执行下不安全： *)

Print spec_insecure_prog. (* [[
= <{{ if Y < 3 then
        X <- AP[Y];
        if X <= 5 then X := 5 else skip end
      else skip end }}> ]]
*)

(** 为此，我们构造一个反例：攻击者选择越界索引 [Y = 3]，并传入指示列表
    [[DForce; DLoad AS 0; DStep]]。这会使两次执行从机密数组 [AS] 的索引 [0] 处为 [X]
    加载不同的值。若 [AS[0]] 中的两个不同值选取得当（例如第一次执行中 [4 <= 5]，第二次
    执行中 [7 > 5]），便会产生两个不同的观测：
    - [[OBranch false; OALoad AP 3; OBranch true]] 与
    - [[OBranch false; OALoad AP 3; OBranch false]]。 *)

Example spec_insecure_prog_is_spec_insecure :
  ~(spec_ct_secure LXYZpub LAPpub spec_insecure_prog).
Proof.
  unfold spec_insecure_prog. intros Hcs.
  remember (Y!-> 3; __ !-> 0) as s.
  remember (AP!-> [0;1;2]; AS!-> [4;1]; __ !-> []) as m1.
  remember (AP!-> [0;1;2]; AS!-> [7;1]; __ !-> []) as m2.
  remember (DForce :: [DLoad AS 0] ++ [DStep]) as ds.
  assert (Heval1:
            <(s, m1, false, ds )> =[ spec_insecure_prog ]=>
            <( X!-> 5; X!-> 4; s, m1, true,
               [OBranch false] ++ [OALoad AP 3] ++ [OBranch true] ++ [])>).
  { unfold spec_insecure_prog; subst.
    eapply Spec_If_F. eapply Spec_Seq.
    - eapply Spec_ALoad_U; simpl; eauto.
    - eapply Spec_If; simpl; auto. }
  assert (Heval2:
            <(s, m2, false, ds )> =[ spec_insecure_prog ]=>
            <( X!-> 7; s, m2, true,
               [OBranch false] ++ [OALoad AP 3] ++ [OBranch false] ++ [])>).
  { unfold spec_insecure_prog; subst.
    eapply Spec_If_F. eapply Spec_Seq.
    - eapply Spec_ALoad_U; simpl; eauto.
    - eapply Spec_If; simpl; auto. }
  subst. eapply Hcs in Heval1.
  + eapply Heval1 in Heval2. discriminate.
  + eapply pub_equiv_refl.
  + apply pub_equiv_update_public; auto.
    apply pub_equiv_update_secret; auto.
    apply pub_equiv_refl.
Qed.

(** 类似的反例也可以用来证明 [spec_insecure_store_then_load] 在推测执行下不安全。 *)

Print spec_insecure_store_then_load. (* [[
= <{{ if Y < 2 then
        AS[Y] <- W;
        X <- AP[0];
        if X <= 5 then X := 5 else skip end
      else skip end }}> ]]
*)

(** 这一次，攻击者选择越界索引 [Y = 2]（回顾 [AS] 的大小为 2），并传入指示列表
    [[DForce; DStore AP 0; DStep; DStep]]。指示 [DStore AP 0] 会重定向越界存储，将
    [W] 的机密值写入 [AP[0]]，随后的边界内加载便会从中读出该值，使最后的分支观测再次
    泄漏机密。 *)

Example spec_insecure_store_then_load_is_spec_insecure :
  ~(spec_ct_secure LXYZpub LAPpub spec_insecure_store_then_load).
Proof.
  unfold spec_insecure_store_then_load. intros Hcs.
  remember (W!-> 4; Y!-> 2; __ !-> 0) as s1.
  remember (W!-> 7; Y!-> 2; __ !-> 0) as s2.
  remember (AP!-> [0;1;2]; AS!-> [4;1]; __ !-> []) as m.
  remember (DForce :: [DStore AP 0] ++ [DStep] ++ [DStep]) as ds.
  assert (Heval1:
            <(s1, m, false, ds )> =[ spec_insecure_store_then_load ]=>
            <( X!-> 5; X!-> 4; s1, AP!-> [4;1;2]; m, true,
               [OBranch false] ++ [OAStore AS 2] ++ [OALoad AP 0]
                 ++ [OBranch true] ++ [])>).
  { unfold spec_insecure_store_then_load; subst.
    eapply Spec_If_F. eapply Spec_Seq.
    - eapply Spec_AStore_U; simpl; eauto.
    - eapply Spec_Seq.
      + eapply Spec_ALoad; simpl; eauto.
      + eapply Spec_If; simpl; auto. }
  assert (Heval2:
            <(s2, m, false, ds )> =[ spec_insecure_store_then_load ]=>
            <( X!-> 7; s2, AP!-> [7;1;2]; m, true,
               [OBranch false] ++ [OAStore AS 2] ++ [OALoad AP 0]
                 ++ [OBranch false] ++ [])>).
  { unfold spec_insecure_store_then_load; subst.
    eapply Spec_If_F. eapply Spec_Seq.
    - eapply Spec_AStore_U; simpl; eauto.
    - eapply Spec_Seq.
      + eapply Spec_ALoad; simpl; eauto.
      + eapply Spec_If; simpl; auto. }
  subst. eapply Hcs in Heval1.
  + eapply Heval1 in Heval2. discriminate.
  + apply pub_equiv_update_secret; auto. apply pub_equiv_refl.
  + apply pub_equiv_refl.
Qed.

(* ================================================================= *)
(** ** 选择性 SLH 变换 *)

(** 那么，如何使 CCT 程序在推测执行攻击下保持安全呢？事实证明，只需做两件事即可保护
    此类程序免受 Spectre v1 攻击：
    - 使用常量时间条件表达式追踪一个【错误推测标志|Misspeculation Flag】；
    - 利用该标志对错误推测期间的公开加载值进行掩码处理。

    我们将其实现为一种【选择性推测加载加固|Selective Speculative Load Hardening】
    （选择性 SLH）变换，并将证明它能为所有 CCT 良型程序保证推测常量时间安全性。

    这种 SLH 变换之所以是「选择性」的，是因为它只掩码【公开】加载。LLVM 中曾发明过
    一种非选择性的 SLH 变换 [Carruth 2018] (in Bib.v)，但其实现复杂得多，也不够系统严谨。 *)

(** 我们使用一个新变量来追踪是否发生了错误推测： *)
Definition msf : string := "msf". (* 错误推测标志变量 *)

(** 下方的 [sel_slh] 变换保证变量 [msf] 等于 [1] 当且仅当执行正处于错误推测
    状态：在每个分支处，一个常量时间条件表达式会在所走分支与分支条件不一致时将 [msf]
    置为 [1]，否则保持 [msf] 不变。随后该标志用于掩码对【公开】变量的加载：在每次此类
    加载之后，另一条常量时间条件表达式会在 [msf] 记录发生错误推测时将加载值覆写为
    [0]，从而使推测性加载的机密值绝不会流入公开变量： *)

Fixpoint sel_slh (L:label_map) (c:com) :=
  match c with
  | <{{if be then c1 else c2 end}}> =>
      <{{if be then msf := (be ? msf : 1); (* <- 追踪标志 *)
                    sel_slh L c1
               else msf := (be ? 1 : msf); (* <- 追踪标志 *)
                    sel_slh L c2 end}}>
  | <{{while be do c end}}> =>
      <{{while be do
           msf := (be ? msf : 1); (* <- 追踪标志 *)
           sel_slh L c end;
         msf := (be ? 1 : msf)}}> (* <- 追踪标志 *)
  | <{{x <- a[i]}}> =>
      if L x =? public
      then <{{x <- a[i]; (* ↓ 掩码公开加载值 *)
              x := (msf <> 0) ? 0 : x}}>
      else <{{x <- a[i]}}>
  | <{{c1; c2}}> => <{{sel_slh L c1; sel_slh L c2}}>
  | _ => c
  end.

(** 我们可以用 [sel_slh] 加固我们的推测不安全示例程序，先从第一个示例开始： *)

Print spec_insecure_prog. (* [[
= <{{ if Y < 3 then
        X <- AP[Y];
        if X <= 5 then X := 5 else skip end
      else skip end }}> ]]
*)

Definition sel_slh_spec_insecure_prog :=
<{{ if Y < 3 then
      msf := ((Y < 3) ? msf : 1);
      (X <- AP[Y]; X := (msf <> 0) ? 0 : X);
      if X <= 5 then
        msf := ((X <= 5) ? msf : 1);
        X := 5
      else msf := ((X <= 5) ? 1 : msf); skip end
    else msf := ((Y < 3) ? 1 : msf); skip end }}>.

Lemma sel_slh_spec_insecure_prog_check:
  sel_slh LXYZpub spec_insecure_prog = sel_slh_spec_insecure_prog.
Proof. reflexivity. Qed.

(** 当第一个条件 [if Y < 3] 发生错误推测时，该变换会检测到错误推测并将 [msf]
    （错误推测标志）置为 [1]。随后，尽管越界访问 [X <- AP[Y]] 会把机密值加载到 [X]
    中，紧随其后的掩码代码 [X := (msf <> 0) ? 0 : X] 会立即将其覆写为 0。因此，后续
    所有操作（如 [if X <= 5]）使用的都只是被掩码后的值 [0]，而非真正的机密。 *)

(** **** 练习： 2 stars，标准 (sel_slh_store_then_load)

    显式写出 [sel_slh] 变换作用于 [spec_insecure_store_then_load] 示例后产生的程序。
    注意本题为人工评分：要获得分数，你必须仿照上方示例的风格【显式】写出变换后的程序。 *)

Definition sel_slh_spec_insecure_store_then_load : com
  (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

(** 用该变换检查你的定义；若你上面的定义正确，则可用 reflexivity 证明： *)

Lemma sel_slh_spec_insecure_store_then_load_check :
  sel_slh LXYZpub spec_insecure_store_then_load
  = sel_slh_spec_insecure_store_then_load.
Proof.
  (* 在这里填写 *) Admitted.
(* 不要修改下面这行： *)
Definition manual_grade_for_sel_slh_store_then_load : option (nat*string) := None.
(** [] *)

(* ================================================================= *)
(** ** 证明 [sel_slh] 安全性的主要思路：使用理想语义 *)

(** 为证明 [sel_slh] 的安全性，Spectre Declassified 引入了一种【理想语义|Ideal
    Semantics】，以更抽象的方式刻画选择性推测加载加固。整个证明工作分解为两部分：
    - 针对理想语义的推测常量时间安全性证明；
    - 针对 [sel_slh] 变换的编译器正确性证明，将按理想语义执行的源程序对应到按推测语义
      执行的目标程序。
 *)

(** 更具体地说，直观上我们想要证明：

forall L LA c, L;;LA |-ct- c -> spec_ct_secure L LA (sel_slh L c),

    其结论展开如下：
<<
forall s1 s2 m1 m2 s1' s2' m1' m2' b1' b2' os1 os2 ds,
  pub_equiv L s1 s2 ->
  pub_equiv LA m1 m2 ->
  <(s1,m1,false,ds)> =[ sel_slh L c ]=> <(s1',m1',b1',os1)> ->
  <(s2,m2,false,ds)> =[ sel_slh L c ]=> <(s2',m2',b2',os2)> ->
  os1 = os2

    编译器正确性使我们能够消去前提中的 [sel_slh L c]，转而得到理想语义下的一次执行：

  <(s,m,b,ds)> =[ sel_slh L c ]=> <(s',m',b',os)> ->
    L |-i <(s,m,b,ds)> =[ c ]=> <(msf!->s msf;s',m',b',os)>
*)

(** 需要注意的是，理想语义并不通过变量 [msf] 追踪错误推测，而是直接使用推测语义中的
    错误推测位进行掩码。这使理想语义得以保持简洁，随后我们在编译器正确性证明中证明
    [msf] 正确追踪了错误推测。 *)

(* ================================================================= *)
(** ** 理想语义定义 *)

(** 理想语义的所有规则都与推测语义相同，唯独数组加载规则在推测语义之上加入了 [sel_slh]
    所做的额外掩码：

      eval s ie = i      i < length(m a)
 ----------------------------------------------------- (Ideal_ALoad)
let v := if b && (L x =? public) then 0 else (m a).[i] in
L |-i <(s, m, b, [DStep])> =[ x <- a[ie] ]=>
      <(x !-> v; s, m, b, [OALoad a i])>
*)

(** [DLoad] 指示对应的规则十分相似，只是利用了该规则适用时必有 [b=true] 这一事实
    进行了特化：

eval s ie = i   i >= length(m a)   i' < length(m a')
------------------------------------------------------------ (Ideal_ALoad_U)
let v := if L x =? public then 0 else (m a').[i'] in
L |-i <(s, m, true, [DLoad a' i'])> =[ x <- a[ie] ]=>
      <(x !-> v; s, m, true, [OALoad a i])>
*)

(** 形式化定义如下： *)
Reserved Notation
  "L '|-i' '<(' s , m , b , ds ')>' '=[' c ']=>' '<(' s' , m' , bb , os ')>'"
  (at level 40, c custom com at level 99,
   s constr, m constr, s' constr, m' constr at next level).

Inductive ideal_eval (L:label_map) :
    com -> state -> mem -> bool -> dirs ->
           state -> mem -> bool -> obs -> Prop :=
  | Ideal_Skip : forall s m b,
      L |-i <(s, m, b, [])> =[ skip ]=> <(s, m, b, [])>
  | Ideal_Asgn  : forall s m b e n x,
      eval s e = n ->
      L |-i <(s, m, b, [])> =[ x := e ]=> <(x !-> n; s, m, b, [])>
  | Ideal_Seq : forall c1 c2 s m b s' m' b' s'' m'' b'' os1 os2 ds1 ds2,
      L |-i <(s, m, b, ds1)> =[ c1 ]=> <(s', m', b', os1)>  ->
      L |-i <(s', m', b', ds2)> =[ c2 ]=> <(s'', m'', b'', os2)> ->
      L |-i <(s, m, b, ds1++ds2)>  =[ c1 ; c2 ]=> <(s'', m'', b'', os1++os2)>
  | Ideal_If : forall s m b s' m' b' be c1 c2 os1 ds,
      let c := (if (not_zero (eval s be)) then c1 else c2) in
      L |-i <(s, m, b, ds)> =[ c ]=> <(s', m', b', os1)> ->
      L |-i <(s, m, b, DStep :: ds)> =[ if be then c1 else c2 end ]=>
        <(s', m', b', [OBranch (not_zero (eval s be))] ++ os1 )>
  | Ideal_If_F : forall s m b s' m' be c1 c2 os1 ds,
      let c := (if (not_zero (eval s be)) then c2 else c1) in
      (* ^- 分支互换 *)
      L |-i <(s, m, true, ds)> =[ c ]=> <(s', m', true, os1)> ->
      L |-i <(s, m, b, DForce :: ds)> =[ if be then c1 else c2 end ]=>
        <(s', m', true, [OBranch (not_zero (eval s be))] ++ os1)>
  | Ideal_While : forall be s m b ds s' m' b' os c,
      L |-i <(s, m, b, ds)> =[ if be then (c; while be do c end) else skip end ]=>
        <(s', m', b', os)> ->
      L |-i <(s, m, b, ds)> =[ while be do c end ]=> <(s', m', b', os)>
  | Ideal_ALoad : forall s m b x a ie i,
      eval s ie = i ->
      i < length (m a) ->
      let v := if b && (L x =? public) then 0 else (m a).[i] in
      L |-i <(s, m, b, [DStep])> =[ x <- a[ie] ]=>
        <(x !-> v; s, m, b, [OALoad a i])>
  | Ideal_ALoad_U : forall s m x a ie i a' i',
      eval s ie = i ->
      i >= length (m a) ->
      i' < length (m a') ->
      let v := if L x =? public then 0 else (m a').[i'] in
      L |-i <(s, m, true, [DLoad a' i'])> =[ x <- a[ie] ]=>
        <(x !-> v; s, m, true, [OALoad a i])>
  | Ideal_AStore : forall s m b a ie i e n,
      eval s e = n ->
      eval s ie = i ->
      i < length (m a) ->
      L |-i <(s, m, b, [DStep])> =[ a[ie] <- e ]=>
        <(s, a !-> (m a).[i <- n]; m, b, [OAStore a i])>
  | Ideal_AStore_U : forall s m a ie i e n a' i',
      eval s e = n ->
      eval s ie = i ->
      i >= length (m a) ->
      i' < length (m a') ->
      L |-i <(s, m, true, [DStore a' i'])> =[ a[ie] <- e ]=>
        <(s, a' !-> (m a').[i' <- n]; m, true, [OAStore a i])>

  where "L |-i <( s , m , b , ds )> =[ c ]=> <( s' , m' , bb , os )>" :=
    (ideal_eval L c s m b ds s' m' bb os).

Hint Constructors ideal_eval : core.

(* ================================================================= *)
(** ** 理想语义保证了推测常量时间安全性 *)

(** 我们证明理想语义为 CCT 良型程序保证了推测常量时间安全性：

    L ;; LA |-ct- c ->
    pub_equiv L s1 s2 ->
    pub_equiv LA m1 m2 ->
    L |-i <(s1, m1, false, ds)> =[ c ]=> <(s1', m1', b1', os1)> ->
    L |-i <(s2, m2, false, ds)> =[ c ]=> <(s2', m2', b2', os2)> ->
    os1 = os2.

    这一证明本身简单且标准。与我们此前对 CCT 和 CF 安全性的证明一样，这里同样依赖于
    一条【非干扰性|Noninterference】证明，而所有真正有趣的内容都发生在那里：
    - 首先，推测执行攻击所破坏的、以及掩码错误推测公开加载所修复的，正是非干扰性。
    - 此外，对于我们的理想语义，非干扰性证明需要对归纳假设做两处有趣的泛化。 *)

(** 泛化 1：我们还需要处理以 [b=true] 结束的执行，但在这种情况下我们无法保证数组状态
    公开等价，因为选择性 SLH 并不掩码错误推测的存储（出于效率考虑，且安全性并不需要）。
    这要求我们同样泛化命题中的 [pub_equiv LA m1 m2] 前提。 *)

(** 泛化 2：为了证明两次执行以锁步方式同步推进，证明不仅用到了 CCT 类型系统（不对机密
    做分支），还用到了两次执行接收相同指示这一事实。但该事实不能直接作为归纳假设：在
    顺序执行情况中，两次执行分别将其指示列表拆分为 [ds1++ds1'] 和 [ds2++ds2']，事先
    无法断定这两种拆分完全一致。因此归纳假设仅假定较弱的条件，即其中一个指示列表是另
    一个的前缀，而结论再恢复出两个列表实际上相等。 *)

(** 因此，我们泛化后的非干扰性命题如下：

    L ;; LA |-ct- c ->
    pub_equiv L s1 s2 ->
    (b = false -> pub_equiv LA m1 m2) ->         <-- 泛化 1
    (prefix ds1 ds2 \/ prefix ds2 ds1) ->        <-- 泛化 2
    L |-i <(s1, m1, b, ds1)> =[ c ]=> <(s1', m1', b1', os1)> ->
    L |-i <(s2, m2, b, ds2)> =[ c ]=> <(s2', m2', b2', os2)> ->
    pub_equiv L s1' s2' /\ b1' = b2' /\
      (b1' = false -> pub_equiv LA m1' m2') /\   <-- 泛化 1
      ds1 = ds2                                  <-- 泛化 2
*)

(** 有关此事的更多细节，请参阅下文 [ct_well_typed_ideal_noninterferent_general]
    的证明。 *)

(** 非干扰性的泛化需要对列表前缀进行推理，因此我们首先证明几条关于列表前缀的通用引理： *)

Definition prefix {X:Type} (xs ys : list X) : Prop :=
  exists zs, xs ++ zs = ys.

Lemma prefix_refl : forall {X:Type} {ds : list X},
  prefix ds ds.
Proof. intros X ds. exists []. apply app_nil_r. Qed.

Lemma prefix_nil : forall {X:Type} (ds : list X),
  prefix [] ds.
Proof. intros X ds. unfold prefix. eexists. simpl. reflexivity. Qed.

Lemma prefix_heads_and_tails : forall {X:Type} (h1 h2 : X) (t1 t2 : list X),
  prefix (h1::t1) (h2::t2) -> h1 = h2 /\ prefix t1 t2.
Proof.
  intros X h1 h2 t1 t2. unfold prefix. intros Hpre.
  destruct Hpre as [zs Hpre]; simpl in Hpre.
  inversion Hpre; subst. eauto.
Qed.

Lemma prefix_heads : forall {X:Type} (h1 h2 : X) (t1 t2 : list X),
  prefix (h1::t1) (h2::t2) -> h1 = h2.
Proof.
  intros X h1 h2 t1 t2 H. apply prefix_heads_and_tails in H; tauto.
Qed.

Lemma prefix_or_heads : forall {X:Type} (x y : X) (xs ys : list X),
  prefix (x :: xs) (y :: ys) \/ prefix (y :: ys) (x :: xs) ->
  x = y.
Proof.
  intros X x y xs ys H.
  destruct H as [H | H]; apply prefix_heads in H; congruence.
Qed.

Lemma prefix_cons : forall {X:Type} (d :X) (ds1 ds2: list X),
 prefix ds1 ds2 <->
 prefix (d::ds1) (d::ds2).
Proof.
  intros X d ds1 ds2. split; [unfold prefix| ]; intros H.
  - destruct H; subst.
    eexists; simpl; eauto.
  - apply prefix_heads_and_tails in H. destruct H as [_ H]. assumption.
Qed.

Lemma prefix_app : forall {X:Type} {ds1 ds2 ds0 ds3 : list X},
  prefix (ds1 ++ ds2) (ds0 ++ ds3) ->
  prefix ds1 ds0 \/ prefix ds0 ds1.
Proof.
  intros X ds1. induction ds1 as [| d1 ds1' IH]; intros ds2 ds0 ds3 H.
  - left. apply prefix_nil.
  - destruct ds0 as [| d0 ds0'] eqn:D0.
    + right. apply prefix_nil.
    + simpl in H; apply prefix_heads_and_tails in H.
      destruct H as [Heq Hpre]; subst.
      apply IH in Hpre; destruct Hpre; [left | right];
      apply prefix_cons; assumption.
Qed.

Lemma prefix_append_front : forall {X:Type} {ds1 ds2 ds3 : list X},
  prefix (ds1 ++ ds2) (ds1 ++ ds3) ->
  prefix ds2 ds3.
Proof.
  intros X ds1. induction ds1 as [| d1 ds1' IH]; intros ds2 ds3 H.
  - auto.
  - simpl in H; apply prefix_cons in H. apply IH in H. assumption.
Qed.

Lemma app_eq_prefix : forall {X:Type} {ds1 ds2 ds1' ds2' : list X},
  ds1 ++ ds2 = ds1' ++ ds2' ->
  prefix ds1 ds1' \/ prefix ds1' ds1.
Proof.
  intros X ds1. induction ds1 as [| h1 t1 IH]; intros ds2 ds1' ds2' H.
  - left. apply prefix_nil.
  - destruct ds1' as [| h1' t1'] eqn:D1'.
    + right. apply prefix_nil.
    + simpl in H; inversion H; subst.
      apply IH in H2. destruct H2 as [HL | HR];
      [left | right]; apply prefix_cons; auto.
Qed.

(** 我们还定义了 [split] 的一个变体，供下文证明使用。 *)
Ltac split4 := split; [|split; [| split]].

(** 最后，我们用这些引理来证明一般化的非干扰性命题：与此前非干扰性证明一样，对第一个
    求值导出式做归纳，并对第二个求值导出式做反演。另有两点值得注意：其一，由于两次
    执行接收相同指示且分支条件公开，两次运行即使在错误推测期间也保持锁步，攻击者只能
    强迫两次执行进入【同一个】错误分支；其二，对公开加载的掩码正是加载情况在错误推测
    下得以成立的关键，两次运行虽可能推测性地加载不同的机密值，但都会将加载值掩码为
    [0]，因此结果状态保持公开等价。 *)
Lemma ct_well_typed_ideal_noninterferent_general : forall L LA c,
  forall s1 s2 m1 m2 b s1' s2' m1' m2' b1' b2' os1 os2 ds1 ds2,
    L ;; LA |-ct- c ->
    pub_equiv L s1 s2 ->
    (b = false -> pub_equiv LA m1 m2) ->
    (prefix ds1 ds2 \/ prefix ds2 ds1) ->
    L |-i <(s1, m1, b, ds1)> =[ c ]=> <(s1', m1', b1', os1)> ->
    L |-i <(s2, m2, b, ds2)> =[ c ]=> <(s2', m2', b2', os2)> ->
    pub_equiv L s1' s2' /\ b1' = b2' /\
      (b1' = false -> pub_equiv LA m1' m2') /\
      ds1 = ds2.
Proof.
  intros L LA c s1 s2 m1 m2 b s1' s2' m1' m2' b1' b2' os1 os2 ds1 ds2
    Hwt Heq Haeq Hds Heval1 Heval2.
  generalize dependent s2'. generalize dependent s2.
  generalize dependent m2'. generalize dependent m2.
  generalize dependent os2. generalize dependent b2'.
  generalize dependent ds2.
  induction Heval1; intros ds2X Hds b2' os2' a2 Haeq a2' s2 Heq s2' Heval2;
    inversion Heval2; inversion Hwt; subst.
  - (* Skip *) auto.
  - (* Asgn *) split4; auto.
    destruct (L x) eqn:EqLx.
    + eapply pub_equiv_update_public; eauto.
      eapply noninterferent_exp; eauto.
      destruct l; [auto | simpl in H14; discriminate].
    + eapply pub_equiv_update_secret; eauto.
  - (* Seq *)
    destruct Hds as [Hpre | Hpre]; apply prefix_app in Hpre as Hds1.
    + (* prefix (ds1 ++ ds2) (ds0 ++ ds3) *)
      eapply IHHeval1_1 in Hds1; eauto.
      destruct Hds1 as [ Hstates [Hbits [Hmates Hdirections]]]. subst.
      eapply prefix_append_front in Hpre as Hds2.
      eapply IHHeval1_2 in H14; eauto. firstorder. subst. reflexivity.
    + (* prefix (ds0 ++ ds3) (ds1 ++ ds2) *)
      eapply IHHeval1_1 with (ds2:=ds0) in H13; eauto; [| tauto].
      destruct H13 as [ Hstates [Hbits [Hmates Hdirections]]]. subst.
      eapply prefix_append_front in Hpre as Hds2.
      eapply IHHeval1_2 in H14; eauto. firstorder; subst; reflexivity.
  - (* If *)
    remember (if not_zero (eval s be) then c1 else c2) as c5.
    assert(G : L ;; LA |-ct- c5).
    { subst c5. destruct (eval s be); assumption. }
    assert(Gds : prefix ds ds0 \/ prefix ds0 ds).
    { destruct Hds as [Hds | Hds]; apply prefix_cons in Hds; tauto. }
    subst c4 c5. erewrite noninterferent_exp in H10.
    + specialize (IHHeval1 G _ Gds _ _ _ Haeq _ _ Heq _ H10).
      firstorder; congruence.
    + apply pub_equiv_sym. eassumption.
    + eassumption.
  - (* IF；矛盾 *)
    apply prefix_or_heads in Hds; inversion Hds.
  - (* IF；矛盾 *)
     apply prefix_or_heads in Hds; inversion Hds.
  - (* If_F；与 If 类似 *)
    remember (if not_zero (eval s be) then c2 else c1) as c5.
    assert(G : L ;; LA |-ct- c5).
    { subst c5. destruct (eval s be); assumption. }
    assert(Gds : prefix ds ds0 \/ prefix ds0 ds).
    { destruct Hds as [Hds | Hds]; apply prefix_cons in Hds; tauto. }
    subst c4 c5. erewrite noninterferent_exp in H10.
    + assert(GG: true = false -> pub_equiv LA m a2). (* <- 唯一区别 *)
      { intro Hc. discriminate. }
      specialize (IHHeval1 G _ Gds _ _ _ GG _ _ Heq _ H10).
      firstorder; congruence.
    + apply pub_equiv_sym. eassumption.
    + eassumption.
  - (* While *) eapply IHHeval1; try eassumption. repeat constructor; eassumption.
  - (* ALoad *) split4; eauto.
    destruct (L x) eqn:EqLx; simpl.
    + eapply pub_equiv_update_public; eauto.
      destruct b2' eqn:Eqb2'; simpl; [reflexivity |].
      apply can_flow_true_iff in H18.
      destruct H18 as [Hapub | Contra]; [| congruence].
      subst v v1 v2. eapply Haeq in Hapub; [| reflexivity]. rewrite Hapub.
      eapply noninterferent_exp in Heq; eauto. rewrite Heq.
      reflexivity.
    + eapply pub_equiv_update_secret; eauto.
  - (* ALoad_U *)
    split4; eauto.
    + destruct (L x) eqn:EqLx.
      * simpl. eapply pub_equiv_update_public; eauto.
      * eapply pub_equiv_update_secret; eauto.
    + apply prefix_or_heads in Hds. inversion Hds.
  - (* ALoad *)
    split4; eauto.
    + destruct (L x) eqn:EqLx.
      * eapply pub_equiv_update_public; eauto.
      * eapply pub_equiv_update_secret; eauto.
    + apply prefix_or_heads in Hds. inversion Hds.
  - (* ALoad_U *)
    split4; eauto.
    + destruct (L x) eqn:EqLx.
      * eapply pub_equiv_update_public; eauto.
      * eapply pub_equiv_update_secret; eauto.
    + apply prefix_or_heads in Hds. inversion Hds. reflexivity.
  - (* AStore *)
    split4; eauto. intro Hb2'.
    destruct (LA a) eqn:EqLAa.
    + eapply pub_equiv_update_public; eauto.
      destruct l eqn:Eql.
      * eapply noninterferent_exp in H19, H20; eauto. rewrite H19, H20.
        apply Haeq in Hb2'. apply Hb2' in EqLAa. rewrite EqLAa. reflexivity.
      * simpl in H21. discriminate.
    + eapply pub_equiv_update_secret; eauto.
  - (* AStore_U；矛盾 *) apply prefix_or_heads in Hds. inversion Hds.
  - (* AStore；矛盾 *) apply prefix_or_heads in Hds. inversion Hds.
  - (* AStore_U；矛盾 *)
    split4; eauto.
    + intro contra. discriminate contra.
    + apply prefix_or_heads in Hds. inversion Hds. reflexivity.
Qed.

(** 作为推论，我们证明一条更标准的非干扰性命题，其中两次执行接收相同的指示。此时一般
    命题中的前缀假设平凡成立，其指示相等的结论也变得多余，因此我们将其省略。注意泛化
    1 在这里仍然可见：只有在未发生错误推测时，终止内存才保证公开等价；正如前文所述，
    若不同时掩码存储（我们此处没有这样做），这一点是无法避免的。 *)

Corollary ct_well_typed_ideal_noninterferent :
  forall L LA c s1 s2 m1 m2 b s1' s2' m1' m2' b1' b2' os1 os2 ds,
    L ;; LA |-ct- c ->
    pub_equiv L s1 s2 ->
    (b = false -> pub_equiv LA m1 m2) ->
    L |-i <(s1, m1, b, ds)> =[ c ]=> <(s1', m1', b1', os1)> ->
    L |-i <(s2, m2, b, ds)> =[ c ]=> <(s2', m2', b2', os2)> ->
    pub_equiv L s1' s2' /\ b1' = b2' /\ (b1' = false -> pub_equiv LA m1' m2').
Proof.
  intros L LA c s1 s2 m1 m2 b s1' s2' m1' m2' b1' b2' os1 os2 ds
    Hwt Heq Haeq Heval1 Heval2.
  eapply ct_well_typed_ideal_noninterferent_general in Heval2; eauto; try tauto.
  left. apply prefix_refl.
Qed.

(** 一般命题的另一条推论：同一条良型命令从公开等价的配置出发的两次执行消耗相同的指示，
    即若它们的指示列表是同一列表的前缀，则两者必然相等。这用于下文顺序执行情况的证明，
    因为在那里指示列表在两次执行中事先可能被拆分成不同部分。 *)
Corollary ct_well_typed_ideal_same_dirs :
  forall L LA s1 s2 m1 m2 b ds1 ds2 c s1' s2' m1' m2'
    b1 b2 os1 os2 ds1' ds2',
  ds2 ++ ds2' = ds1 ++ ds1' ->
  L ;; LA |-ct- c ->
  pub_equiv L s1 s2 ->
  (b = false -> pub_equiv LA m1 m2) ->
  L |-i <(s1, m1, b, ds1)> =[ c ]=> <(s1', m1', b1, os1)>  ->
  L |-i <(s2, m2, b, ds2)> =[ c ]=> <(s2', m2', b2, os2)> ->
  ds1 = ds2 /\ ds1' = ds2'.
Proof.
  intros L LA s1 s2 m1 m2 b ds1 ds2 c s1' s2' m1' m2' b1 b2 os1 os2 ds1' ds2'
    Hds Hwt Heq Haeq Heval1 Heval2.
  pose proof Hds as H.
  symmetry in H.
  apply app_eq_prefix in H.
  eapply ct_well_typed_ideal_noninterferent_general in H;
    [ | | | | apply Heval1 | apply Heval2]; try eassumption.
  - destruct H as [ _ [ _ [ _ H]]]. subst. split; [reflexivity|].
    apply app_inv_head in Hds. congruence.
Qed.

(** 具备这些前置结果后，证明理想语义保证推测常量时间安全性便十分标准：与我们此前对 CF
    安全性和 CCT 安全性的证明一样，顺序执行情况是最有趣的部分，而它正好可以借助上述
    非干扰性推论来处理。 *)

Theorem ideal_spec_ct_secure :
  forall L LA c s1 s2 m1 m2 b s1' s2' m1' m2' b1' b2' os1 os2 ds,
    L ;; LA |-ct- c ->
    pub_equiv L s1 s2 ->
    (b = false -> pub_equiv LA m1 m2) ->
    L |-i <(s1, m1, b, ds)> =[ c ]=> <(s1', m1', b1', os1)> ->
    L |-i <(s2, m2, b, ds)> =[ c ]=> <(s2', m2', b2', os2)> ->
    os1 = os2.
Proof.
  intros L LA c s1 s2 m1 m2 b s1' s2' m1' m2' b1' b2' os1 os2 ds
    Hwt Heq Haeq Heval1 Heval2.
  generalize dependent s2'. generalize dependent s2.
  generalize dependent m2'. generalize dependent m2.
  generalize dependent os2. generalize dependent b2'.
  induction Heval1; intros b2' os2' m2 Haeq m2' s2 Heq s2' Heval2;
    inversion Heval2; inversion Hwt; subst.
  - (* Skip *) reflexivity.
  - (* Skip *) reflexivity.
  - (* Seq *)
    eapply ct_well_typed_ideal_same_dirs in H1;
      [| | | | apply Heval1_1 | apply H5 ]; eauto.
    destruct H1 as [H1 H1']. subst.
    assert(NI1 : pub_equiv L s' s'0 /\ b' = b'0 /\
                 (b' = false -> pub_equiv LA m' m'0)).
    { eapply ct_well_typed_ideal_noninterferent;
        [ | | | eassumption | eassumption]; eauto. }
    destruct NI1 as [NI1eq [NIb NIaeq]]. subst.
    erewrite IHHeval1_2; [erewrite IHHeval1_1 | | | |];
      try reflexivity; try eassumption.
  - (* If *)
    f_equal.
    + f_equal. eapply noninterferent_exp in Heq; [| eassumption].
      rewrite Heq. reflexivity.
    + eapply IHHeval1; try eassumption; try (destruct (eval s be); eassumption).
      subst c c4. erewrite (noninterferent_exp Heq H14); eassumption.
  - (* If_F *)
    f_equal.
    + f_equal. eapply noninterferent_exp in Heq; [| eassumption].
      rewrite Heq. reflexivity.
    + eapply IHHeval1; try eassumption; try (destruct (eval s be); eassumption).
      * intro contra. discriminate contra.
      * subst c c4. erewrite noninterferent_exp; eassumption.
  - (* While *) eapply IHHeval1; eauto.
  - (* ALoad *) f_equal. f_equal. eapply noninterferent_exp; eassumption.
  - (* ALoad_U *) f_equal. f_equal. eapply noninterferent_exp; eassumption.
  - (* AStore *) f_equal. f_equal. eapply noninterferent_exp; eassumption.
  - (* AStore *) f_equal. f_equal. eapply noninterferent_exp; eassumption.
Qed.

(* ================================================================= *)
(** ** 作为从理想语义到推测语义的编译器，sel_slh 的正确性 *)

(** 现在我们证明，当使用推测语义执行 [sel_slh] 产生的程序时，理想语义准确刻画了其行为。
    我们将其表述为 [sel_slh] 的【反向编译器正确性|Backwards Compiler Correctness】证明，
    直观形式如下：

    <(s,m,b,ds)> =[[ sel_slh L c ]]=> <(s',m',b',os)> ->
    L |-i <(s,m,b,ds)> =[[ c ]]=> <(msf!->s msf;s',m',b',os)>
*)

(** 其中 [msf !-> s msf; s'] 部分用于说明额外变量 [msf]：加固后的程序使用该
    变量记录错误推测状态，而理想语义直接通过位 [b] 追踪错误推测，无需为此使用变量。
    因此两个终止状态除 [msf] 外完全一致，而我们将 [msf] 的终值重置为其初值，因为这
    正是 [msf] 在 [c] 的整个理想执行期间保持的值。 *)

(** 下文关于 [sel_slh] 的所有结论都假设原程序 [c] 尚未使用 [sel_slh] 变换所需的变量
    [msf]。我们通过两个递归命题来定义这一条件： *)

Fixpoint e_unused (x:string) (e:exp) : Prop :=
  match e with
  | ANum n      => True
  | AId y       => y <> x
  | ABin _ e1 e2 => e_unused x e1 /\ e_unused x e2
  | <{b ? e1 : e2}> => e_unused x b /\ e_unused x e1 /\ e_unused x e2
  end.

Fixpoint unused (x:string) (c:com) : Prop :=
  match c with
  | <{{skip}}> => True
  | <{{y := e}}> => y <> x /\ e_unused x e
  | <{{c1; c2}}> => unused x c1 /\ unused x c2
  | <{{if be then c1 else c2 end}}> =>
      e_unused x be /\ unused x c1 /\ unused x c2
  | <{{while be do c end}}> => e_unused x be /\ unused x c
  | <{{y <- a[i]}}> => y <> x /\ e_unused x i
  | <{{a[i] <- e}}> => e_unused x i /\ e_unused x e
  end.

(** 作为热身，我们证明 [sel_slh] 正确更新了变量 [msf]。 *)

(** 若直接对 [com] 或 [spec_eval] 做归纳，得到的归纳假设并不足以证明 [Spec_While] 情况：
    [Spec_While] 的前提将循环展开为一个主体仍包含同一 [while] 命令的 [if]，因此无论
    命令还是求值导出式都不会变小。真正变小的是指示列表，因为执行展开后的 [if] 至少会
    消耗一个指示。因此，我们对命令 [c] 与指示列表 [ds] 的组合度量 [size] 做归纳，
    该度量确实会严格减小。下文反向编译器正确性证明中也会遇到同样的问题，并采用相同的
    解决办法。 *)

(** 建立这一归纳需要几个组件，首先是度量 [size] 本身： *)

Fixpoint com_size (c:com) : nat :=
  match c with
  | <{{ c1; c2 }}> => 1 + (com_size c1) + (com_size c2)
  | <{{ if be then ct else cf end }}> => 1 + max (com_size ct) (com_size cf)
  | <{{ while be do cw end }}> => 1 + (com_size cw)
  | <{{ skip }}> => 1
  | _  => 1
  end.

Definition size (c:com) (ds:dirs) : nat := com_size c + length ds.

(** 我们证明一条关于 [size] 的实用归纳原理： *)

Check measure_induction : forall (X : Type) (f : X -> nat) (A : X -> Type),
  (forall x : X, (forall y : X, f y < f x -> A y) -> A x) ->
  forall x : X, A x.

Lemma size_ind : forall P : com -> dirs -> Prop,
  (forall c ds,
    (forall c' ds', size c' ds' < size c ds -> P c' ds') ->
    P c ds) ->
  (forall c ds, P c ds).
Proof.
  intros.
  remember (fun c_ds => P (fst c_ds) (snd c_ds)) as P'.
  replace (P c ds) with (P' (c, ds)) by now rewrite HeqP'.
  eapply measure_induction with (f:=fun c_ds => size (fst c_ds) (snd c_ds)).
  intros. rewrite HeqP'.
  apply H. intros.
  remember (c', ds') as c_ds'.
  replace (P c' ds') with (P' c_ds') by now rewrite Heqc_ds', HeqP'.
  apply H0. now rewrite Heqc_ds'.
Qed.

(** 下一个组件用于消除每次使用归纳假设时 [size_ind] 产生的大小递减附带条件。以下引理
    将这些条件归约到关于命令大小与指示列表长度的两个更简单条件： *)

Lemma size_decreasing: forall c1 ds1 c2 ds2,
  (com_size c1 < com_size c2 /\ length ds1 <= length ds2 ) \/
  (com_size c1 <= com_size c2 /\ length ds1 < length ds2) ->
  size c1 ds1 < size c2 ds2.
Proof.
  intros c1 ds1 c2 ds2 [[Hcom Hdir] | [Hcom Hdir]];
  unfold size; lia.
Qed.

(** 基于 [size_decreasing] 引理，我们构造了一个策略，用于自动求解形如
    [size c' ds' < size c ds] 的子目标：它尝试该引理的两种情况，并用 [lia] 消除
    所得的算术条件。 *)

Ltac size_auto :=
  try ( apply size_decreasing; left; split; simpl;
        [| repeat rewrite length_app]; lia );
  try ( apply size_decreasing; right; split; simpl;
        [| repeat rewrite length_app]; lia);
  try ( apply size_decreasing; left; split; simpl;
        [auto | repeat rewrite length_app; lia] ).

(** 为了恰当应用 [size_ind]，我们需要将 [sel_slh_flag] 表述为类型为
    [com -> dirs -> Prop] 的命题，如下所示： *)

Definition sel_slh_flag_prop (c :com) (ds :dirs) :Prop :=
  forall L s m (b:bool) s' m' (b':bool) os,
  unused msf c ->
  s msf = (if b then 1 else 0) ->
  <(s, m, b, ds)> =[ sel_slh L c ]=> <(s', m', b', os)> ->
  s' msf = (if b' then 1 else 0).

(** 万事俱备，现在我们可以使用 [size] 归纳来陈述并证明关于 [msf] 的热身引理： *)

Lemma sel_slh_flag : forall c ds,
  sel_slh_flag_prop c ds.
Proof.
  eapply size_ind. unfold sel_slh_flag_prop.
  intros c ds IH L s m b s' m' b' os Hunused Hstb Heval.
  destruct c; simpl in *; try (now inversion Heval; subst; eauto).
  - (* Asgn *)
    inversion Heval; subst. rewrite t_update_neq; tauto.
  - (* Seq *)
    invert Heval.
    apply IH in H1; try tauto.
    + apply IH in H10; try tauto. size_auto.
    + size_auto.
  - (* IF *)
    invert Heval.
    + (* Spec_If *)
      destruct (eval s be) eqn:Eqnbe.
      * invert H10.
        invert H1.
        apply IH in H11; try tauto.
        { size_auto. }
        { rewrite t_update_eq. simpl. rewrite Eqnbe. assumption. }
      * (* 与 true 情况类似 *)
        invert H10.
        invert H1.
        apply IH in H11.
        { auto. }
        { size_auto. }
        { tauto. }
        { rewrite t_update_eq. simpl. rewrite Eqnbe. assumption. }
    + (* Spec_If_F；与 Spec_If 情况类似 *)
      destruct (eval s be) eqn:Eqnbe.
      * invert H10.
        invert H1.
        apply IH in H11; try tauto.
        { size_auto. }
        { rewrite t_update_eq. simpl. rewrite Eqnbe. simpl. reflexivity. }
      * invert H10.
        invert H1.
        apply IH in H11; try tauto.
        { size_auto. }
        { rewrite t_update_eq. simpl. rewrite Eqnbe. simpl. reflexivity. }
  - (* While *)
      invert Heval.
      invert H1.
      invert H11.
      + (* 非推测 *)
        destruct (eval s be) eqn:Eqnbe.
        * invert H12.
          inversion H10; subst; simpl.
          rewrite t_update_eq, Eqnbe; simpl. assumption.
        * invert H12.
          assert(Hwhile: <(s'1, m'1, b'1, (ds0 ++ ds2)%list)>
              =[ sel_slh L <{{while be do c end}}> ]=>
              <(s', m', b', (os3++os2)%list)> ).
          { simpl. eapply Spec_Seq; eassumption. }
          apply IH in Hwhile; eauto.
          { size_auto. }
          { clear Hwhile; clear H11.
            invert H1.
            invert H2. simpl in H12.
            apply IH in H12; try tauto.
            - size_auto.
            - rewrite t_update_eq, Eqnbe; simpl. assumption. }
      + (* 推测；与非推测情况类似 *)
        destruct (eval s be) eqn:Eqnbe.
        * invert H12.
          assert(Hwhile: <(s'1, m'1, b'0, (ds0 ++ ds2)%list)>
              =[sel_slh L <{{while be do c end}}>]=>
              <(s', m', b', (os3++os2)%list )>).
          { simpl. eapply Spec_Seq; eassumption. }
          apply IH in Hwhile; eauto.
          { size_auto. }
          { clear Hwhile; clear H11.
            invert H1.
            invert H2. simpl in H12.
            apply IH in H12; try tauto.
            - size_auto.
            - rewrite t_update_eq, Eqnbe; simpl. reflexivity. }
        * invert H12.
          inversion H10; subst; simpl.
          rewrite t_update_eq, Eqnbe; simpl. reflexivity.
  - (* ALoad *)
    destruct (L x) eqn:Eqnbe.
    + invert Heval.
      invert H10.
      rewrite t_update_neq; [| tauto].
      inversion H1; subst;
      try (rewrite t_update_neq; [assumption| tauto]).
    + inversion Heval; subst;
      try (rewrite t_update_neq; [assumption| tauto]).
Qed.

(** 在证明反向编译器正确性之前，我们还需要几条引理。它们都表达了求值与理想执行不依赖
    于程序未使用的变量的值。我们将把它们应用于变量 [msf]，以处理加固程序所执行而源程序
    未执行的 [msf] 更新： *)

Lemma eval_unused_update : forall X s n,
  (forall ae, e_unused X ae ->
    eval (X !-> n; s) ae = eval s ae).
Proof.
  intros X s n. induction ae; intros; simpl in *; try reflexivity.
  - rewrite t_update_neq; eauto.
  - destruct H.
    rewrite IHae1; [| tauto]. rewrite IHae2; [| tauto].
    reflexivity.
  - destruct H. destruct H0.
    rewrite IHae1, IHae2, IHae3; auto.
Qed.

Lemma ideal_unused_overwrite: forall L s m b ds c s' m' b' os X n,
  unused X c ->
  L |-i <(s, m, b, ds)> =[ c ]=> <(s', m', b', os)> ->
  L |-i <(X !-> n; s, m, b, ds)> =[ c ]=> <(X !-> n; s', m', b', os)>.
Proof.
  intros L s m b ds c s' m' b' os X n Hu H.
  induction H; simpl in Hu.
  - (* Skip *) econstructor.
  - (* Asgn *)
    rewrite t_update_permute; [| tauto].
    econstructor. rewrite eval_unused_update; tauto.
  - (* Seq *)
    econstructor.
    + apply IHideal_eval1; tauto.
    + apply IHideal_eval2; tauto.
  - (* If *)
    rewrite <- eval_unused_update with (X:=X) (n:=n); [| tauto].
    econstructor.
    rewrite eval_unused_update; [ | tauto].
    destruct (eval s be) eqn:D; apply IHideal_eval; tauto.
  - (* If_F *)
    rewrite <- eval_unused_update with (X:=X) (n:=n); [| tauto].
    econstructor.
    rewrite eval_unused_update; [ | tauto].
    destruct (eval s be) eqn:D; apply IHideal_eval; tauto.
  - (* While *)
    econstructor. apply IHideal_eval. simpl; tauto.
  - (* ALoad *)
    rewrite t_update_permute; [| tauto]. econstructor; [ | assumption].
    rewrite eval_unused_update; tauto.
  - (* ALoad_U *)
    rewrite t_update_permute; [| tauto]. econstructor; try assumption.
    rewrite eval_unused_update; tauto.
  - (* AStore *)
    econstructor; try assumption.
    + rewrite eval_unused_update; tauto.
    + rewrite eval_unused_update; tauto.
  - (* AStore_U *)
    econstructor; try assumption.
    + rewrite eval_unused_update; tauto.
    + rewrite eval_unused_update; tauto.
Qed.

Lemma ideal_unused_update : forall L s m b ds c s' m' b' os X n,
  unused X c ->
  L |-i <(X !-> n; s, m, b, ds)> =[ c ]=> <(X !-> n; s', m', b', os)> ->
  L |-i <(s, m, b, ds)> =[ c ]=> <(X !-> s X; s', m', b', os)>.
Proof.
  intros L s m b ds c s' m' b' os X n Hu Heval.
  eapply ideal_unused_overwrite with (X:=X) (n:=(s X)) in Heval; [| assumption].
  repeat rewrite t_update_shadow in Heval.
  rewrite t_update_same in Heval. assumption.
Qed.

Lemma ideal_unused_update_rev : forall L s m b ds c s' m' b' os X n,
  unused X c ->
  L |-i <(s, m, b, ds)> =[ c ]=> <(X!-> s X; s', m', b', os)> ->
  L |-i <(X !-> n; s, m, b, ds)> =[ c ]=> <(X !-> n; s', m', b', os)>.
Proof.
  intros L s m b ds c s' m' b' os X n Hu H.
  eapply ideal_unused_overwrite in H; [| eassumption].
  rewrite t_update_shadow in H. eassumption.
Qed.

(** 出于与前文相同的原因，反向编译器正确性证明同样使用 [size_ind]。在每种
    情况中，证明计算 [sel_slh] 为给定源语言构造生成的代码，将该代码的执行反演为各子
    部分的执行，并据此重新拼装出源程序的理想执行。前提 [s msf = (if b then 1 else 0)]
    是核心不变式，表明 [msf] 准确反映了错误推测位：它确保加固程序执行的掩码
    （[(msf <> 0) ? 0 : x]）与理想语义内置的掩码完全一致。每当因顺序执行而先执行了
    加固程序的前半部分时，热身引理 [sel_slh_flag] 就会在中间状态重新建立这一不变式，
    从而能够对程序的剩余部分应用归纳假设。 *)

Definition sel_slh_compiler_correctness_prop (c:com) (ds:dirs) : Prop :=
  forall L s m (b: bool) s' m' b' os,
  unused msf c ->
  s msf = (if b then 1 else 0) ->
  <(s, m, b, ds)> =[ sel_slh L c ]=> <(s', m', b', os)> ->
  L |-i <(s, m, b, ds)> =[ c ]=> <(msf !-> s msf; s', m', b', os)>.

Lemma sel_slh_compiler_correctness : forall c ds,
  sel_slh_compiler_correctness_prop c ds.
Proof.
  apply size_ind. unfold sel_slh_compiler_correctness_prop.
  intros c ds IH L s m b s' m' b' os Hunused Hstb Heval.
  destruct c; simpl in *; invert Heval;
  try (destruct (L x); discriminate).
  - (* Skip *)
    rewrite t_update_same. apply Ideal_Skip.
  - (* Asgn *)
    rewrite t_update_permute; [| tauto].
    rewrite t_update_same.
    constructor. reflexivity.
  - (* Seq *)
    eapply Ideal_Seq.
    + apply IH in H1; try tauto.
      * eassumption.
      * size_auto.
    + apply sel_slh_flag in H1 as Hstb'0; try tauto.
      apply IH in H10; try tauto.
      * eapply ideal_unused_update_rev; try tauto.
      * size_auto.
  (* IF *)
  - (* 非推测 *)
    destruct (eval s be) eqn:Eqnbe; invert H10; invert H1; simpl in *.
    + apply IH in H11; try tauto.
      * rewrite <- Eqnbe. apply Ideal_If. rewrite Eqnbe in *.
        rewrite t_update_same in H11. apply H11.
      * size_auto.
      * rewrite t_update_eq. rewrite Eqnbe. assumption.
    + (* 与 false 情况类似 *)
      apply IH in H11; try tauto.
      * rewrite <- Eqnbe. apply Ideal_If. rewrite Eqnbe in *.
        rewrite t_update_same in H11. apply H11.
      * size_auto.
      * rewrite t_update_eq. rewrite Eqnbe. assumption.
  - (* 推测 *)
    destruct (eval s be) eqn:Eqnbe; inversion H10; inversion H1;
    subst; simpl in *; clear H10; clear H1; rewrite Eqnbe in H11.
    + rewrite <- Eqnbe. apply Ideal_If_F. rewrite Eqnbe. apply IH in H11; try tauto.
      * rewrite t_update_eq in H11.
        apply ideal_unused_update in H11; try tauto.
      * size_auto.
    + (* 与 false 情况类似 *)
      rewrite <- Eqnbe. apply Ideal_If_F. rewrite Eqnbe. apply IH in H11; try tauto.
      * rewrite t_update_eq in H11.
        apply ideal_unused_update in H11; try tauto.
      * size_auto.
  - (* While *)
    eapply Ideal_While.
    invert H1.
    invert H11; simpl in *.
    + (* 非推测 *)
      assert(Lnil: os2 = [] /\ ds2 = []).
      { inversion H10; subst; eauto. }
      destruct Lnil; subst; simpl.
      apply Ideal_If.
      destruct (eval s be) eqn:Eqnbe.
      * invert H12.
        invert H10; simpl in *.
        rewrite Eqnbe. repeat rewrite t_update_same.
        apply Ideal_Skip.
      * invert H12.
        invert H1.
        invert H2; simpl in *.
        assert(Hwhile: <(s'1, m'1, b'1, ds2)>
          =[ sel_slh L <{{while be do c end}}> ]=> <(s', m', b', os2)> ).
        { simpl. replace ds2 with (ds2 ++ [])%list
            by (rewrite app_nil_r; reflexivity).
          replace os2 with (os2 ++ [])%list by (rewrite app_nil_r; reflexivity).
          eapply Spec_Seq; eassumption. }
        repeat rewrite app_nil_r. eapply Ideal_Seq.
        { rewrite Eqnbe in H13. rewrite t_update_same in H13.
          apply IH in H13; try tauto.
          - eassumption.
          - size_auto. }
        { apply IH in Hwhile; auto.
          - eapply ideal_unused_update_rev; eauto.
          - size_auto.
          - apply sel_slh_flag in H13; try tauto.
            rewrite t_update_eq. rewrite Eqnbe. assumption. }
    + (* 推测；与非推测情况类似 *)
      assert(Lnil: os2 = [] /\ ds2 = [] /\ b' = true).
      { inversion H10; subst; eauto. }
      destruct Lnil as [? [? ?]]; subst; simpl.
      apply Ideal_If_F.
      destruct (eval s be) eqn:Eqnbe.
      * invert H12.
        invert H1.
        invert H2; simpl in *.
        assert(Hwhile: <(s'1, m'1, b', ds2)>
          =[ sel_slh L <{{while be do c end}}> ]=> <(s', m', true, os2)> ).
        { simpl. replace ds2 with (ds2 ++ [])%list
            by (rewrite app_nil_r; reflexivity).
          replace os2 with (os2 ++ [])%list by (rewrite app_nil_r; reflexivity).
          eapply Spec_Seq; eassumption. }
        repeat rewrite app_nil_r. eapply Ideal_Seq.
        { rewrite Eqnbe in H13.
          apply IH in H13; try tauto.
          - rewrite t_update_eq in H13.
            apply ideal_unused_update in H13; [| tauto].
            eassumption.
          - size_auto. }
        { apply IH in Hwhile; auto.
          - rewrite Eqnbe in H13.
            apply IH in H13; try tauto.
            + apply ideal_unused_update_rev; eauto.
            + size_auto.
          - size_auto.
          - apply sel_slh_flag in H13; try tauto.
            rewrite Eqnbe. rewrite t_update_eq. reflexivity. }
      * invert H12.
        invert H10; simpl in *.
        rewrite Eqnbe. rewrite t_update_shadow. rewrite t_update_same.
        apply Ideal_Skip.
  (* ALoad *)
  - (* Spec_ALoad；公开 *)
    destruct (L x) eqn:Heq; try discriminate H.
    injection H; intros; subst; clear H.
    inversion H1; clear H1; subst. rewrite <- app_nil_r in *.
    inversion H0; clear H0; subst; simpl in *.
    * (* Ideal_ALoad *)
      rewrite t_update_neq; [| tauto]. rewrite Hstb.
      rewrite t_update_shadow. rewrite t_update_permute; [| tauto].
      rewrite t_update_eq. simpl.
      rewrite <- Hstb at 1. rewrite t_update_same.
      replace (not_zero (bool_to_nat (negb (not_zero
        (bool_to_nat ((if b' then 1 else 0) =? 0)%nat)) || not_zero 0)))
        with (b' && (L x =? public))
          by (rewrite Heq; destruct b'; simpl; reflexivity).
        eapply Ideal_ALoad; eauto.
    * (* Ideal_ALoad_U *)
      rewrite t_update_neq; [| tauto]. rewrite Hstb.
      rewrite t_update_shadow. rewrite t_update_permute; [| tauto].
      simpl. rewrite <- Hstb at 1. rewrite t_update_same.
      replace (x !-> 0; s)
        with (x !-> if L x =? public then 0 else (m' a').[i']; s)
        by (rewrite Heq; reflexivity).
      eapply Ideal_ALoad_U; eauto.
  - (* Spec_ALoad；机密 *)
    destruct (L x) eqn:Heq; try discriminate H. inversion H; clear H; subst.
    rewrite t_update_permute; [| tauto]. rewrite t_update_same.
    replace (x !-> (m' a).[eval s i]; s)
      with (x !-> if b' && (L x =? public) then 0 else (m' a).[eval s i]; s)
        by (rewrite Heq; destruct b'; reflexivity).
    eapply Ideal_ALoad; eauto.
  - (* Spec_ALoad_U *)
    destruct (L x) eqn:Heq; try discriminate H. inversion H; clear H; subst.
    rewrite t_update_permute; [| tauto]. rewrite t_update_same.
    replace (x !-> (m' a').[i']; s)
      with (x !-> if L x =? public then 0 else (m' a').[i']; s)
        by (rewrite Heq; reflexivity).
    eapply Ideal_ALoad_U; eauto.
  (* AStore *)
  - (* Spec_AStore *)
    rewrite t_update_same. apply Ideal_AStore; tauto.
  - (* Spec_AStore_U *)
    rewrite t_update_same. apply Ideal_AStore_U; tauto.
Qed.

(* ================================================================= *)
(** ** 选择性 SLH 的推测常量时间安全性 *)

(** 最后，我们利用编译器正确性与理想语义的 [spec_ct_secure]，证明 [sel_slh] 满足
    [spec_ct_secure]。 *)

Theorem sel_slh_spec_ct_secure :
  forall L LA c s1 s2 m1 m2 s1' s2' m1' m2' b1' b2' os1 os2 ds,
  L ;; LA |-ct- c ->
  unused msf c ->
  s1 msf = 0 ->
  s2 msf = 0 ->
  pub_equiv L s1 s2 ->
  pub_equiv LA m1 m2 ->
  <(s1, m1, false, ds)> =[ sel_slh L c ]=> <(s1', m1', b1', os1)> ->
  <(s2, m2, false, ds)> =[ sel_slh L c ]=> <(s2', m2', b2', os2)> ->
  os1 = os2.
Proof.
  intros L LA c s1 s2 m1 m2 s1' s2' m1' m2' b1' b2' os1 os2 ds
    Hwt Hunused Hs1b Hs2b Hequiv Haequiv Heval1 Heval2.
  eapply sel_slh_compiler_correctness in Heval1; try assumption.
  eapply sel_slh_compiler_correctness in Heval2; try assumption.
  eapply ideal_spec_ct_secure; eauto.
Qed.

(* ================================================================= *)
(** ** 这套选择性 SLH 形式化已达到研究水准 *)

(** 我们在上文所做的工作，是利用本课程的思想机械化了一篇研究论文的核心内容：
    Spectre Declassified [Shivakumar et al 2023a] (in Bib.v)。

    这项机械化工作还成为随后两篇论文的基础，它们使用更强的 SLH 变体来提升【任意】
    程序（不要求满足 CCT）的安全性：
    - 形式化了一种更强的 SLH 变体 [Zhang et al 2023] (in Bib.v)，并证明了【相对安全性|
      Relative Security】：任意经加固的程序在推测执行下泄漏的信息不会多于源程序顺序
      执行时的泄漏量。不过全面加固会拖慢性能，因此保持选择性仍然大有裨益
      [Baumann et al 2025] (in Bib.v)。
    - 还将 SLH 用作抵御【推测控制流劫持|Speculative Control-Flow Hijacking】攻击
      （Spectre BTB 与 RSB）的基础 [Baumann et al 2026] (in Bib.v)。 *)

(* ################################################################# *)
(** * 推测语义的单子式解释器（选读；正文待补） *)

Module SpecCTInterpreter.

(** 由于在示例证明中手动构造求值导出式非常耗时，我们引入一个可靠的【单子式解释器|
    Monadic Interpreter】，可用于简化示例的证明。 *)

(** 下方的 Rocq 开发已经完整，但相关讲解文字尚缺。不熟悉单子式解释器的读者可以放心
    跳过本节。 *)

Definition prog_st : Type :=  state * mem * bool * dirs * obs.

Inductive output_st (A : Type): Type :=
| OST_Error : output_st A
| OST_OutOfFuel : output_st A
| OST_Finished : A -> prog_st -> output_st A.

Definition evaluator (A : Type): Type := prog_st -> (output_st A).
Definition interpreter : Type := evaluator unit.

Definition ret {A : Type} (value : A) : evaluator A :=
  fun (pst: prog_st) => OST_Finished A value pst.

Definition bind {A : Type} {B : Type}
    (e : evaluator A) (f : A -> evaluator B): evaluator B :=
  fun (pst: prog_st) =>
    match e pst with
    | OST_Finished _ value (s', m', b', ds', os1)  =>
        match (f value) (s', m', b', ds', os1) with
        | OST_Finished _ value (s'', m'', b'', ds'', os2) =>
            OST_Finished B value (s'', m'', b'', ds'', os2)
        | ret => ret
        end
    | OST_Error _ => OST_Error B
    | OST_OutOfFuel _ => OST_OutOfFuel B
    end.

Notation "e >>= f" := (bind e f) (at level 58, left associativity).
Notation "e >> f" := (bind e (fun _ => f)) (at level 58, left associativity).

(* ================================================================= *)
(** ** 各指令的辅助函数 *)

Definition finish : interpreter := ret tt.

Definition get_var (name : string): evaluator nat :=
  fun (pst : prog_st) =>
    let
      '(s, _, _, _, _) := pst
    in
      ret (s name) pst.

Definition set_var (name : string) (value : nat) : interpreter :=
  fun (pst: prog_st) =>
    let
      '(s, m, b, ds, os) := pst
    in
      let
        new_st := (name !-> value; s)
      in
        finish (new_st, m, b, ds, os).

Definition get_arr (name : string): evaluator (list nat) :=
  fun (pst: prog_st) =>
    let
      '(_, m, _, _, _) := pst
    in
      ret (m name) pst.

Definition set_arr (name : string) (value : list nat) : interpreter :=
  fun (pst : prog_st) =>
    let '(s, m, b, ds, os) := pst in
    let new_m := (name !-> value ; m) in
    finish (s, new_m, b, ds, os).

Definition start_speculating : interpreter :=
  fun (pst : prog_st) =>
    let '(s, m, _, ds, os) := pst in
    finish (s, m, true, ds, os).

Definition is_speculating : evaluator bool :=
  fun (pst : prog_st) =>
    let '(_, _, b, _, _) := pst in
    ret b pst.

Definition eval_exp (a : exp) : evaluator nat :=
  fun (pst: prog_st) =>
    let '(s, _, _, _, _) := pst in
    let v := eval s a in
    ret v pst.

Definition raise_error : interpreter :=
  fun _ => OST_Error unit.

Definition observe (o : observation) : interpreter :=
  fun (pst : prog_st) =>
    let '(s, m, b, ds, os) := pst in
    OST_Finished unit tt (s, m, b, ds, (os ++ [o])%list).

Definition fetch_direction : evaluator (option direction) :=
  fun (pst : prog_st) =>
    let '(s, m, b, ds, os) := pst in
    match ds with
    | d::ds' =>
        ret (Some d) (s, m, b, ds', os)
    | [] => ret None (s, m, b, [], os)
    end.

(* ================================================================= *)
(** ** 实际的推测解释器 *)

Fixpoint spec_eval_engine_aux (fuel : nat) (c : com) : interpreter :=
  match fuel with
  | O => fun _ => OST_OutOfFuel unit
  | S fuel =>
    match c with
    | <{ skip }> => finish
    | <{ x := e }> => eval_exp e >>= fun v => set_var x v
    | <{ c1 ; c2 }> =>
        spec_eval_engine_aux fuel c1 >>
        spec_eval_engine_aux fuel c2
    | <{ if be then ct else cf end }> =>
        eval_exp be >>= fun bool_value =>
          observe (OBranch (not_zero bool_value)) >> fetch_direction >>=
        fun dop =>
          match dop with
          | Some DStep =>
              if not_zero bool_value then spec_eval_engine_aux fuel ct
              else spec_eval_engine_aux fuel cf
          | Some DForce =>
              start_speculating >>
              if not_zero bool_value then spec_eval_engine_aux fuel cf
              else spec_eval_engine_aux fuel ct
          | _ => raise_error
          end
    | <{ while be do c end }> =>
        spec_eval_engine_aux fuel <{if be then (c; while be do c end) else skip end}>
    | <{ x <- a[ie] }> =>
        eval_exp ie >>= fun i => observe (OALoad a i) >> get_arr a >>=
        fun arr_a => is_speculating >>= fun b => fetch_direction >>=
        fun dop =>
          match dop with
          | Some DStep =>
              if (i <? List.length arr_a)%nat then set_var x (arr_a.[i])
              else raise_error
          | Some (DLoad a' i') =>
              get_arr a' >>= fun arr_a' =>
                if negb (i <? List.length arr_a)%nat
                   && (i' <? List.length arr_a')%nat && b then
                  set_var x (arr_a'.[i'])
                else raise_error
          | _ => raise_error
          end
    | <{ a[ie] <- e }> =>
        eval_exp ie >>= fun i => observe (OAStore a i) >> get_arr a >>=
        fun arr_a => eval_exp e >>= fun n => is_speculating >>=
        fun b => fetch_direction >>=
        fun dop =>
          match dop with
          | Some DStep =>
              if (i <? List.length arr_a)%nat then set_arr a (arr_a.[i <- n])
              else raise_error
          | Some (DStore a' i') =>
              get_arr a' >>= fun arr_a' =>
                if negb (i <? List.length arr_a)%nat
                   && (i' <? List.length arr_a')%nat && b then
                  set_arr a' (arr_a'.[i' <- n])
                else raise_error
          | _ => raise_error
          end
    end
end.

Definition compute_fuel (c :com) (ds :dirs) : nat :=
  2 +
    match ds with
    | [] => com_size c
    | _ => length ds * com_size c
    end.

Definition spec_eval_engine (c : com) (s : state) (m : mem) (b : bool) (ds : dirs)
      : option (state * mem * bool * obs) :=
    match spec_eval_engine_aux (compute_fuel c ds) c (s, m, b, ds, []) with
    | OST_Finished _ _ (s', m', b', ds', os) =>
        if ((length ds') =? 0)%nat then Some (s', m', b', os)
        else None
    | _ => None
    end.

(* ================================================================= *)
(** ** 解释器的可靠性 *)

Lemma ltb_reflect : forall n m :nat,
  reflect (n < m) (n <? m)%nat.
Proof.
  intros n m. apply iff_reflect. rewrite ltb_lt. reflexivity.
Qed.

Lemma eqb_reflect: forall n m :nat,
  reflect (n = m ) (n =? m)%nat.
Proof.
  intros n m. apply iff_reflect. rewrite eqb_eq. reflexivity.
Qed.

Lemma spec_eval_engine_aux_sound : forall n c s m b ds os s' m' b' ds' os' u,
  spec_eval_engine_aux n c (s, m, b, ds, os)
    = OST_Finished unit u (s', m', b', ds', os') ->
  (exists dsn osn,
  (dsn++ds')%list = ds /\ (os++osn)%list = os' /\
      <(s, m, b, dsn)> =[ c ]=> <(s', m', b', osn)> ).
Proof.
  induction n as [| n' IH]; intros c s m b ds os s' m' b' ds' os' u Haux;
  simpl in Haux; [discriminate |].
  destruct c as [| X e | c1 c2 | be ct cf | be cw | X a ie | a ie e ] eqn:Eqnc;
  unfold ">>=" in Haux; simpl in Haux.
  - (* Skip *)
    inversion Haux; subst.
    exists []; exists []; split;[| split].
    + reflexivity.
    + rewrite app_nil_r. reflexivity.
    + apply Spec_Skip.
  - (* Asgn *)
    simpl in Haux. inversion Haux; subst.
    exists []; exists []; split;[| split].
    + reflexivity.
    + rewrite app_nil_r. reflexivity.
    + apply Spec_Asgn. reflexivity.
  - destruct (spec_eval_engine_aux _ c1 _) eqn:Hc1;
    try discriminate; simpl in Haux.
    destruct p as [[[[stm mm] bm] dsm] osm]; simpl in Haux.
    destruct (spec_eval_engine_aux _ c2 _) eqn:Hc2;
    try discriminate; simpl in Haux.
    destruct p as [[[[s'' m''] bt] dst] ost]; simpl in Haux.
    apply IH in Hc1. destruct Hc1 as [ds1 [ os1 [Hds1 [Hos1 Heval1]]]].
    apply IH in Hc2. destruct Hc2 as [ds2 [ os2 [Hds2 [Hos2 Heval2]]]].
    inversion Haux; subst. exists (ds1++ds2)%list; exists (os1++os2)%list;
    split; [| split].
    + rewrite <- app_assoc. reflexivity.
    + rewrite <- app_assoc. reflexivity.
    + eapply Spec_Seq; eauto.
  - (* IF *)
    destruct ds as [| d ds_tl] eqn:Eqnds; simpl in Haux; try discriminate.
    destruct d eqn:Eqnd; try discriminate; simpl in Haux.
    + (* DStep *)
      destruct (eval s be) eqn:Eqnbe.
      * unfold obs, dirs, not_zero in Haux. simpl in Haux.
        destruct (spec_eval_engine_aux n' cf
                    (s, m, b, ds_tl, (os ++ [OBranch false])%list))
          eqn:Hcf;
        try discriminate; simpl in Haux.
        destruct p as [[[[s'' m''] bt] dst] ost]; simpl in Haux.
        inversion Haux; subst. apply IH in Hcf.
        destruct Hcf as [dst [ ost [Hds [Hos Heval]]]].
        exists (DStep :: dst); exists ([OBranch false]++ost)%list; split;[| split].
        { simpl. rewrite Hds. reflexivity. }
        { rewrite app_assoc. rewrite Hos. reflexivity. }
        { erewrite <- not_zero_eval_O; [| eassumption].
          apply Spec_If. rewrite Eqnbe. apply Heval. }
      * unfold obs, dirs, not_zero in Haux. simpl in Haux.
        destruct (spec_eval_engine_aux n' ct
                    (s, m, b, ds_tl, (os ++ [OBranch true])%list))
          eqn:Hct;
        try discriminate; simpl in Haux.
        destruct p as [[[[s'' m''] bt] dst] ost]; simpl in Haux.
        inversion Haux; subst. apply IH in Hct.
        destruct Hct as [dst [ ost [Hds [Hos Heval]]]].
        exists (DStep :: dst); exists ([OBranch true]++ost)%list; split;[| split].
        { simpl. rewrite Hds. reflexivity. }
        { rewrite app_assoc. rewrite Hos. reflexivity. }
        { erewrite <- not_zero_eval_S; [| eassumption].
          apply Spec_If. rewrite Eqnbe. apply Heval. }
    + (* DForce *)
      destruct (eval s be) eqn:Eqnbe.
      * unfold obs, dirs, not_zero in Haux. simpl in Haux.
        destruct (spec_eval_engine_aux n' ct
                    (s, m, true, ds_tl, (os ++ [OBranch false])%list))
          eqn:Hcf;
        try discriminate; simpl in Haux.
        destruct p as [[[[s'' m''] bt] dst] ost]; simpl in Haux.
        inversion Haux; subst. apply IH in Hcf.
        destruct Hcf as [dst [ ost [Hds [Hos Heval]]]].
        assert (b' = true)
          by (eapply speculation_bit_monotonic; [apply Heval|reflexivity]).
        subst b'.
        exists (DForce :: dst); exists ([OBranch false]++ost)%list; split;[| split].
        { simpl. rewrite Hds. reflexivity. }
        { rewrite app_assoc. rewrite Hos. reflexivity. }
        { erewrite <- not_zero_eval_O; [| eassumption].
          apply Spec_If_F. rewrite Eqnbe. apply Heval. }
      * unfold obs, dirs, not_zero in Haux. simpl in Haux.
        destruct (spec_eval_engine_aux n' cf
                    (s, m, true, ds_tl, (os ++ [OBranch true])%list))
          eqn:Hct; try discriminate; simpl in Haux.
        destruct p as [[[[s'' m''] bt] dst] ost]; simpl in Haux.
        inversion Haux; subst. apply IH in Hct.
        destruct Hct as [dst [ ost [Hds [Hos Heval]]]].
        assert (b' = true)
          by (eapply speculation_bit_monotonic; [apply Heval|reflexivity]).
        subst b'.
        exists (DForce :: dst); exists ([OBranch true]++ost)%list; split;[| split].
        { simpl. rewrite Hds. reflexivity. }
        { rewrite app_assoc. rewrite Hos. reflexivity. }
        { replace ([OBranch true]++ost)%list
            with ([OBranch (not_zero (eval s be))]++ost)%list
            by (erewrite not_zero_eval_S; [reflexivity|eassumption]).
          apply Spec_If_F. rewrite Eqnbe. apply Heval. }
  - (* While *)
    apply IH in Haux. destruct Haux as [dst [ ost [Hds [Hos Heval]]]].
    exists dst; exists ost; split; [| split]; eauto.
  - (* ALoad *)
    destruct ds as [| d ds_tl] eqn:Eqnds; simpl in Haux; try discriminate.
    destruct d eqn:Eqnd; try discriminate; simpl in Haux.
    + (* DStep *)
      destruct (eval s ie <? Datatypes.length (m a))%nat eqn:Eqnindex;
        try discriminate.
      destruct (observe (OALoad a (eval s ie)) (s, m, b, ds_tl, os))
        eqn:Eqbobs; try discriminate;
      simpl in Haux. inversion Haux; subst.
      eexists [DStep]; eexists [OALoad a (eval s ie)];
        split;[| split]; try reflexivity.
      eapply Spec_ALoad; eauto.
      destruct (ltb_reflect (eval s ie) (length (m' a))) as [Hlt | Hgeq].
      * apply Hlt.
      * discriminate.
    + (* DForce *)
      destruct (negb (eval s ie <? Datatypes.length (m a))%nat) eqn:Eqnindex1;
      destruct ((i <? Datatypes.length (m a0))%nat) eqn:Eqnindex2;
      destruct b eqn:Eqnb; try discriminate; simpl in Haux. inversion Haux; subst.
      eexists [DLoad a0 i ]; eexists [OALoad a (eval s ie)];
        split;[| split]; try reflexivity.
      eapply Spec_ALoad_U; eauto.
      * destruct (ltb_reflect (eval s ie) (length (m' a))) as [Hlt | Hgeq].
        { discriminate. }
        { apply not_lt in Hgeq. apply Hgeq. }
      * destruct (ltb_reflect i (length (m' a0))) as [Hlt | Hgeq].
        { apply Hlt. }
        { discriminate. }
  - (* AStore *)
  destruct ds as [| d ds_tl] eqn:Eqnds; simpl in Haux; try discriminate.
  destruct d eqn:Eqnd; try discriminate; simpl in Haux.
  + (* DStep *)
    destruct ((eval s ie <? Datatypes.length (m a))%nat) eqn:Eqnindex;
      try discriminate.
    destruct (observe (OAStore a (eval s ie)) (s, m, b, ds_tl, os))
      eqn:Eqbobs; try discriminate;
    simpl in Haux. inversion Haux; subst.
    eexists [DStep]; eexists [OAStore a (eval s' ie)];
      split;[| split]; try reflexivity.
    eapply Spec_AStore; eauto.
    destruct (ltb_reflect (eval s' ie) (length (m a))) as [Hlt | Hgeq].
    * apply Hlt.
    * discriminate.
  + (* DForce *)
    destruct  (negb (eval s ie <? Datatypes.length (m a))%nat) eqn:Eqnindex1;
    destruct (i <? Datatypes.length (m a0))%nat eqn:Eqnindex2;
    destruct b eqn:Eqnb; try discriminate; simpl in Haux. inversion Haux; subst.
    eexists [DStore a0 i]; eexists [OAStore a (eval s' ie)];
      split;[| split]; try reflexivity.
    eapply Spec_AStore_U; eauto.
    * destruct (ltb_reflect (eval s' ie) (length (m a))) as [Hlt | Hgeq].
      { discriminate. }
      {  apply not_lt in Hgeq. apply Hgeq. }
    * destruct (ltb_reflect i (length (m a0))) as [Hlt | Hgeq].
      { apply Hlt. }
      { discriminate. }
Qed.

Theorem spec_eval_engine_sound: forall c s m b ds s' m' b' os',
  spec_eval_engine c s m b ds = Some (s', m', b', os') ->
  <(s, m, b, ds)> =[ c ]=> <(s', m', b', os')> .
Proof.
  intros c s m b ds s' m' b' os' Hengine.
  unfold spec_eval_engine in Hengine.
  destruct (spec_eval_engine_aux _ c _) eqn:Eqnaux;
  try discriminate. destruct p as [[[[s'' m''] bt] dst] ost].
  destruct ((Datatypes.length dst =? 0)%nat) eqn:Eqnds; try discriminate.
  apply spec_eval_engine_aux_sound in Eqnaux.
  destruct Eqnaux as [dsn [osn [Hdsn [Hosn Heval]]]].
  inversion Hengine; subst. rewrite app_nil_l.
  destruct (eqb_reflect (length dst) 0) as [Heq | Hneq].
  + apply length_zero_iff_nil in Heq. rewrite Heq. rewrite app_nil_r. apply Heval.
  + discriminate.
Qed.

(* ================================================================= *)
(** ** 回到证明我们的示例不满足推测常量时间安全性 *)

(** 为利用 [spec_insecure_prog_2]，攻击者使用 [DForce] 进入第四轮循环迭代，其中越界
    加载 [Z <- AP[3]] 被 [DLoad AS 3] 指示重定向到读取机密值 [AS.[3]]。该值随后流入
    [X]，使下方两次执行的【观测迹|Observation Trace】在最后对 [X <= 5] 的分支处产生
    差异。 *)

Print spec_insecure_prog_2. (* [[
= <{{ X := 0;
      Y := 0;
      while Y < 3 do
        Z <- AP[Y];
        X := X + Z;
        Y := Y + 1
      end;
      if X <= 5 then X := 5 else skip end }}> ]]
*)

Example spec_insecure_prog_2_is_spec_insecure :
  ~(spec_ct_secure LXYZpub LAPpub spec_insecure_prog_2).
Proof.
  unfold spec_insecure_prog_2.
  remember (__ !-> 0) as s.
  remember (AP!-> [0;1;2]; AS !-> [0;0;0;0]; __ !-> []) as m1.
  remember (AP!-> [0;1;2]; AS !-> [4;5;6;7]; __ !-> []) as m2.
  remember ([DStep; DStep; DStep; DStep; DStep; DStep; DForce;
             DLoad AS 3; DStep; DStep]) as ds.
  (* 两条观测迹仅在最后一个分支观测处不同： *)
  remember ([OBranch true; OALoad AP 0; OBranch true; OALoad AP 1;
             OBranch true; OALoad AP 2; OBranch false; OALoad AP 3;
             OBranch false; OBranch true]) as os1.
  remember ([OBranch true; OALoad AP 0; OBranch true; OALoad AP 1;
             OBranch true; OALoad AP 2; OBranch false; OALoad AP 3;
             OBranch false; OBranch false]) as os2.
  intros Hsecure.
  (* 这一次我们使用解释器来计算这两次执行 *)
  assert (Heval1 : exists s1' m1' bt1,
    <(s, m1, false, ds)> =[ spec_insecure_prog_2 ]=> <(s1', m1', bt1, os1)>).
  { eexists; eexists; eexists. apply spec_eval_engine_sound.
    unfold spec_insecure_prog_2, spec_eval_engine; subst; simpl; reflexivity. }
  assert (Heval2 : exists s2' m2' bt2,
    <(s, m2, false, ds)> =[ spec_insecure_prog_2 ]=> <(s2', m2', bt2, os2)>).
  { eexists; eexists; eexists. apply spec_eval_engine_sound.
    unfold spec_insecure_prog_2, spec_eval_engine; subst; simpl; reflexivity. }
  destruct Heval1 as [s1' [m1' [bt1 Heval1]]].
  destruct Heval2 as [s2' [m2' [bt2 Heval2]]].
  eapply Hsecure in Heval1.
  - eapply Heval1 in Heval2. subst. discriminate Heval2.
  - apply pub_equiv_refl.
  - subst. apply pub_equiv_update_public; auto.
    apply pub_equiv_update_secret; auto.
    apply pub_equiv_refl.
Qed.

(** 我们是如何得出本证明中所用的两条观测迹的？我们无需猜测：只需使用 [Compute] 命令
    询问解释器即可（此处仅保留结果中的观测部分）： *)

Compute (match spec_eval_engine spec_insecure_prog_2
    (__ !-> 0) (AP!-> [0;1;2]; AS !-> [4;5;6;7]; __ !-> []) false
    [DStep; DStep; DStep; DStep; DStep; DStep; DForce;
     DLoad AS 3; DStep; DStep]
  with Some (_, _, _, os) => os | None => [] end).
(** 结果如下：

    [OBranch true; OALoad AP 0; OBranch true; OALoad AP 1;
    OBranch true; OALoad AP 2; OBranch false; OALoad AP 3;
    OBranch false; OBranch false]
*)

(** 事实上，并不需要把两条观测迹显式写出来才能让证明通过；这样做只是为了让证明对读者
    更加直观。我们本来也可以像终止状态一样对两条观测迹做存在量化，让解释器在证明内部
    自动计算它们，再由计算结果得出二者不等。那样证明会更短，但读者就无法直接看到攻击者
    观测到了什么，以及两次执行究竟在何处产生了差异。 *)

End SpecCTInterpreter.

(* 2026-12-11 18:08 *)
