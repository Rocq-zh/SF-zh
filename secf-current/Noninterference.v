(** * Noninterference: 定义保密性与安全多执行 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Init.Nat.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Arith.EqNat. Import Nat.
Set Default Goal Selector "!".

(** 程序员必须非常小心地处理所开发软件中的信息流，以防止机密数据泄漏。
    例如，在课程管理系统中，学生不应能够获取其他学生的成绩或密码信息。 *)

(** 【信息流控制|Information Flow Control】致力于防止此类机密信息的泄漏。
    但我们如何形式化地刻画一个程序不会将机密输入的任何信息泄漏到公开输出？ *)

(** 我们首先在一个非常简单的设定下探讨如何定义保密性：考虑接受两个参数的
    Rocq 函数，一个称为公开输入，另一个称为机密输入。函数返回一个二元组，
    其中第一个元素为公开输出，第二个元素为机密输出。 *)

(** 假设我们有如下处理自然数的函数： *)

Definition secure_f (pi si : nat) : nat*nat := (pi+1, pi+si*2).

(** 这个函数直观上似乎是安全的，因为假定公开的第一个输出 [pi+1] 仅依赖于
    公开输入 [pi]，而不依赖于机密输入 [si]。第二个输出 [pi+si*2] 同时依赖于
    公开输入和机密输入，但这没有关系，因为我们假定第二个输出是机密的。 *)

(** 然而，我们如何用数学方式定义这个函数是安全的呢？ *)

(* ################################################################# *)
(** * 定义保密性的朴素尝试 *)

(** 一个朴素的安全性定义（我们仅将其作为反面靶子）是简单地要求：
    对函数 [f] 的所有输入，公开输出都不同于机密输入： *)

Definition broken_sec_def (f : nat -> nat -> nat*nat) :=
  forall pi si, fst (f pi si) <> si.

(** 然而，这个有缺陷的定义会将上面的 [secure_f] 判定为不安全并加以拒绝。
    下面是一个反例： *)

Example example_secure_f : secure_f 7 8 = (8,23).
Proof. reflexivity. Qed.

Lemma broken_sec_def_rejects_secure_f : ~broken_sec_def secure_f.
Proof. intros Hc. apply (Hc 7 8). reflexivity. Qed.

(** 在这个（虚假的）反例中，公开输出 [8] 碰巧等于机密输入的值 [8]。
    但在计算公开输出时根本没有用到机密输入。公开输出只是按 [7+1] 计算出来的，
    其中 [7] 是【公开】输入。它恰好返回与机密输入相同的值只是巧合，
    而非信息泄漏。 *)

(** 更糟糕的是，这个有缺陷的安全性定义还会放行【不安全】的函数，
    例如下面这个以 [si+1] 作为公开输出的函数： *)

Definition insecure_f (pi si : nat) : nat*nat := (si+1, pi+si*2).

(** 这个函数的公开输出【绝不等于】其机密输入，但攻击者只需减去 [1]
    就能轻松从前者推算出后者。因此机密信息已完全泄漏，
    而这个有缺陷的定义却将其视为安全的： *)

Lemma broken_sec_def_accepts_insecure_f : broken_sec_def insecure_f.
Proof.
  unfold broken_sec_def. intros pi si. induction si as [| si' IH].
  - simpl. intros contra. discriminate contra.
  - simpl in *. intro Hc. injection Hc as Hc. apply IH. apply Hc.
Qed.

(** 这种仅通过考察程序单次执行的输入与输出关系来定义安全信息流的朴素尝试
    彻底失败了。事实上，形式化安全研究界早已公认，安全信息流【无法】
    仅通过考察程序的单次执行来定义。 *)

(* ################################################################# *)
(** * 纯函数的非干扰性 *)

(** 定义安全信息流最简单的正确方式是一种称为【非干扰性|Noninterference】
    [Sabelfeld and Myers 2003] (in Bib.v) 的性质。在最标准的形式下，它考察程序的【两次】
    执行：对于两个不同的机密输入，公开输出应当保持不变： *)

Definition noninterferent {PI SI PO SO : Type} (f:PI->SI->PO*SO) :=
  forall (pi:PI) (si1 si2:SI), fst (f pi si1) = fst (f pi si2).

(** 这个定义阻止了机密输入的改变引起公开输出的变化，从而防止机密输入以任何方式
    干扰公开输出。与此同时，它允许机密输入影响机密输出，也允许公开输入同时影响
    公开输出和机密输出：

                                ┌───╮
                                │ f │
                           pi ─>┼───┼─> po
                                │╲  │
                                │ ╲ │
                                │  ╲│
                           si ─>┼───┼─> so
                                └───╯
*)

(** 上面的定义对任意类型的输入和输出陈述了非干扰性，因此在考察前面的示例函数时，
    我们可以将它们实例化为 [nat]： *)

Print secure_f. (* fun pi si : nat => (pi + 1, pi + si * 2) *)

Lemma noninterferent_secure_f : noninterferent secure_f.
Proof. unfold noninterferent, secure_f. simpl. reflexivity. Qed.

Print insecure_f. (* fun pi si : nat => (si + 1, pi + si * 2) *)

Lemma interferent_insecure_f : ~noninterferent insecure_f.
Proof.
  (* 已在课上完成 *)
  unfold noninterferent. simpl. intros contra.
  specialize (contra 42 3 7). simpl in contra. discriminate contra.
Qed.

(** 上面的 [secure_f] 函数非常明显满足非干扰性，因为计算公开输出的表达式
    [pi+1] 在语法上根本没有提及机密输入。然而，由于非干扰性是一种语义性质
    （而非语法性质），即使计算公开输出的表达式在语法上提及了机密输入，
    函数仍然可能满足非干扰性。下面给出第一个例子： *)

Definition less_obvious_f1 (pi si : nat) : nat*nat := (si * 0, pi+si).

(** 这个新函数满足非干扰性：由于公开输出恒为常量 [0]，即使它在语法上提及了
    [si]，也不可能依赖于 [si]： *)

Lemma noninterferent_less_obvious_f1 : noninterferent less_obvious_f1.
Proof.
  unfold noninterferent, less_obvious_f1. intros pi si1 si2. simpl.
  rewrite <- mult_n_O. rewrite <- mult_n_O. reflexivity.
Qed.




(** 下面是另一个满足非干扰性的函数例子，尽管从语法上看并不明显： *)

Definition less_obvious_f2 (pi si : nat) : nat*nat :=
  (if si =? 1 then si*pi else pi, pi+si).

(** 为证明该函数满足非干扰性，我们先证明它的公开输出实际上总是等于其公开输入： *)

Lemma po_equal_pi_f2 : forall si pi, (if si =? 1 then si*pi else pi) = pi.
Proof.
  intros si pi. destruct (si =? 1) eqn:Eq.
  - apply Nat.eqb_eq in Eq. rewrite Eq.
    simpl. rewrite <- plus_n_O. reflexivity.
  - reflexivity.
Qed.

Lemma noninterferent_less_obvious_f2 : noninterferent less_obvious_f2.
Proof.
  unfold noninterferent, less_obvious_f2. intros pi si1 si2.
  rewrite po_equal_pi_f2. rewrite po_equal_pi_f2. simpl. reflexivity.
Qed.

(** 根据机密数据进行分支是危险的，因为即使 [then] 和 [else] 分支都是公开常量，
    这样也很容易泄漏机密信息。例如，下面这个函数泄漏了 [si] 是否为零，
    因而不安全。 *)

Definition less_obvious_f3 (pi si : nat) : nat*nat :=
  (if si =? 0 then 1 else 0, pi+si).

Lemma interferent_less_obvious_f3 : ~noninterferent less_obvious_f3.
Proof.
  unfold noninterferent, less_obvious_f3. simpl. intros contra.
  specialize (contra 42 0 10). simpl in contra. discriminate contra.
Qed.

(* ================================================================= *)
(** ** 非干扰性练习 *)

(** 下面我们来做一些「证明或反证非干扰性」练习。要求给出构造性证明，
    即不允许使用排中律等经典公理。 *)

(** **** 练习： 1 star，标准 (prove_or_disprove_obvious_f1) *)
Definition obvious_f1 (pi si : nat) : nat*nat := (0,0).

Lemma prove_or_disprove_obvious_f1 :
  noninterferent obvious_f1 \/ ~noninterferent obvious_f1.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准 (prove_or_disprove_obvious_f2) *)
Definition obvious_f2 (pi si : nat) : nat*nat := (pi+(2*si),(2*pi)+si).

Lemma prove_or_disprove_obvious_f2 :
  noninterferent obvious_f2 \/ ~noninterferent obvious_f2.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (prove_or_disprove_less_obvious_f4) *)

Definition less_obvious_f4 (pi si : nat) : nat*nat :=
  (if si =? 0 then si * pi else pi, pi+si).

(** 函数 [less_obvious_f4] 是否满足非干扰性？ *)

Lemma prove_or_disprove_less_obvious_f4 :
  noninterferent less_obvious_f4 \/ ~noninterferent less_obvious_f4.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (prove_or_disprove_less_obvious_f5) *)

Definition less_obvious_f5 (pi si : nat) : nat*nat :=
  (if si =? 0 then si + pi else pi, pi+si).

(** 函数 [less_obvious_f5] 是否满足非干扰性？ *)

Lemma prove_or_disprove_less_obvious_f5 :
  noninterferent less_obvious_f5 \/ ~noninterferent less_obvious_f5.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (prove_or_disprove_less_obvious_f6) *)

Definition less_obvious_f6 (pi si : nat): nat*nat :=
  (if Nat.ltb si pi then 0 else pi, pi+si).

(** 函数 [less_obvious_f6] 是否满足非干扰性？ *)

Lemma prove_or_disprove_less_obvious_f6 :
  noninterferent less_obvious_f6 \/ ~noninterferent less_obvious_f6.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (prove_or_disprove_less_obvious_f7) *)

Definition less_obvious_f7 (pi si : nat): nat*nat :=
  if si + pi =? 0 then (si,pi) else (pi,si).

Lemma prove_or_disprove_less_obvious_f7 :
  noninterferent less_obvious_f7 \/ ~noninterferent less_obvious_f7.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (noninterferent_diff_si_same) *)

(** 最后，考虑下面这个非干扰性的替代定义，它要求两个机密输入互不相同。
    这更直接地刻画了「【改变】机密输入不应改变公开输出」这一原始直觉： *)

Definition noninterferent_diff_si {PI SI PO SO : Type} (f:PI->SI->PO*SO) :=
  forall (pi:PI) (si1 si2:SI), si1 <> si2 -> fst (f pi si1) = fst (f pi si2).

(** 证明该非干扰性定义至少在 [nat] 类型上与原定义等价（[nat] 支持可判定相等；
    否则我们需要排中律才能证明这一点）。 *)

Lemma noninterferent_diff_si_same : forall (f:nat->nat->nat*nat),
  noninterferent_diff_si f <-> noninterferent f.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 过强的保密性定义 *)

(** 在上面的非干扰性定义中，我们向两次执行传入相同的公开输入，从而允许
    公开输出依赖于公开输入。为了确信这一点，我们来看下面这个过强的安全性定义： *)

Definition too_strong_sec_def {PI SI PO SO : Type} (f:PI->SI->PO*SO) :=
  forall (pi1 pi2:PI) (si1 si2:SI), fst (f pi1 si1) = fst (f pi2 si2).

(** 这基本上意味着 [f] 的公开输出既不能依赖于公开输入，也不能依赖于机密输入，
    因此必须是常量，而我们的 [secure_f] 并非如此。 *)

Print secure_f. (* fun pi si : nat => (pi + 1, pi + si * 2) *)

Lemma secure_f_rejected_again : ~too_strong_sec_def secure_f.
Proof.
  unfold too_strong_sec_def, secure_f. simpl. intros contra.
  specialize (contra 0 1 0 0). discriminate contra.
Qed.

(* ################################################################# *)
(** * 非干扰性等价于可拆分性 *)

(** 不过，非干扰性仍然是一个非常强的性质。特别地，[f] 满足非干扰性等价于 [f]
    可以拆分为两个独立的函数：一个不接收机密输入的公开函数，
    以及一个接收机密输入的机密函数。 *)

Definition splittable {PI SI PO SO : Type} (f:PI->SI->PO*SO) :=
  exists (pf : PI -> PO) (sf : PI -> SI -> SO),
    forall pi si , f pi si = (pf pi, sf pi si).

(** 等价性的一个方向很容易证明： *)

Theorem splittable_noninterferent : forall PI SI PO SO : Type,
  forall f : PI -> SI -> PO*SO, splittable f -> noninterferent f.
Proof.
  unfold splittable, noninterferent.
  intros PI SI PO SO f [pf [sf H]] pi si1 si2.
  rewrite H. rewrite H. simpl. reflexivity.
Qed.

(** 等价性的另一个方向则更有意思： *)

Theorem noninterferent_splittable : forall PI SI PO SO : Type,
  forall some_si : SI, (* 我们要求 SI 是非空类型！ *)
  forall f : PI -> SI -> PO*SO, noninterferent f -> splittable f.
Proof.
  unfold splittable, noninterferent.
  intros PI SI PO SO some_si f NI.
  (* 我们利用 f 本身来构造 pf 和 sf *)
  (* 对 pf，我们传入 SI 中的一个元素作为占位机密值！ *)
  exists (fun pi => fst (f pi some_si)).
  exists (fun pi si => snd (f pi si)).
  (* 随后利用 NI 将占位机密值替换为真实的机密值 *)
  intros pi si. rewrite (NI _ _ si).
  destruct (f pi si) as [po so]. reflexivity.
Qed.

(** 这一可拆分性结论也是静态【程序划分|Program Partitioning】
    [Zdancewic et al 2002] (in Bib.v) 的核心思想：将程序拆分，使其公开部分甚至
    根本不提及机密数据。这与下文的安全多执行形成对比，后者是在占位机密输入上
    运行未修改的程序。我们将在 [StaticIFC] 的「程序划分」一节中
    为 Imp 形式化一种简单的程序划分变体。 *)

(* ################################################################# *)
(** * 安全多执行（SME） *)

(** 上述证明同样体现了【安全多执行|Secure Multi-Execution】（SME）
    [Devriese and Piessens 2010] (in Bib.v) 的核心思想。这是一种能够使【任意】函数
    满足非干扰性的强制执行机制。为此，SME 将函数运行两次：一次传入占位机密值
    作为输入以获取公开输出，另一次使用真实机密输入以获取机密输出。 *)

Definition sme {PI SI PO SO : Type} (some_si : SI)
  (f:PI->SI->PO*SO) : PI->SI->PO*SO :=
    fun pi si => (fst (f pi some_si), snd (f pi si)).

(** 受 [sme] 保护的函数必然满足非干扰性： *)

Theorem noninterferent_sme :  forall PI SI PO SO : Type,
  forall some_si : SI,
  forall f : PI -> SI -> PO*SO,
    noninterferent (sme some_si f).
Proof. intros PI SI PO SO some_si f pi si1 si2. simpl. reflexivity. Qed.

(** 此外，若传入 [sme] 的函数本身已满足非干扰性，则其行为不会发生改变；
    因此我们称 [sme] 是非干扰性的一种【透明|Transparent】强制执行机制： *)

Theorem transparent_sme : forall PI SI PO SO : Type,
  forall some_si : SI,
  forall f : PI -> SI -> PO*SO,
    noninterferent f -> forall pi si, f pi si = sme some_si f pi si.
Proof.
  unfold noninterferent, sme. intros PI SI PO SP some_si f NI.
  (* 其余部分与 [noninterferent_splittable] 的证明相同 *)
  intros pi si. rewrite (NI _ _ si).
  destruct (f pi si) as [po so]. reflexivity.
Qed.

(** 观察 [sme] 对【存在干扰的】函数（例如公开输出为机密输入加 [1] 的 [insecure_f]）
    会做些什么，是一件很有意思的事： *)

Print insecure_f. (* fun pi si : nat => (si + 1, pi + si * 2) *)

Example example1_sme_insecure_f: sme 0 insecure_f 0 0 = (1, 0).
Proof. reflexivity. Qed.

Example example2_sme_insecure_f: sme 0 insecure_f 0 1 = (1, 2).
Proof. reflexivity. Qed.

Example example3_sme_insecure_f: sme 0 insecure_f 1 1 = (1, 3).
Proof. reflexivity. Qed.

(** 现在 [sme insecure_f 0] 的公开输出是占位机密值 [0] 加 [1]，即恒为常量 [1]。 *)

Lemma constant_sme_insecure_f: forall pi si,
  fst (sme 0 insecure_f pi si) = 1.
Proof. unfold sme, insecure_f. reflexivity. Qed.

(** 这是一种安全的行为，但它与原始 [insecure_f] 函数的行为不同。
    因此我们为了安全性牺牲了一定的正确性。天下没有免费的午餐！ *)

(** 当然，[sme] 的公开输出并不总是变成常量，因为有些函数仍然会使用公开输入。 *)

Definition another_insecure_f (pi si : nat) := (pi+si, pi+si).

Lemma sme_another_insecure_f : forall pi si,
  sme 0 (another_insecure_f) pi si = (pi,pi+si).
Proof. unfold sme, another_insecure_f.
  intros pi si. simpl. rewrite <- plus_n_O. reflexivity. Qed.

(** **** 练习： 1 star，标准 (sme_another_insecure_f2) *)
Definition another_insecure_f2 (pi si : nat) : nat*nat :=
  (if si =? 0 then 2*pi else pi, pi+si).

Lemma sme_another_insecure_f2 : forall pi si,
    sme 0 (another_insecure_f2) pi si = (2*pi, pi+si).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (sme_another_insecure_f3) *)
Definition another_insecure_f3 (pi si : nat) : nat*nat :=
  (if si =? pi then si * pi else pi, pi+si).

Lemma sme_another_insecure_f3 : forall pi si,
    sme 0 (another_insecure_f3) pi si = (pi, pi+si).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 1 star，标准 (sme_correct_so)

    虽然 [sme] 的公开输出可能不正确，但其机密输出显然总是正确的： *)
Lemma sme_correct_so : forall PI SI PO SO : Type,
  forall some_si : SI,
  forall f : PI -> SI -> PO*SO,
  forall pi si, snd (f pi si) = snd (sme some_si f pi si).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 除了会牺牲不安全函数公开输出的正确性外，SME 的另一个缺点在于：对于公开和机密
    这两个安全级别，我们必须将函数运行两次。一般而言，有多少个安全级别，
    就需要将程序运行多少次，而安全级别的数量可能非常庞大（例如，若将安全级别
    取为用户集合，则会呈指数级增长）。这显然效率不高！ *)

(** 其他信息流控制机制克服了这些缺点，但各有其利弊，例如：
        - 【信息流类型系统|Information-Flow Type Systems】（[StaticIFC]）
          不引入任何运行时开销，但采用的静态过近似会拒绝一些安全的程序。
        - 【关系霍尔逻辑|Relational Hoare Logic】既静态又精确，但需要对每个具体程序
          进行颇具难度的手工证明。
        - 【动态信息流控制|Dynamic Information-Flow Control】（动态【污点追踪|Taint Tracking】
          的安全变体）通常比 SME 更高效，但采用动态过近似，会为了防止泄漏而
          不必要地改变某些程序行为，例如强制终止某些本来安全的程序（因而不透明）。

    同样，天下没有免费的午餐！ *)

From Stdlib Require Import Lia.
From SECF Require Import Maps.
From SECF Require Import Imp.

(* ################################################################# *)
(** * 状态变换器的非干扰性 *)

(** 上述非干扰性形式化可以推广到将状态变换为状态的 Rocq 函数（类型为
    [state->state]），其中我们通过【标签映射|Label Map】将每个变量标记为
    公开或机密。 *)

Print state. (* state = total_map nat = string -> nat *)

Inductive label : Type :=
  | public
  | secret.

Definition label_map := total_map label. (* = string -> label *)

(** 标签的相等性是可判定的，我们按惯例为对应的布尔相等测试引入记法 [=?]： *)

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

(** 与会被变换器修改的状态不同，变量的标签是固定不变的。 *)

(** 非干扰性攻击者只能观察到标签映射（[L]）视为公开的变量（[L x = public]）的
    最终值，而无法观察机密变量（[L x = secret]）的最终值。我们将此形式化为
    【公开等价状态|Publicly Equivalent States】的概念，即在所有公开变量上
    取值一致的状态： *)

Definition pub_equiv (L : label_map) (s1 s2 : state) :=
  forall x:string, L x = public -> s1 x = s2 x.

(** [pub_equiv L] 是状态上的等价关系，具有自反性、对称性和传递性。 *)

Lemma pub_equiv_refl : forall (L:label_map) (s:state),
  pub_equiv L s s.
Proof. intros L s x Hx. reflexivity. Qed.

Lemma pub_equiv_sym : forall (L:label_map) (s1 s2:state),
  pub_equiv L s1 s2 ->
  pub_equiv L s2 s1.
Proof. unfold pub_equiv. intros L s1 s2 H x Px. rewrite H; auto. Qed.

Lemma pub_equiv_trans : forall (L:label_map) (s1 s2 s3:state),
  pub_equiv L s1 s2 ->
  pub_equiv L s2 s3 ->
  pub_equiv L s1 s3.
Proof. unfold pub_equiv. intros L s1 s2 s3 H12 H23 x Px.
       rewrite H12; try rewrite H23; auto. Qed.

(** 这使得非干扰性的定义具有对称性，因为我们可以同时将 [pub_equiv] 用于
    初始状态（即输入）和最终状态（即输出）： *)

Definition noninterferent_state L (f : state -> state) :=
  forall s1 s2, pub_equiv L s1 s2 -> pub_equiv L (f s1) (f s2).

(** 形式化地说，若状态变换器 [f] 将任意两个公开等价的初始状态 [s1]
    和 [s2] 映射为公开等价的最终状态 [f s1] 和 [f s2]，则称 [f] 是
    【非干扰的|Noninterferent】。 *)

(** 直观上，这保证了最终状态中公开变量的值仅取决于初始状态中公开变量的值，
    而不取决于机密变量的初始值。特别地，改变初始状态中机密变量的值
    （正如 [pub_equiv L s1 s2] 所允许的），不应导致公开变量的最终值发生任何变化
    （正如 [pub_equiv L s1' s2'] 所要求的）。 *)

(** 作为第一个例子，恒等状态变换器满足非干扰性： *)

Definition tid (s:state) : state := s.

Lemma noninterferent_tid : forall L : label_map,
  noninterferent_state L tid.
Proof.
  unfold noninterferent_state. intros L s1 s2 PEq.
  unfold tid. apply PEq.
Qed.

(** 另一个简单例子：将常量 [c] 赋给公开变量 [X] 的变换器同样满足非干扰性： *)

Definition tconstX c (s:state) : state := (X !-> c; s).

(** 这只是 [Maps] 中为 [t_update s X c] 定义的语法糖。 *)

(** 在本例及后续示例中，我们将考虑一个固定的变量标签映射 [LXP]，
    其中 [X] 是唯一的公开变量，其余所有变量均为机密变量。 *)

Definition LXP : label_map := (X !-> public; __ !-> secret).

(** 为了证明 [tconstX] 关于变量映射 [LXP] 满足非干扰性，
    我们先证明一条专门针对 [LXP] 的引理： *)

Lemma LXP_public : forall x, LXP x = public -> x = X.
Proof.
  unfold LXP. intros x Hx.
  destruct (String.eqb_spec x X).
  - subst. reflexivity.
  - rewrite t_update_neq in Hx.
    + rewrite t_apply_empty in Hx. discriminate.
    + intro contra. subst. contradiction.
Qed.

(** 上述证明用到了 [Maps] 中的引理 [t_update_neq] 和
    [t_apply_empty]。我们还使用了引理 [String.eqb_spec] 对 [x] 是否等于 [X]
    进行分类讨论。关于这一机制的更多细节，请参阅《逻辑基础》[IndProp]
    一章中对归纳谓词 [reflect] 的讲解。

    现在回到 [tconstX] 的非干扰性证明： *)

Lemma noninterferent_tconstX : forall c,
    noninterferent_state LXP (tconstX c).
Proof.
  unfold noninterferent_state, tconstX. intros c s1 s2 _PEq.
  unfold pub_equiv. intros x Px. apply LXP_public in Px. subst.
  repeat rewrite t_update_eq. reflexivity.
Qed.

(** **** 练习： 2 stars，标准 (noninterferent_tincX) *)

(** 利用 [pub_equiv] 假设，证明将 [X] 递增的变换器满足非干扰性： *)

Definition tincX (s:state) : state := (X !-> s X + 1; s).

Lemma noninterferent_tincX : noninterferent_state LXP tincX.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (noninterferent_tincY) *)

(** 证明将 [Y] 递增的变换器同样满足非干扰性，因为公开变量 [X] 的值不受影响： *)

Definition tincY (s:state) : state := (Y !-> s Y + 1; s).

Lemma noninterferent_tincY : noninterferent_state LXP tincY.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 将机密变量 [Y] 的值复制到公开变量 [X] 的变换器是不安全的： *)

Definition tYtoX (s:state) : state := (X !-> s Y; s).

(** 我们先证明一条平凡的引理供下方证明使用： *)
Lemma LXPX : LXP X = public.
Proof. reflexivity. Qed.

Lemma interferent_YtoX : ~noninterferent_state LXP tYtoX.
Proof.
  unfold noninterferent_state, tYtoX. intros Hc.
  (* 选取两个仅在机密变量 [Y] 上不同的状态 *)
  set (s1 := Y !-> 0; __ !-> 0).
  set (s2 := Y !-> 1; __ !-> 0).
  (* 这两个状态关于 [LXP] 公开等价，因此可以用它们实例化 [Hc] *)
  assert (Peq: pub_equiv LXP s1 s2).
  { clear Hc. intros x H. apply LXP_public in H. subst. reflexivity. }
  specialize (Hc s1 s2 Peq). unfold pub_equiv in Hc.
  specialize (Hc X LXPX). repeat rewrite t_update_eq in Hc.
  (* 我们得到了 [Hc : s1 Y = s2 Y]，但这是一个矛盾 *)
  unfold s1, s2, t_update in Hc. simpl in Hc. discriminate Hc.
Qed.

(** 上述证明中的 [set] 策略允许我们为复杂表达式命名，从而让证明更易读、
    更便于管理。在构造具体反例、需要处理特定值时，它尤为有用。 *)

(** **** 练习： 3 stars，标准 (interferent_tXtimesYtoX)

    证明将 [X] 与 [Y] 相乘并将结果存入 [X] 同样是不安全的，因为 [Y] 是机密的： *)

Definition tXtimesYtoX (s:state) : state := (X !-> s X * s Y; s).

Lemma interferent_tXtimesYtoX : ~noninterferent_state LXP tXtimesYtoX.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)



(* ----------------------------------------------------------------- *)
(** *** 关联当前与先前的非干扰性定义 *)

(** 我们的 [noninterferent_state] 定义适用于 [state->state] 类型的函数。 *)

Print noninterferent_state.
(* fun (L : label_map) (f : state -> state) =>
   forall s1 s2 : state, pub_equiv L s1 s2 -> pub_equiv L (f s1) (f s2) *)

(** 相比之下，我们最初的 [noninterferent] 定义针对的是二元组上的函数： *)

Print noninterferent.
(* fun {PI SI PO SO : Type} (f : PI -> SI -> PO * SO) =>
   forall (pi : PI) (si1 si2 : SI), fst (f pi si1) = fst (f pi si2) *)

(** 我们可以证明 [noninterferent_state] 与最初的 [noninterferent] 定义等价。
    为此，我们需要对状态进行拆分与合并，还需要几条辅助引理。 *)

(** 我们定义 [split_state] 和 [merge_state] 的方式是高阶函数编程的好例子，
    《逻辑基础》的 [Maps] 一章中有更多此类内容。

    函数 [split_state] 接收一个状态 [s]，并将所有满足 [L x] 不等于参数标签 [l]
    的变量 [x] 清零。因此，[split_state s L public] 保留公开变量并将机密变量清零。
    对偶地，[split_state s L secret] 保留机密变量并将公开变量清零。 *)

Definition split_state (s:state) (L:label_map) (l:label) : state :=
  fun x : string => if L x =? l then s x else 0.

(** 函数 [merge_state] 接收两个状态 [ps] 和 [ss]，生成一个新状态，
    其中公开变量取自 [ps]，机密变量取自 [ss]。 *)

Definition merge_states (ps ss:state) (L:label_map) : state :=
  fun x : string => if L x =? public then ps x else ss x.

(** 利用 [merge_states] 和 [split_state]，我们可以将作用于合并状态的
    状态变换器转换为作用于拆分状态的函数（借此实例化最初的 [noninterferent]
    定义）： *)

Definition split_state_fun (L : label_map) (mf : state -> state) :=
  fun ps ss : state =>
    let ms := mf (merge_states ps ss L) in
    (split_state ms L public, split_state ms L secret).

(** 不过，证明 [noninterferent_state] 与最初 [noninterferent] 定义等价所需的
    技术推导本身并不算特别有趣，初次阅读时可以直接跳到 [noninterferent_state_ni]
    的陈述。 *)

Definition pub_equiv_split (L : label_map) (s1 s2 : state) :=
  forall x:string, (split_state s1 L public) x = (split_state s2 L public) x.

Theorem pub_equiv_split_iff : forall L s1 s2,
  pub_equiv L s1 s2 <-> pub_equiv_split L s1 s2.
Proof.
  unfold pub_equiv, pub_equiv_split, split_state. intros. split.
  - intros H x. destruct (label_eqb_spec (L x) public).
    + apply H. apply e.
    + reflexivity.
  - intros H x. specialize (H x).
    destruct (label_eqb_spec (L x) public).
    + intros _. apply H.
    + contradiction.
Qed.

Theorem pub_equiv_merge_states : forall L ps ss1 ss2,
  pub_equiv L (merge_states ps ss1 L) (merge_states ps ss2 L).
Proof.
  unfold pub_equiv, merge_states. intros L ps ss1 ss2 x Hx.
  rewrite Hx. reflexivity.
Qed.

From Stdlib Require Import FunctionalExtensionality.

Theorem merge_states_split_state : forall s L,
  merge_states (split_state s L public) (split_state s L secret) L = s.
Proof.
  unfold merge_states, split_state. intros s L.
  apply functional_extensionality. intro x.
  destruct (L x) eqn:Heq; reflexivity.
Qed.

(** 现在我们终于可以陈述 [noninterferent_state] 与 [noninterferent] 之间的
    等价定理： *)

Theorem noninterferent_state_ni : forall L f,
  noninterferent_state L f <->
  noninterferent (split_state_fun L f).
Proof.
  unfold noninterferent_state, noninterferent, split_state_fun.
  intros L f. split.
  - intros H ps ss1 ss2. simpl.
    assert (H' : pub_equiv L (merge_states ps ss1 L)
                             (merge_states ps ss2 L)).
      { apply pub_equiv_merge_states. }
    apply H in H'. rewrite pub_equiv_split_iff in H'.
    unfold pub_equiv_split in H'.
    apply functional_extensionality. apply H'.
  - intros H s1 s2 Hequiv. simpl in H.
    rewrite pub_equiv_split_iff in *. unfold pub_equiv_split in *.
    intro x.
    specialize (H (split_state s1 L public)
                  (split_state s1 L secret)
                  (split_state s2 L secret)).
    rewrite merge_states_split_state in H.
    apply functional_extensionality in Hequiv. rewrite Hequiv in H.
    rewrite merge_states_split_state in H.
    rewrite H. reflexivity.
Qed.

(* ################################################################# *)
(** * 状态变换器的安全多执行 *)

(** 我们可以利用上述 [split_state] 和 [merge_states] 函数为状态变换器定义
    SME。在下面第一次调用 [f] 以获取公开变量的最终值之前，我们先调用
    [split_state] 将所有机密变量清零。 *)

Definition sme_state (f : state -> state) (L:label_map) :=
  fun s => merge_states (f (split_state s L public)) (f s) L.

(** 我们将在下文看到相关例子，但现在先为 [sme_state] 证明与 [sme]
    相同的两条定理；首先是非干扰性： *)

Theorem noninterferent_sme_state : forall L f,
  noninterferent_state L (sme_state f L).
Proof.
  unfold noninterferent_state, sme_state.
  intros L f s1 s2 Hequiv.
  rewrite pub_equiv_split_iff in Hequiv.
  unfold pub_equiv_split in Hequiv.
  apply functional_extensionality in Hequiv. rewrite Hequiv.
  apply pub_equiv_merge_states.
Qed.

(** 接下来为了证明透明性，我们先需要几条额外的引理： *)

Lemma pub_equiv_split_state : forall (L:label_map) s,
  pub_equiv L (split_state s L public) s.
Proof.
  unfold pub_equiv, split_state.
  intros L s x Hx. destruct (label_eqb_spec (L x) public).
  - reflexivity.
  - contradiction.
Qed.

Lemma merge_state_pub_equiv : forall L ss ps,
  pub_equiv L ps ss ->
  merge_states ps ss L = ss.
Proof.
  unfold pub_equiv, merge_states.
  intros L ss ps H. apply functional_extensionality.
  intros x. destruct (L x) eqn:Heq.
  - rewrite H.
    + reflexivity.
    + assumption.
  - reflexivity.
Qed.

Theorem transparent_sme_state : forall f L,
  noninterferent_state L f -> forall s, f s = sme_state f L s.
Proof.
  intros f L Hni s. unfold sme_state.
  symmetry. apply merge_state_pub_equiv.
  apply Hni. apply pub_equiv_split_state.
Qed.

(** 在转向具体的 [sme_state] 例子之前，我们先证明几条引理，以便在更高的抽象
    层次上进行推理，而不必处处手工展开 [merge_states] 和 [split_state]。

    前两条引理刻画了 [split_state _ _ public] 的行为：它保持公开变量不变，
    并将机密变量清零。 *)

Lemma split_state_public_id : forall s L x,
  L x = public -> split_state s L public x = s x.
Proof. intros s L x H. unfold split_state. rewrite H. reflexivity. Qed.

Lemma split_state_secret_zero : forall s L x,
  L x = secret -> split_state s L public x = 0.
Proof. intros s L x H. unfold split_state. rewrite H. reflexivity. Qed.

(** 接下来的两条引理阐明了 [merge_states] 与公开变量更新之间的交互。回忆一下，
    合并操作从第一个实参取公开变量，从第二个实参取机密变量。因此，在第一个实参上
    更新【公开】变量 [x] 会在合并后保留…… *)

Lemma merge_states_update_pub_fst : forall (L:label_map) x v s1 s2,
  L x = public ->
  merge_states (x !-> v; s1) s2 L = (x !-> v; merge_states s1 s2 L).
Proof.
  intros L x v s1 s2 Hx. apply functional_extensionality. intros y.
  unfold merge_states. destruct (String.eqb_spec x y).
  - subst y. rewrite Hx. repeat rewrite t_update_eq. reflexivity.
  - repeat rewrite t_update_neq; try assumption. reflexivity.
Qed.

(** ……而在第二个实参上更新公开变量 [x] 则是空操作，因为合并从不读取第二个实参中
    的公开变量。 *)

Lemma merge_states_update_pub_snd : forall (L:label_map) x v s1 s2,
  L x = public ->
  merge_states s1 (x !-> v; s2) L = merge_states s1 s2 L.
Proof.
  intros L x v s1 s2 Hx. apply functional_extensionality. intros y.
  unfold merge_states. destruct (String.eqb_spec x y).
  - subst y. rewrite Hx. reflexivity.
  - rewrite t_update_neq; try assumption. reflexivity.
Qed.

(** 对偶地，在第一个实参上更新【机密】变量 [x] 是空操作（合并从第一个实参读取
    公开变量，而非机密变量）…… *)

Lemma merge_states_update_sec_fst : forall (L:label_map) x v s1 s2,
  L x = secret ->
  merge_states (x !-> v; s1) s2 L = merge_states s1 s2 L.
Proof.
  intros L x v s1 s2 Hx. apply functional_extensionality. intros y.
  unfold merge_states. destruct (String.eqb_spec x y).
  - subst y. rewrite Hx. reflexivity.
  - rewrite t_update_neq; try assumption. reflexivity.
Qed.

(** ……而在第二个实参上更新机密变量 [x] 则会在合并后保留。 *)

Lemma merge_states_update_sec_snd : forall (L:label_map) x v s1 s2,
  L x = secret ->
  merge_states s1 (x !-> v; s2) L = (x !-> v; merge_states s1 s2 L).
Proof.
  intros L x v s1 s2 Hx. apply functional_extensionality. intros y.
  unfold merge_states. destruct (String.eqb_spec x y).
  - subst y. rewrite Hx. repeat rewrite t_update_eq. reflexivity.
  - (repeat rewrite t_update_neq); try assumption. reflexivity.
Qed.

(** 结合前面几条引理，我们便能得到【两次】运行都更新同一变量 [x]（可能写入
    不同值）时的结果，这正是实践中常见的情况。对于公开变量 [x]，合并保留
    第一个实参的值…… *)

Lemma merge_states_update_pub : forall (L:label_map) x v1 v2 s1 s2,
  L x = public ->
  merge_states (x !-> v1; s1) (x !-> v2; s2) L
    = (x !-> v1; merge_states s1 s2 L).
Proof.
  intros L x v1 v2 s1 s2 Hx.
  rewrite merge_states_update_pub_fst; try assumption.
  rewrite merge_states_update_pub_snd; try assumption.
  reflexivity.
Qed.

(** ……而对于机密变量 [x]，合并则保留第二个实参的值。 *)

Lemma merge_states_update_sec : forall (L:label_map) x v1 v2 s1 s2,
  L x = secret ->
  merge_states (x !-> v1; s1) (x !-> v2; s2) L
    = (x !-> v2; merge_states s1 s2 L).
Proof.
  intros L x v1 v2 s1 s2 Hx.
  rewrite merge_states_update_sec_fst; try assumption.
  rewrite merge_states_update_sec_snd; try assumption.
  reflexivity.
Qed.

(** 最后一条引理刻画了 [sme_state] 对只更新单个【公开】变量 [x]（其余变量
    保持不变）的状态变换器的作用：写入 [x] 的值是根据状态的公开投影
    [split_state s L public] 计算的，而非根据完整状态 [s] 计算的。这正是 SME
    切断公开输出对机密输入依赖的核心机制。借助上述引理，我们只需通过改写即可
    完成证明，无需展开 [merge_states]： *)

Lemma sme_state_update_pub : forall (x:string) (e:state->nat) (L:label_map) s,
  L x = public ->
  sme_state (fun s => (x !-> e s; s)) L s
    = (x !-> e (split_state s L public); s).
Proof.
  intros x e L s Hx. unfold sme_state.
  rewrite merge_states_update_pub_fst; try assumption.
  rewrite merge_states_update_pub_snd; try assumption.
  rewrite merge_state_pub_equiv.
  - reflexivity.
  - apply pub_equiv_split_state.
Qed.

(** 下面的例子展示了 [sme_state] 如何改变不安全变换器的行为以使其变得安全： *)

Lemma sme_state_tYtoX : sme_state tYtoX LXP = tconstX 0.
Proof.
  apply functional_extensionality. intros s.
  unfold tYtoX, tconstX.
  assert (HX : LXP X = public). { reflexivity. }
  assert (HY : LXP Y = secret). { reflexivity. }
  rewrite sme_state_update_pub; try assumption.
  (* 公开运行从机密已清零的状态读取 [Y]，因此 [X := 0] *)
  rewrite split_state_secret_zero; try assumption.
  reflexivity.
Qed.

(** **** 练习： 3 stars，标准 (sme_state_tXplusYtoX) *)

(** 证明对下面这个变换器应用 [sme_state] 会将其变成恒等变换器。
    （提示：像上面的证明那样使用高层引理而非展开所有定义会更有帮助。） *)

Definition tXplusYtoX (s:state) : state := (X !-> s X + s Y; s).

Lemma sme_state_tXplusYtoX : sme_state tXplusYtoX LXP = tid.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 可选：[sme] 与 [sme_state] 之间的联系 *)

(** 我们可以形式化地关联 [sme] 与 [sme_state]，不过过程颇为技术性，
    感兴趣的读者可以直接跳至本小节末尾的两条定理。 *)

Lemma split_merge_public: forall s L,
    split_state s L public = merge_states s (fun _ => 0) L.
Proof.
  intros. eapply functional_extensionality. intro x.
  unfold split_state, merge_states.
  destruct (L x) eqn:PUB; simpl; reflexivity.
Qed.

Lemma split_merge_split_public: forall s s' L,
    split_state (merge_states s s' L) L public = split_state s L public.
Proof.
  intros. eapply functional_extensionality. intro x.
  unfold split_state, merge_states.
  destruct (L x) eqn:PUB; simpl; reflexivity.
Qed.

Lemma split_merge_split_secret: forall s s' L,
    split_state (merge_states s s' L) L secret = split_state s' L secret.
Proof.
  intros. eapply functional_extensionality. intro x.
  unfold split_state, merge_states.
  destruct (L x) eqn:PUB; simpl; reflexivity.
Qed.

Lemma merge_states_same: forall s L,
    merge_states s s L = s.
Proof.
  unfold merge_states. intros.
  eapply functional_extensionality. intro x.
  destruct (L x); reflexivity.
Qed.

Lemma split_state_idem: forall s L l,
    split_state (split_state s L l) L l = split_state s L l.
Proof.
  unfold split_state. intros.
  eapply functional_extensionality. intro x.
  destruct (L x =? l); reflexivity.
Qed.

Lemma split_state_orthogonal: forall s L l1 l2,
    l1 <> l2 ->
    split_state (split_state s L l1) L l2 = fun _ => 0.
Proof.
  unfold split_state. intros s L l1 l2 Hneq.
  eapply functional_extensionality. intro x.
  destruct (label_eqb_spec (L x) l2) as [Heq2 | Hneq2];
    [| reflexivity].
  destruct (label_eqb_spec (L x) l1) as [Heq1 | Hneq1];
    [| reflexivity].
  exfalso. apply Hneq. rewrite <- Heq1. apply Heq2.
Qed.

(** 首先，我们借助 [split_state_fun] 展示 [sme] 与 [sme_state] 之间的关系： *)

Theorem split_sme_state_sme: forall L f,
    split_state_fun L (sme_state f L) = sme (fun _ => 0) (split_state_fun L f).
Proof.
  intros.
  eapply functional_extensionality. intro PI.
  eapply functional_extensionality. intro SI.
  unfold split_state_fun, sme.
  rewrite pair_equal_spec. split.
  - simpl. unfold sme_state.
    rewrite <- split_merge_public.
    repeat rewrite split_merge_split_public. reflexivity.
  - simpl. unfold sme_state.
    rewrite split_merge_split_secret. reflexivity.
Qed.

(** 其次，我们也借助 [merge_state_fun] 展示 [sme] 与 [sme_state] 之间的关系： *)

Definition merge_state_fun (L : label_map) (sf : state -> state -> state*state) :=
  fun s : state =>
    let ps := sf (split_state s L public) (split_state s L secret) in
    merge_states (fst ps) (snd ps) L.

Theorem merge_sme_state_sme: forall L f,
    sme_state (merge_state_fun L f) L = merge_state_fun L (sme (fun _ => 0) f).
Proof.
  intros.
  eapply functional_extensionality. intro s.
  eapply functional_extensionality. intro x.
  unfold merge_state_fun. simpl.
  unfold sme_state. unfold merge_states.
  destruct (L x) eqn:PUB.
  - rewrite split_state_idem.
    rewrite split_state_orthogonal; [reflexivity | discriminate].
  - reflexivity.
Qed.

(* ################################################################# *)
(** * 无循环 Imp 程序的非干扰性 *)

(** 对于不含循环的程序，[Imp] 中的「失败尝试」求值函数已经足够好用，
    让我们可以轻松地为每条 Imp 命令定义一个状态变换器函数。 *)

Print ceval_fun_no_while.
(* = fix ceval_fun_no_while (st : state) (c : com) : state := *)
(*   match c with                                             *)
(*     | <{ skip }> =>                                        *)
(*         st                                                 *)
(*     | <{ x := a }> =>                                      *)
(*         (x !-> aeval st a ; st)                            *)
(*     | <{ c1 ; c2 }> =>                                     *)
(*         let st' := ceval_fun_no_while st c1 in             *)
(*         ceval_fun_no_while st' c2                          *)
(*     | <{ if b then c1 else c2 end}> =>                     *)
(*         if (beval st b)                                    *)
(*           then ceval_fun_no_while st c1                    *)
(*           else ceval_fun_no_while st c2                    *)
(*     | <{ while b do c end }> =>                            *)
(*         st  (/* bogus */)                                  *)
(*   end.                                                     *)
Definition flip {A B C : Type} (f : A -> B -> C) := fun b a => f a b.
Definition cinterp : com -> state -> state := flip ceval_fun_no_while.

Definition noninterferent_no_while L c : Prop :=
  noninterferent_state L (cinterp c).

(** 若使用 [cinterp] 解释不含循环的命令 [c] 所得的状态变换器将公开等价
    状态映射为公开等价状态，则称命令 [c] 满足非干扰性。 *)

(** 我们可以利用该定义证明如下命令满足非干扰性： *)

Definition secure_com : com :=
  <{ X := X+1;
     Y := (X-1)+Y*2 }>.

Lemma noninterferent_secure_com :
  noninterferent_no_while LXP secure_com.
Proof.
  unfold noninterferent_no_while, noninterferent_state, secure_com.
  intros s1 s2 PEQUIV x Hx.

  (* 因为 x 是 LXP 中唯一的公开变量，所以我们知道 [x = X] *)
  apply LXP_public in Hx. subst.

  (* 由公开等价性可知 [s1 X = s2 X]。 *)
  specialize (PEQUIV X LXPX).

  (* 我们通过计算（运行 [cinterp]）证明 [secure_com] 中的 [X] 仅依赖于初始的 [X]。 *)
  simpl. rewrite PEQUIV. reflexivity.
Qed.

(** **** 练习： 2 stars，标准 (noninterferent_secure_ex1) *)
Definition secure_ex1 :=
  <{ Y := Y - 1;
     X := 1 }>.

Lemma noninterferent_secure_ex1 :
  noninterferent_no_while LXP secure_ex1.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准，可选 (noninterferent_secure_ex2) *)
Definition secure_ex2 :=
  <{ if X = 0 then
       X := X + 5
     else
       Y := X
     end }>.

Lemma noninterferent_secure_ex2 :
  noninterferent_no_while LXP secure_ex2.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 现在来看几个不安全的命令： *)

Definition insecure_com1 : com :=
  <{ X := Y+1; (* <- 不良显式流！ *)
     Y := (X-1)+Y*2 }>.

(** 【显式流|Explicit Flow】是指命令直接将依赖于机密变量的表达式赋给公开变量，
    例如上面的赋值语句 [X := Y+1]。显式流较容易自动检测，
    哪怕是简单的污点追踪也足以发现它。

    下面证明 [insecure_com1] 是不安全的： *)

Lemma interferent_insecure_com1 :
  ~noninterferent_no_while LXP insecure_com1.
Proof.
  unfold noninterferent_no_while, noninterferent_state, insecure_com1.
  intro Hc.

  (* 选取公开等价但机密变量 [Y] 不同的两个状态 [s1] 和 [s2]。 *)
  set (s1 := (Y !-> 0)).
  set (s2 := (Y !-> 1)).

  assert (PEq: pub_equiv LXP s1 s2).
  { clear Hc. intros x H. apply LXP_public in H. subst. reflexivity. }

  specialize (Hc s1 s2 PEq X LXPX).

  (* 计算表明 [insecure_com1] 中 [X] 的最终值依赖于初始的 [Y]。 *)
  simpl in Hc. unfold s1, s2, t_update in Hc. simpl in Hc.

  (* 矛盾：左侧给出 X = 1，右侧给出 X = 2，但 Hc 声称两者相等。 *)
  discriminate Hc.
Qed.

(** **** 练习： 2 stars，标准 (interferent_insecure_com_explicit) *)
Definition insecure_com_explicit :=
  <{ X := Y * X; (* <- 不良显式流！ *)
     Y := Y - 1 }>.

Lemma interferent_insecure_com_explicit :
  ~noninterferent_no_while LXP insecure_com_explicit.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 破坏非干扰性的不仅是显式流，还有【隐式流|Implicit Flow】，
    后者通过程序的控制流泄漏机密信息。下面是一个简单例子： *)

Definition insecure_com2 : com :=
  <{ if Y = 0 then
       Y := 42
     else
       X := X+1 (* <- 不良隐式流！ *)
     end }>.

(** 这里赋给 [X] 的表达式 [X+1] 是公开信息，但我们在根据机密条件 [Y = 0]
    进行分支之后才执行此赋值，从而间接泄漏了有关 [Y] 的信息：攻击者可以推断，
    若 [X] 递增了，则 [Y] 的初始值不为 [0]。 *)

Lemma interferent_insecure_com2 :
  ~noninterferent_no_while LXP insecure_com2.
Proof.
  (* 与 [insecure_com1] 相同的证明即可奏效 *)
  unfold noninterferent_no_while, noninterferent_state, insecure_com1.
  intro Hc.

  (* 选取公开等价但机密输入不同的状态 [s1] 和 [s2]。 *)
  set (s1 := (X !-> 0 ; Y !-> 0)).
  set (s2 := (X !-> 0 ; Y !-> 1)).
  specialize (Hc s1 s2).

  assert (PEq: pub_equiv LXP s1 s2).
  { clear Hc. intros x H. apply LXP_public in H. subst. reflexivity. }

  specialize (Hc PEq X LXPX).

  (* 计算表明 [insecure_com2] 中的 X 依赖于初始的 Y。 *)
  simpl in Hc. unfold s1, s2, t_update in Hc. simpl in Hc.

  (* 矛盾：左侧给出 X = 0，右侧给出 X = 1，但 Hc 声称两者相等。 *)
  discriminate Hc.
Qed.

(** **** 练习： 3 stars，标准 (interferent_insecure_com_implicit) *)
Definition insecure_com_implicit :=
  <{ if Y = 42 then
       X := X - 1 (* <- 不良隐式流！ *)
     else
       Y := 2 * Y
     end }>.

Lemma interferent_insecure_com_implicit :
  ~noninterferent_no_while LXP insecure_com_implicit.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 我们将在 [StaticIFC] 一章中进一步讨论显式流与隐式流。 *)

(* ################################################################# *)
(** * 可选：无循环 Imp 程序的 SME *)

(** 我们可以对这类不安全程序使用 [sme_state]，从而得到一个满足非干扰性的
    状态变换器：它会将程序运行两次，一次在机密变量清零的状态上运行，
    另一次在原始输入状态上运行，最后再合并两个最终状态。 *)

Print sme_state.
(*  fun f L s => merge_states (f (split_state s L public)) (f s) L. *)

Definition sme_no_while (c:com) : label_map -> state -> state :=
  sme_state (cinterp c).

(** 对程序应用 [sme_no_while] 得到的结果不是一个程序，而是一个状态变换器。 *)

(** 利用此前关于 [sme_state] 的非干扰性与透明性定理，我们可以为 [sme_no_while]
    所得的状态变换器证明非干扰性与透明性： *)

Theorem noninterferent_sme_no_while : forall c L,
  noninterferent_state L (sme_no_while c L).
Proof. intros c p. apply noninterferent_sme_state. Qed.

Theorem transparent_sme_no_while : forall c L,
    noninterferent_state L (cinterp c) ->
    forall s, cinterp c s = sme_no_while c L s.
Proof.
  unfold sme_no_while. intros c L NI.
  apply transparent_sme_state. apply NI.
Qed.

(** 也许更有意思的是观察 [sme_no_while] 如何改变某些不安全命令的行为： *)

Print insecure_com1. (* <{ X := Y + 1; Y := X - 1 + Y * 2 }> *)
Definition secure_com1 : com :=
  <{ X := 1; (* 无显式流 *)
     Y := Y*3 (* 但 Y 必须以不同方式计算 *) }>.

Lemma sme_insecure_com1 :
  sme_no_while insecure_com1 LXP = cinterp secure_com1.
Proof.
  apply functional_extensionality. intros st.
  unfold sme_no_while, sme_state, insecure_com1, secure_com1. simpl.
  (* 两次运行都更新了机密变量 [Y]；合并保留机密运行的结果。 *)
  rewrite merge_states_update_sec; try reflexivity.
  (* 两次运行都更新了公开变量 [X]；合并保留公开运行的结果。 *)
  rewrite merge_states_update_pub; try reflexivity.
  (* 将公开投影与 [st] 合并会得到原来的 [st]。 *)
  rewrite merge_state_pub_equiv; try apply pub_equiv_split_state.
  (* 等式两边都在 [st] 上依次更新 [X] 与 [Y]。[X] 的值在定义上一致
     （均为 [1]），因此 [f_equal] 只剩下 [Y] 的值，我们证明两者在两次运行中相等： *)
  f_equal.
  repeat rewrite t_update_eq.
  repeat (rewrite t_update_neq; try (intro c; discriminate)).
  lia.
Qed.

(** 上述例子表明，应用 [sme_no_while] 的效果很难在静态阶段预测，
    它并非对原始命令的简单语法变换。 *)

(** 下面是另一个展示这一点的例子： *)

Definition insecure_com2' : com :=
  <{ if Y = 0 then
       X := 42  (* <- 不良隐式流！ *)
     else
       X := X + 1 (* <- 不良隐式流！ *)
     end }>.

Definition secure_com2' : com :=
  <{ X := 42 (* <- 无隐式流（无分支） *) }>.

Lemma sme_insecure_com2' :
  sme_no_while insecure_com2' LXP = cinterp secure_com2'.
Proof.
  apply functional_extensionality. intros st.
  unfold sme_no_while, sme_state, insecure_com2', secure_com2'. simpl.
  (* 公开运行走 [then] 分支（它看到 [Y = 0]）；机密运行根据 [st Y] 分支。
     无论哪种情况，两次运行都更新了 [X]，而合并保留公开运行的值 [42]。 *)
  destruct (st Y =? 0)%nat.
  - rewrite merge_states_update_pub; [|reflexivity].
    rewrite merge_state_pub_equiv; [reflexivity|].
    apply pub_equiv_split_state.
  - rewrite merge_states_update_pub; [|reflexivity].
    rewrite merge_state_pub_equiv; [reflexivity|].
    apply pub_equiv_split_state.
Qed.

(** 为了简单起见，上面我们考察了修改后的 [insecure_com2']。
    那么 [sme_no_while] 对【原始】[insecure_com2] 会产生什么效果呢？ *)
Print insecure_com2.
  (* <{ if Y = 0 then *)
  (*      Y := 42  <- 此处更新 Y *)
  (*    else *)
  (*      X := X+1 <- 不良隐式流！ *)
  (*    end }>. *)

(** 这个问题更具挑战性，但实际上存在一种通用而系统的方法，能将 [sme_no_while]
    的效果刻画为单个程序。我们借鉴【自组合|Self-Composition】
    [Barthe et al 2004] (in Bib.v) 的思想，构造一个程序来捕获原程序的两次执行。
    在我们的情形下，这两次执行正是 [sme_no_while] 所执行的两次运行：
    先在未修改的初始状态上进行机密执行，再在机密变量清零的状态上进行公开执行。
    最后，我们合并这两次执行的结果。 *)

Definition pX := "pX"%string.
Definition pY := "pY"%string.
Definition secure_com2 :=
  <{ (* 保存公开变量初始值的副本 *)
     pX := X;
     (* 运行原程序以模拟机密运行 *)
     if Y = 0 then Y := 42
              else X := X+1 end; (* <- X 稍后会被覆写 *)
     (* 为公开运行将 [p] 版本的机密变量清零 *)
     pY := 0;
     (* 使用 [p] 变量模拟公开运行的效果 *)
     if pY = 0 then pY := 42
               else pX := pX+1 end; (* <- 此处分支依据为 pY *)
     (* 合并两次运行的结果 *)
     X := pX
}>.

(** 由于在简单的 Imp 语言中我们无法将 [pX] 和 [pY] 恢复到其原始状态，
    下面的等价引理必须考虑它们的值会有所不同这一事实。
    为此，我们复用老朋友 [pub_equiv]： *)

Definition psecret := (pX !-> secret; pY !-> secret; __ !-> public).

Lemma sme_insecure_com2 : forall st,
    pub_equiv psecret (sme_no_while insecure_com2 LXP st)
                      (cinterp secure_com2 st).
Proof.
  intros st.
  (* 左侧可直接化简：公开运行进入 [then] 分支并更新机密变量 [Y]，
     而合并会从机密运行保留机密变量、从公开运行保留公开变量。
     我们复用 [merge_states_update_*] 引理。 *)
  assert (HL : sme_no_while insecure_com2 LXP st
               = if (st Y =? 0)%nat then (Y !-> 42; st) else st).
  { unfold sme_no_while, sme_state, insecure_com2. simpl.
    destruct (st Y =? 0)%nat.
    - rewrite merge_states_update_sec; [|reflexivity].
      rewrite merge_state_pub_equiv; [reflexivity|].
      apply pub_equiv_split_state.
    - rewrite merge_states_update_sec_fst; [|reflexivity].
      rewrite merge_states_update_pub_snd; [|reflexivity].
      rewrite merge_state_pub_equiv; [reflexivity|].
      apply pub_equiv_split_state. }
  rewrite HL.
  (* 接下来只需与 [secure_com2] 比较，后者还会写入辅助机密变量 [pX] 和 [pY]。
     这部分是常规的逐变量检查。 *)
  unfold pub_equiv. intros x PSEC.
  assert (HpXY: x <> pX /\ x <> pY).
  { unfold psecret in PSEC.
    destruct (eqb x pX) eqn:HpX.
    - rewrite eqb_eq in HpX. subst.
      rewrite t_update_eq in PSEC. discriminate.
    - destruct (eqb x pY) eqn:HpY.
      + rewrite eqb_eq in HpY. subst.
        rewrite t_update_neq in PSEC; discriminate.
      + rewrite eqb_neq in HpX. rewrite eqb_neq in HpY. auto. }
  destruct HpXY as [HpX HpY].
  unfold secure_com2. simpl.

  (* 解释器的内层分支同样测试 [st Y]（经由 [pX := X] 读取）。 *)
  assert (HcY : (pX !-> st X; st) Y = st Y).
  { apply t_update_neq. intro c. discriminate. }
  rewrite HcY.

  (* 两边现在都按 [st Y =? 0] 分支；逐变量检查即可。 *)
  destruct (st Y =? 0)%nat; destruct (String.eqb_spec x X);
  destruct (String.eqb_spec x Y); subst;
  (repeat rewrite t_update_eq);
  (repeat (rewrite t_update_neq; [| congruence]));
  reflexivity.
Qed.

(** 通过对上面的 [secure_com2] 程序进行大幅优化，我们最终可以看清
    [sme_no_while] 对 [insecure_com2] 究竟做了什么： *)

Definition secure_com2_simple :=
  <{ if Y = 0 then
       Y := 42
     else
       skip (* <- 隐式流已消除 *)
     end
}>.

Lemma sme_insecure_com2_simple :
  sme_no_while insecure_com2 LXP = cinterp secure_com2_simple.
Proof.
  apply functional_extensionality. intros st.
  unfold sme_no_while, sme_state, insecure_com2, secure_com2_simple. simpl.
  (* 公开运行总是进入 [then] 分支（它看到 [Y = 0]）并更新机密变量 [Y]；
     机密运行则根据 [st Y] 分支。 *)
  destruct (st Y =? 0)%nat.
  - (* 两次运行都更新了机密变量 [Y]；合并保留机密运行的结果。 *)
    rewrite merge_states_update_sec; [|reflexivity].
    rewrite merge_state_pub_equiv; [reflexivity|].
    apply pub_equiv_split_state.
  - (* 公开运行更新了机密变量 [Y]（合并时丢弃），机密运行更新了公开变量 [X]
       （同样被丢弃），因此只剩下 [st]。 *)
    rewrite merge_states_update_sec_fst; [|reflexivity].
    rewrite merge_states_update_pub_snd; [|reflexivity].
    rewrite merge_state_pub_equiv; [reflexivity|].
    apply pub_equiv_split_state.
Qed.

(** 如前所述，为了构造 [secure_com2]，我们运用了自组合
    [Barthe et al 2004] (in Bib.v) 的思想。自组合以及更通用的
    【乘积程序|Product Program】概念 [Barthe et al 2011] (in Bib.v) 本身就是
    非常有用的技术（例如，可将需要用关系霍尔逻辑证明的关系性质归约为用标准
    霍尔逻辑证明的常规性质），但此处不再赘述。 *)

(* ################################################################# *)
(** * 带循环 Imp 程序的非干扰性 *)

(** 存在循环时，我们需要使用 Imp 的求值关系（[ceval]）来定义非干扰性： *)

Definition noninterferent_com L c := forall s1 s2 s1' s2',
  pub_equiv L s1 s2 ->
  s1 =[ c ]=> s1' ->
  s2 =[ c ]=> s2' ->
  pub_equiv L s1' s2'.

Ltac invert H := inversion H; subst; clear H.

(** 我们针对这一新定义重新证明 [secure_com] 的非干扰性： *)

Print secure_com. (* = <{ X := X+1; Y := (X-1)+Y*2 }> *)

Lemma noninterferent_secure_com_a_bit_harder :
  noninterferent_com LXP secure_com.
Proof.
  unfold noninterferent_com, secure_com, pub_equiv.
  intros s1 s2 s1' s2' H H1 H2 x Hx.
  apply LXP_public in Hx. subst.
  (* 证明思路相同，但需要额外调用几次略显繁琐的 [invert] *)
  invert H1. invert H4. invert H7.
  invert H2. invert H3. invert H6. simpl.
  rewrite (H X LXPX). reflexivity.
Qed.

(** 在讨论循环之前，先做两道将新的 [noninterferent_com] 定义应用于其他简单
    无循环程序的练习。 *)

(** **** 练习： 2 stars，标准 (noninterferent_incX) *)
Lemma noninterferent_incX :
  noninterferent_com LXP <{ X := X + 1 }>.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (interferent_YtoX_com) *)
Lemma interferent_YtoX_com :
  ~ noninterferent_com LXP <{ X := Y }>.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 新定义的优势在于，它也能对包含 while 循环的程序做出有意义的刻画，
    因为它为这类循环采用了恰当的语义。 *)

(** 例如，我们可以证明 [Imp] 中的 [subtract_slowly] 不会将 [Z] 的初始值
    泄漏给 [X]： *)

Print subtract_slowly.
(* = <{ while X <> 0 do *)
(*        Z := Z - 1;   *)
(*        X := X - 1    *)
(*      end }>.         *)

(** 为证明这一点，我们利用在此例中 [X] 的最终值恒为常量 [0] 这一事实。
    更一般地，[while] 循环只有在其守卫变为假时才能停止： *)

Lemma while_ends_guard_false : forall b c s s',
  s =[ while b do c end ]=> s' -> beval s' b = false.
Proof.
  intros b c s s' H.
  remember <{ while b do c end }> as loopdef eqn:Eq.
  generalize dependent Eq.
  induction H; intros; try discriminate Eq.
  - (* E_WhileFalse：循环已停止，因此守卫为假 *)
    invert Eq. assumption.
  - (* E_WhileTrue：归纳假设表明其余部分执行完后守卫为假 *)
    invert Eq. apply IHceval2. reflexivity.
Qed.

(** 对于 [subtract_slowly]，其守卫为 [X <> 0]，因此循环停止后 [X] 必为 [0]： *)

Lemma subtract_slowly_leaves_X_eq_0 : forall s s',
  s =[ subtract_slowly ]=> s' -> s' X = 0.
Proof.
  intros s s' H. unfold subtract_slowly in H.
  apply while_ends_guard_false in H.
  simpl in H. rewrite negb_false_iff in H.
  rewrite Nat.eqb_eq in H. apply H.
Qed.

Lemma noninterferent_subtract_slowly_LXP :
  noninterferent_com LXP subtract_slowly.
Proof.
  unfold noninterferent_com, pub_equiv.
  intros s1 s2 s1' s2' H H1 H2 x Hx.
  apply LXP_public in Hx. subst.
  apply subtract_slowly_leaves_X_eq_0 in H1. rewrite H1.
  apply subtract_slowly_leaves_X_eq_0 in H2. rewrite H2.
  reflexivity.
Qed.

Print subtract_slowly.
(* = <{ while X <> 0 do *)
(*        Z := Z - 1;   *)
(*        X := X - 1    *)
(*      end }>.         *)

(** 现在我们换成另一个标签映射 [LZP]，在此映射下 [subtract_slowly] 是不安全的。
    这是一个通过隐式流导致泄漏的典型例子：循环迭代次数取决于机密变量 [X]，
    而每次迭代都会递减公开变量 [Z]，因此 [Z] 的最终值泄漏了 [X] 的初始值。 *)

Definition LZP : label_map := (Z !-> public; __ !-> secret).

Lemma LZP_public : forall x, LZP x = public -> x = Z.
Proof.
  unfold LZP. intros x Hx.
  destruct (eqb_spec x Z).
  - subst. reflexivity.
  - rewrite t_update_neq in Hx.
    + rewrite t_apply_empty in Hx. discriminate.
    + intro contra. subst. contradiction.
Qed.

Lemma interferent_subtract_slowly_LZP :
  ~noninterferent_com LZP subtract_slowly.
Proof.
  unfold noninterferent_com, subtract_slowly, pub_equiv.
  intros Hc.
  remember (X !-> 1; Z !-> 2) as s1.
  remember (X !-> 0; Z !-> 2) as s2.
  (* [s1]（其中 [X = 1]）执行一次循环体并在 [s1'] 处结束…… *)
  remember (X !-> 0; Z !-> 1; X !-> 1; Z !-> 2) as s1'.
  (* ……而 [s2]（其中 [X = 0]）不会进入循环，因此 [s2' = s2]。 *)
  remember (X !-> 0; Z !-> 2) as s2'.
  specialize (Hc s1 s2 s1' s2').
  assert (contra: s1' Z = s2' Z).
  { eapply Hc.
    - intros. eapply LZP_public in H. subst.
      rewrite t_update_neq; [| discriminate].
      rewrite t_update_eq.
      rewrite t_update_neq; [| discriminate].
      rewrite t_update_eq. reflexivity.
    - eapply E_WhileTrue with (st':= s1').
      + subst. simpl. reflexivity.
      + unfold subtract_slowly_body. eapply E_Seq.
        * eapply E_Asgn. reflexivity.
        * subst. simpl. eapply E_Asgn. reflexivity.
      + eapply E_WhileFalse. subst. simpl. reflexivity.
    - subst. eapply E_WhileFalse. simpl. reflexivity.
    - unfold LZP. rewrite t_update_eq. reflexivity. }
  subst. rewrite t_update_neq in contra; [| discriminate].
  rewrite t_update_eq in contra.
  rewrite t_update_neq in contra; [| discriminate].
  rewrite t_update_eq in contra. discriminate contra.
Qed.

(** **** 练习： 2 stars，标准，可选 (noninterferent_fact_in_coq_LXP)

    作为练习，我们证明 [Imp] 中的 [fact_in_coq] 不会将 [Y] 或 [Z]
    的初始值泄漏给 [X]： *)

Print fact_in_coq.
(* = <{ Z := X;                    *)
(*      Y := 1;                    *)
(*      while Z <> 0 do            *)
(*        Y := Y * Z;              *)
(*        Z := Z - 1               *)
(*      end }>.                    *)

(** 原因之一在于变量 [X] 从未被赋值。我们可以一劳永逸地刻画这一性质：
    一条命令不会改变任何它未曾赋值的变量： *)

Fixpoint assigned_in (c : com) (x : string) : bool :=
  match c with
  | <{ skip }> => false
  | <{ y := _ }> => (x =? y)%string
  | <{ c1 ; c2 }> => assigned_in c1 x || assigned_in c2 x
  | <{ if _ then c1 else c2 end }> =>
      assigned_in c1 x || assigned_in c2 x
  | <{ while _ do c1 end }> => assigned_in c1 x
  end.

Lemma ceval_preserves_unassigned : forall c s s' x,
  s =[ c ]=> s' -> assigned_in c x = false -> s x = s' x.
Proof.
  intros c s s' x Heval. induction Heval; simpl; intros Hna.
  - reflexivity.
  - apply String.eqb_neq in Hna.
    rewrite t_update_neq; [reflexivity | congruence].
  - apply orb_false_iff in Hna. destruct Hna as [H1 H2].
    rewrite IHHeval1; [| assumption]. apply IHHeval2. assumption.
  - apply orb_false_iff in Hna. apply IHHeval. apply Hna.
  - apply orb_false_iff in Hna. apply IHHeval. apply Hna.
  - reflexivity.
  - rewrite IHHeval1; [| assumption]. apply IHHeval2. assumption.
Qed.

(** 因此 [fact_in_coq] 保持 [X] 不变：它只对 [Z] 和 [Y] 赋值，从未对 [X] 赋值。 *)
Lemma fact_in_coq_preserves_X : forall s s',
  s =[ fact_in_coq ]=> s' -> s X = s' X.
Proof.
  intros s s' H. eapply ceval_preserves_unassigned.
  - apply H.
  - reflexivity.
Qed.

Lemma noninterferent_fact_in_coq_LXP :
  noninterferent_com LXP fact_in_coq.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准，可选 (noninterferent_fact_in_coq_LZP)

    同一个 [fact_in_coq] 在标签映射 [LZP]（其中 [Z] 为公开，[X]、[Y] 为机密）
    下【同样】满足非干扰性，但其原因与在 [LXP] 下截然不同。在这里 [Z] 【确实】
    被赋值了（实际上 [Z := X] 甚至把机密变量 [X] 复制给了它！），但随后的循环
    [while Z <> 0 do ...; Z := Z - 1 end] 又将 [Z] 递减回 [0]，因此无论机密值
    为何，最终的 [Z] 总是 [0]。（这与 [subtract_slowly] 使 [X] 最终等于 [0] 类似。） *)

Lemma fact_in_coq_leaves_Z_eq_0 : forall s s',
  s =[ fact_in_coq ]=> s' -> s' Z = 0.
Proof.
  unfold fact_in_coq. intros s s' H0. invert H0. invert H5.
  apply while_ends_guard_false in H6.
  simpl in H6. rewrite negb_false_iff in H6.
  rewrite Nat.eqb_eq in H6. apply H6.
Qed.

Lemma noninterferent_fact_in_coq_LZP :
  noninterferent_com LZP fact_in_coq.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 带循环 Imp 程序的 SME *)

(** 在存在 while 循环时，SME 的定义同样需要是一个关系，其类型与 [ceval] 类似： *)

Check ceval : com -> state -> state -> Prop.

Definition sme_com (L:label_map) (c:com) (s s':state) : Prop :=
  exists ps ss, split_state s L public =[ c ]=> ps /\
    s =[ c ]=> ss /\
    merge_states ps ss L = s'.

(** **** 练习： 2 stars，标准 (sme_com_YtoX)

    作为热身，下面给出一个具体计算，展示 [sme_com] 如何改变泄漏信息的程序行为：
    在 SME 下运行 [X := Y] 会将 [X] 设为 [0]，因为公开运行中机密变量 [Y]
    已被清零。

    （提示：若想让证明更优雅，可以使用 [merge_states_update_pub]、
    [merge_state_pub_equiv] 和 [pub_equiv_split_state] 在不展开定义的情况下
    消除最终的 [merge_states] 目标。） *)

Lemma sme_com_YtoX :
  sme_com LXP <{ X := Y }> (Y !-> 5) (X !-> 0; Y !-> 5).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 为了陈述 [sme_com] 的安全性，我们需要泛化非干扰性的定义，
    使其不仅适用于 [ceval]，也适用于任意求值关系，包括 [sme_com L]。 *)

Definition noninterferent_com_R (R:com->state->state->Prop) L c :=
  forall s1 s2 s1' s2',
  pub_equiv L s1 s2 ->
  R c s1 s1' ->
  R c s2 s2' ->
  pub_equiv L s1' s2'.

(** 证明 [sme_com] 满足非干扰性的思路与之前相同，但现在需要依赖 [ceval] 的
    确定性。这一点对状态变换器函数而言是显而易见的，但对求值关系则并非显然。 *)

Check ceval_deterministic : forall (c : com) (st st1 st2 : state),
    st =[ c ]=> st1 ->
    st =[ c ]=> st2 ->
    st1 = st2.

Theorem noninterferent_com_sme : forall L c,
  noninterferent_com_R (sme_com L) L c.
Proof.
  unfold noninterferent_com_R, sme_com.
  intros L c s1 s2 s1' s2' H [ps1 [ss1 [H1p [H1s H1m]]]]
                             [ps2 [ss2 [H2p [H2s H2m]]]].
  subst. rewrite pub_equiv_split_iff in H. unfold pub_equiv_split in H.
  apply functional_extensionality in H. rewrite H in H1p.
  rewrite (ceval_deterministic _ _ _ _ H1p H2p).
  apply pub_equiv_merge_states.
Qed.

(** 事实证明，我们只能为满足非干扰性的程序证明一个较弱版本的透明性，
    而这与非终止有关（下文将进一步讨论）。 *)

(** 更具体地说，我们只能证明 [sme_com] 的一次执行蕴含 [ceval] 的一次执行： *)

Theorem somewhat_transparent_sme_com : forall L c,
  noninterferent_com L c ->
  (forall s s', (sme_com L) c s s' -> s =[ c ]=> s').
Proof.
  unfold noninterferent_com, sme_com.
  intros L c Hni s s' [ps [ss [Hp [Hs Hm]]]]. subst s'.
    assert(H:pub_equiv L s (split_state s L public)).
    { apply pub_equiv_sym. apply pub_equiv_split_state. }
    specialize (Hni s (split_state s L public) ss ps H Hs Hp).
    apply pub_equiv_sym in Hni. apply merge_state_pub_equiv in Hni.
    rewrite Hni. apply Hs.
Qed.

(** 但我们无法证明反向蕴含，因为从状态 [s] 出发能够终止的命令，
    从状态 [split_state s L public] 出发时未必仍然能够终止，而证明 [sme_com]
    恰恰需要后者终止。 *)

(** [StaticIFC] 中的【程序划分|Program Partitioning】机制恰好能克服这一局限：
    它不在机密清零的状态上运行整个程序，而是只运行程序的【公开切片|Public Slice】
    （即删去受机密数据守卫的代码），因此只要原程序终止，公开切片就必然终止。
    这使得划分执行能够对所有程序强制执行非干扰性，同时对良型程序保持【完全透明】。 *)

(** 尽管如此，我们似乎仍然可以做大部分无 while 循环设定下的事情，包括 SME
    （只是不再完全透明）。那么循环与非终止究竟有什么特别之处呢？

    确实有！让我们再看一眼非干扰性的定义：

Definition noninterferent_com L c := forall s1 s2 s1' s2',
  pub_equiv L s1 s2 ->
  s1 =[ c ]=> s1' ->
  s2 =[ c ]=> s2' ->
  pub_equiv L s1' s2'.

    它表示：对于任意两次【终止的】执行，若初始状态在公开变量上一致，
    则最终状态在公开变量上也一致。传统上这被称为
    【终止不敏感非干扰性|Termination-Insensitive Noninterference】（TINI），
    因为它不将非终止视为攻击者可观察的现象。 *)

(** 特别地，下面这个程序在 TINI 意义下是【安全】的： *)

Definition termination_leak : com :=
  <{ if Y = 0                    (* Y 是机密变量 *)
     then while true do skip end (* 若 Y = 0 则无限循环 *)
     else skip                   (* 若 Y <> 0 则立即终止 *)
     end }>.

(** 我们使用 Imp 中的一道课后习题引理： *)
Check loop_never_stops : forall st st',
  ~(st =[ loop ]=> st').

Definition tini_secure_termination_leak :
  noninterferent_com LXP termination_leak.
Proof.
  unfold noninterferent_com, termination_leak, pub_equiv.
  intros s1 s2 s1' s2' H H1 H2 x Hx. apply LXP_public in Hx.
  subst. specialize (H X LXPX).
  invert H1.
  + apply loop_never_stops in H8. contradiction.
  + invert H8. invert H2.
    * apply loop_never_stops in H8. contradiction.
    * invert H8. assumption.
Qed.

(* ################################################################# *)
(** * 终止敏感非干扰性 *)

(** 我们可以给出一个更强的安全性定义，以禁止此类非终止泄漏。传统上这被称为
    【终止敏感非干扰性|Termination-Sensitive Noninterference】（TSNI），
    定义如下： *)

Definition tsni_com_R (R:com->state->state->Prop) L c :=
  forall s1 s2 s1',
  R c s1 s1' ->
  pub_equiv L s1 s2 ->
  (exists s2', R c s2 s2' /\ pub_equiv L s1' s2').

(** 首先来看一个确实满足 TSNI 的简单程序。注意，与 [noninterferent_com] 不同，
    这里你必须【构造出】第二次运行并证明其终止（即 [exists s2']）。 *)

(** **** 练习： 2 stars，标准 (tsni_incX) *)
Lemma tsni_incX : tsni_com_R ceval LXP <{ X := X + 1 }>.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 我们可以证明 [termination_leak] 不满足 TSNI： *)

Definition tsni_insecure_termination_leak :
  ~tsni_com_R ceval LXP termination_leak.
Proof.
  unfold tsni_com_R, termination_leak.
  intros Hc.
  specialize (Hc (X !-> 0 ; Y !-> 1) (X !-> 0 ; Y !-> 0)
                 (X !-> 0 ; Y !-> 1)).
  assert (HH : (X !-> 0; Y !-> 1) =[ termination_leak ]=>
               (X !-> 0; Y !-> 1)).
  { clear. unfold termination_leak. apply E_IfFalse.
    - reflexivity.
    - apply E_Skip. }
  specialize (Hc HH). clear HH.
  assert (H: forall x, LXP x = public ->
                       (X !-> 0; Y !-> 1) x = (X !-> 0; Y !-> 0) x).
  { clear Hc. intros x H. apply LXP_public in H. subst. reflexivity. }
  specialize (Hc H). clear H.
  destruct Hc as [s2' [Hc _]].
  invert Hc.
  - apply loop_never_stops in H5. contradiction.
  - simpl in H4. discriminate.
Qed.

(** 更一般地，我们可以证明 TSNI 严格强于 TINI（即 [noninterferent_com]）。 *)

Lemma tsni_noninterferent : forall L c,
  tsni_com_R ceval L c ->
  noninterferent_com_R ceval L c.
Proof.
  unfold noninterferent_com_R, tsni_com_R.
  intros L c Htsni s1 s2 s1' s2' Hequiv H1 H2.
  specialize (Htsni s1 s2 s1' H1 Hequiv).
  destruct Htsni as [s2'' [H2' Hequiv']].
  rewrite (ceval_deterministic _ _ _ _ H2 H2').
  apply Hequiv'.
Qed.

(** 反向蕴含在一般情况下并不成立，上文已经证明 [termination_leak] 程序
    就是一个反例： *)

Lemma noninterferent_not_tsni :
  ~ (forall L c, noninterferent_com_R ceval L c ->
                 tsni_com_R ceval L c).
Proof.
  intros H. apply tsni_insecure_termination_leak.
  apply H. apply tini_secure_termination_leak.
Qed.

(** 反向蕴含仅对总是终止的程序成立（例如上面除 [termination_leak] 之外的
    大多数简单例子）。 *)

Lemma terminating_noninterferent_tsni: forall L c,
  (forall s, exists s', s =[ c ]=> s') ->
  noninterferent_com_R ceval L c ->
  tsni_com_R ceval L c.
Proof.
  unfold noninterferent_com_R, tsni_com_R.
  intros L c Hterminating Hni s1 s2 s1' H Eq.
  destruct (Hterminating s2) as [s2' H'].
  exists s2'; split; [assumption|].
  apply Hni with (s1 := s1) (s2 := s2); assumption.
Qed.

(** 例如，由于 [subtract_slowly] 在每个初始状态上都会终止（[X] 不断递减至 [0]），
    其 TSNI 性质可以直接由 [terminating_noninterferent_tsni] 推出。 *)

Lemma subtract_slowly_terminates : forall s,
  exists s', s =[ subtract_slowly ]=> s'.
Proof.
  unfold subtract_slowly. intros s. remember (s X) as n eqn:Hn.
  generalize dependent s. induction n as [| n IH]; intros s Hn.
  - exists s. apply E_WhileFalse. simpl. rewrite <- Hn. reflexivity.
  - assert (Hn'' : n = (X !-> s X - 1; Z !-> s Z - 1; s) X).
    { rewrite t_update_eq. lia. }
    destruct (IH _ Hn'') as [s' Hs'].
    exists s'. eapply E_WhileTrue with (st' := (X !-> s X - 1; Z !-> s Z - 1; s)).
    + simpl. rewrite <- Hn. reflexivity.
    + unfold subtract_slowly_body. eapply E_Seq.
      * eapply E_Asgn. reflexivity.
      * eapply E_Asgn. reflexivity.
    + apply Hs'.
Qed.

Definition tsni_secure_subtract_slowly :
  tsni_com_R ceval LXP subtract_slowly.
Proof.
  apply terminating_noninterferent_tsni.
  - apply subtract_slowly_terminates.
  - apply noninterferent_subtract_slowly_LXP.
Qed.

(** 现在看一个 TSNI 更有意思的应用：事实证明，[sme_com] 对满足 TSNI 的程序
    是完全透明的。 *)

Theorem tsni_transparent_sme_com : forall L c,
  tsni_com_R ceval L c ->
  (forall s s', s =[ c ]=> s' <-> (sme_com L) c s s').
Proof.
  unfold tsni_com_R, sme_com.
  intros L c Hni s s'.
  assert(HH:pub_equiv L s (split_state s L public)).
    { apply pub_equiv_sym. apply pub_equiv_split_state. }
  split.
  - intros H. specialize (Hni s (split_state s L public) s' H HH).
    destruct Hni as [s'' [Heval Hequiv]].
    exists s''. exists s'. split.
    + assumption.
    + split.
      * assumption.
      * apply merge_state_pub_equiv. apply pub_equiv_sym. assumption.
  - intros [ps [ss [Hp [Hs Hm]]]]. subst s'.
    specialize (Hni s (split_state s L public) ss Hs HH).
    destruct Hni as [s' [Hp' Hni]].
    rewrite (ceval_deterministic _ _ _ _ Hp Hp').
    apply pub_equiv_sym in Hni. apply merge_state_pub_equiv in Hni.
    rewrite Hni. apply Hs.
Qed.

(** 不幸的是，[sme_com] 并不能【强制执行】TSNI，而且在我们当前的设定下
    这很难修复：当前程序只在结束时返回一个结果（即最终状态），而 [sme_com]
    会合并公开执行和机密执行的结果。相反，SME 通常定义在带有交互式 IO 的
    设定中，允许公开输出和机密输出在执行过程中各自独立地产生
    [Devriese and Piessens 2010] (in Bib.v)。在那种设定下，已有研究表明某一版本的 SME
    能透明地强制执行一种称为【间接终止敏感非干扰性|Indirect TSNI】的非干扰性变体
    [Ngo et al 2018] (in Bib.v)。 *)

(* ================================================================= *)
(** ** 可选：展示 SME 无法强制执行 TSNI 的反例 *)

(** 我们构造一个不满足 TSNI 的反例命令，并证明同一对公开等价的初始状态 [s1]
    和 [s2] 同样可以用于说明该命令在 [sme_com] 下运行时依然不满足 TSNI。

    具体而言，我们在下面选取 [s1] 使得该命令能够终止，且将机密变量 Y 清零对
    [s1] 没有影响；选取 [s2] 使得该命令陷入循环，这意味着在 [sme_com] 下从 [s2]
    出发执行时它同样会陷入循环。 *)

Section TSNICOUNTER.

Definition counter : com := <{ while (Y = 1) do skip end; X := 1 }>.

Definition s1: state := X !-> 0; Y !-> 0; empty_st.
Definition s2: state := X !-> 0; Y !-> 1; empty_st.
Definition s1': state := X !-> 1; s1.

Lemma counter_s1_terminates_s1': s1 =[ counter ]=> s1'.
Proof.
  unfold counter, s1. eapply E_Seq.
  - eapply E_WhileFalse. simpl. reflexivity.
  - eapply E_Asgn. simpl. reflexivity.
Qed.

Lemma counter_s2_loops : forall s2',
  ~ (s2 =[ counter ]=> s2').
Proof.
  unfold counter. intros s2' Hcontra.

  assert (NSTOP: forall s s', s Y = 1 ->
                         s =[ while Y = 1 do skip end ]=> s' ->
                         False).
  { clear. intros.
    remember <{ while Y = 1 do skip end }> as loopdef
             eqn:Heqloopdef.
    generalize dependent H.
    induction H0; try (discriminate Heqloopdef).
    (* E_WhileFalse *)
    - intros HY.
      injection Heqloopdef as H0 H1. subst.
      simpl in H. rewrite HY in H. discriminate H.
    (* E_WhileTrue *)
    - intros HY.
      injection Heqloopdef as H0 H1. subst.
      inversion H0_; subst. eapply IHceval2; eauto. }

  inversion Hcontra; subst. eapply NSTOP in H1; auto.
Qed.

Lemma initial_pub_equiv: pub_equiv LXP s1 s2.
Proof.
  unfold s1, s2, pub_equiv. intros.
  eapply LXP_public in H. subst.
  repeat rewrite t_update_eq. reflexivity.
Qed.

Lemma not_tsni_counter :
  ~ (tsni_com_R ceval LXP counter).
Proof.
  intros Htsni. unfold tsni_com_R in Htsni.
  specialize (Htsni _ _ _ counter_s1_terminates_s1' initial_pub_equiv).
  destruct Htsni as [s2' [D _]].
  eapply counter_s2_loops. eassumption.
Qed.

Lemma sme_counter_s1_terminates_s1' : sme_com LXP counter s1 s1'.
Proof.
  unfold sme_com, counter.
  exists s1', s1'.
  split; [|split].
  - assert (Hsplit: split_state s1 LXP public = s1).
    { apply functional_extensionality. intros x.
      destruct (LXP x) eqn:Hx.
      - apply split_state_public_id. assumption.
      - (* [x] 是机密变量，且 [s1] 在所有机密变量上均为零 *)
        rewrite split_state_secret_zero; try assumption.
        unfold s1. symmetry.
        destruct (String.eqb_spec X x).
        + subst. apply t_update_eq.
        + rewrite t_update_neq; try assumption.
          destruct (String.eqb_spec Y x).
          * subst. apply t_update_eq.
          * rewrite t_update_neq; try assumption. apply t_apply_empty. }
    rewrite Hsplit. eapply counter_s1_terminates_s1'.
  - eapply counter_s1_terminates_s1'.
  - eapply functional_extensionality. intros x.
    unfold merge_states, LXP.
    destruct ((X !-> public; __ !-> secret) x); reflexivity.
Qed.

Lemma sme_counter_s2_loops: forall s2',
  ~ (sme_com LXP counter s2 s2').
Proof.
  unfold not, sme_com. intros s2' H.
  destruct H as [ps [ss [A [B C]]]].
  eapply counter_s2_loops. eassumption.
Qed.

Lemma not_tsni_sme_com :
  ~ (tsni_com_R (sme_com LXP) LXP counter).
Proof.
  intros Htsni. unfold tsni_com_R in Htsni.
  specialize (Htsni _ _ _ sme_counter_s1_terminates_s1' initial_pub_equiv).
  destruct Htsni as [s2' [D _]].
  eapply sme_counter_s2_loops. eassumption.
Qed.

End TSNICOUNTER.

(* 2026-12-11 18:08 *)
