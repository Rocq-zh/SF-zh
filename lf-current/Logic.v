(** * Logic: Rocq 中的逻辑系统 *)

Set Warnings "-notation-overridden".
Require Nat.
From LF Require Export Tactics.

(** 我们已经见过很多数学陈述句（即【命题】），
    以及用证据展示其正确性的方法（即【证明】）。特别是，
    我们用过大量的【相等性命题】（[e1 = e2]）、蕴含式（[P -> Q]）和量化命题
    （[forall x, P x]）。本章将看到 Rocq 如何做这类逻辑推理。

    细节之前，先说说数学表达式在 Rocq 中的地位。
    Rocq 是一门有【类型|Type】的语言：一切有意义的表达式都有类型。
    逻辑语句也不例外。我们要在 Rocq 中证明的语句，类型都叫 [Prop]，
    即【命题类型】。可以用 [Check] 查看： *)

Check (forall n m : nat, n + m = m + n) : Prop.

(** 注意：【所有】语法良构的命题，无论是否为真，其类型均为 [Prop]。 *)

(** 简单来说，【是】一个命题与该命题【可以证明】是两回事。 *)

Check 2 = 2 : Prop.

Check 3 = 2 : Prop.

Check forall n : nat, n = 2 : Prop.

(** 命题除了有类型，还是【一等的|First-Class】实体：
    在 Rocq 里，我们可以像操作其它实体一样操作命题。 *)

(** 到目前为止，我们已经知道命题可以出现在 [Theorem]（还有 [Lemma] 以及
    [Example]）的声明中了。 *)

Theorem plus_2_2_is_4 :
  2 + 2 = 4.
Proof. reflexivity.  Qed.

(** 不过命题还可以用在其它地方。例如，我们可以用 [Definition]
    为命题取名，就像为其它表达式取名一样。 *)

Definition plus_claim : Prop := 2 + 2 = 4.
Check plus_claim : Prop.

(** 之后可在任何需要该命题处使用这个名字，例如作 [Theorem]
    声明中的断言： *)

Theorem plus_claim_is_true :
  plus_claim.
Proof. reflexivity.  Qed.

(** 也可以写【参数化|Parameterized】的命题：接受某些类型的参数，
    返回一个命题的函数。 *)

(** 例如，以下函数接受某个数字，返回一个命题断言该数字等于 3： *)

Definition is_three (n : nat) : Prop :=
  n = 3.
Check is_three : nat -> Prop.

(** 在 Rocq 中，返回命题的函数可以说是定义了其参数的【性质|Property】。

    例如，以下（多态的）性质定义了常见的【单射函数|Injective Function】的概念。 *)

Definition injective {A B} (f : A -> B) : Prop :=
  forall x y : A, f x = f y -> x = y.

Lemma succ_inj : injective S.
Proof.
  intros x y H. injection H as H1. apply H1.
Qed.

(** 相等关系运算符 [=] 也是一个返回 [Prop] 的函数。

    表达式 [n = m] 只是 [eq n m] 的语法糖（它使用 [Notation]
    机制定义在 Rocq 标准库中）。

    由于 [eq] 可被用于任何类型的元素，因此它也是多态的： *)

Check @eq : forall A : Type, A -> A -> Prop.

(** （注意写的是 [@eq] 而非 [eq]：[eq] 的类型参数 [A] 是隐式声明的，
    要看到 [eq] 的完整类型，得关掉隐式参数的类型推断。） *)

(* ################################################################# *)
(** * 逻辑联结词 *)

(* ================================================================= *)
(** ** 合取 *)

(** 命题 [A] 与 [B] 的【合取|Conjunction】，或者说【逻辑与|Logical And】，
    写作 [A /\ B]，表示一个 [A] 与 [B] 均为真的断言。 *)

Example and_example : 3 + 4 = 7 /\ 2 * 2 = 4.

(** 证明合取的命题通常使用 [split] 策略。它会分别为语句的两部分生成两个子目标： *)

Proof.
  split.
  - (* 3 + 4 = 7 *) reflexivity.
  - (* 2 * 2 = 4 *) reflexivity.
Qed.

(** 对任意命题 [A] 和 [B]：若 [A] 真且 [B] 真，则 [A /\ B] 真。
    Rocq 库提供 [conj] 来做这件事。 *)

Check @conj : forall A B : Prop, A -> B -> A /\ B.

(** 按前提应用定理会生成同样多的子目标。
    所以可以用 [conj] 达到与 [split] 相同的效果。 *)

Example and_example' : 3 + 4 = 7 /\ 2 * 2 = 4.
Proof.
  apply conj.
  - (* 3 + 4 = 7 *) reflexivity.
  - (* 2 + 2 = 4 *) reflexivity.
Qed.

(** **** Exercise: 2 stars, standard (plus_is_O) *)

Example plus_is_O :
  forall n m : nat, n + m = 0 -> n = 0 /\ m = 0.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 以上就是证明合取语句的方法。要反过来使用，即【使用】合取假设来帮助证明时，
    我们会采用 [destruct] 策略。 *)

(** 若语境中有形如 [A /\ B] 的假设 [H]，
    则 [destruct H as [HA HB]] 会移除 [H]，加入两个新假设：
    [HA] 断言 [A] 真，[HB] 断言 [B] 真。 *)

Lemma and_example2 :
  forall n m : nat, n = 0 /\ m = 0 -> n + m = 0.
Proof.
  (* WORKED IN CLASS *)
  intros n m H.
  destruct H as [Hn Hm].
  rewrite Hn. rewrite Hm.
  reflexivity.
Qed.

(** 和往常一样，可以在引入 [H] 的同时解构它，
    不必先引入再解构： *)

Lemma and_example2' :
  forall n m : nat, n = 0 /\ m = 0 -> n + m = 0.
Proof.
  intros n m [Hn Hm].
  rewrite Hn. rewrite Hm.
  reflexivity.
Qed.

(** 为什么我们要麻烦地将 [n = 0] 和 [m = 0] 这两个假设放一条合取语句中呢？
    完全可以用两条独立的前提来陈述此定理啊： *)

Lemma and_example2'' :
  forall n m : nat, n = 0 -> m = 0 -> n + m = 0.
Proof.
  intros n m Hn Hm.
  rewrite Hn. rewrite Hm.
  reflexivity.
Qed.

(** 就此定理而言，两种写法都行。但学会用合取假设很重要：
    合取常出现在证明中段，大型开发里尤其如此。
    下面是个简单例子： *)

Lemma and_example3 :
  forall n m : nat, n + m = 0 -> n * m = 0.
Proof.
  intros n m H.
  apply plus_is_O in H.
  destruct H as [Hn Hm].
  rewrite Hn. reflexivity.
Qed.

(** 另一种常见情形：已知 [A /\ B]，但某处只需要 [A] 或 [B]。
    这时可用 [destruct] 解构（或许作为 [intros] 的一部分），
    并用下划线模式 [_] 丢掉不需要的那一半。 *)

Lemma proj1 : forall P Q : Prop,
  P /\ Q -> P.
Proof.
  intros P Q HPQ.
  destruct HPQ as [HP _].
  apply HP.  Qed.

(** **** Exercise: 1 star, standard, optional (proj2) *)
Lemma proj2 : forall P Q : Prop,
  P /\ Q -> Q.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 最后，有时要调整合取的顺序，或对多层合取重新分组。
    下面的交换律与结合律很方便。 *)

Theorem and_commut : forall P Q : Prop,
  P /\ Q -> Q /\ P.
Proof.
  intros P Q [HP HQ].
  split.
    - (* left *) apply HQ.
    - (* right *) apply HP.  Qed.

(** **** Exercise: 1 star, standard (and_assoc)

    在以下结合律的证明中，注意【嵌套】的 [intros] 模式是如何将
    [H : P /\ (Q /\ R)] 拆分为 [HP : P]、[HQ : Q] 和 [HR : R] 的。
    请从那里开始完成证明。 *)

Theorem and_assoc : forall P Q R : Prop,
  P /\ (Q /\ R) -> (P /\ Q) /\ R.
Proof.
  intros P Q R [HP [HQ HR]].
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 顺便一提，中缀记法 [/\] 只是 [and A B] 的语法糖而已；
    [and] 是 Rocq 中将两个命题合并成一个命题的运算符。 *)

Check and : Prop -> Prop -> Prop.

(* ================================================================= *)
(** ** 析取 *)

(** 另一个重要联结词是【析取|Disjunction】，即两命题的【逻辑或|Logical Or】：
    [A] 或 [B] 之一为真时，[A \/ B] 为真。中缀记法表示 [or A B]，
    其中 [or : Prop -> Prop -> Prop]。 *)

(** 为在证明中用析取假设，需要分类讨论。它和 [nat] 之类的数据类型一样，
    可用 [destruct] 显式拆分，或用 [intros] 模式隐式拆分： *)

Lemma factor_is_O:
  forall n m : nat, n = 0 \/ m = 0 -> n * m = 0.
Proof.
  (* 此引入模式会隐式地对 [n = 0 \/ m = 0] 进行分类讨论... *)
  intros n m [Hn | Hm].
  - (* 在这里 [n = 0] *)
    rewrite Hn. reflexivity.
  - (* 在这里 [m = 0] *)
    rewrite Hm. rewrite <- mult_n_O.
    reflexivity.
Qed.

(** 对析取 [A \/ B] 分类讨论时，要完成两个证明任务：
    分别在 [A] 与 [B] 的假设下证明该命题。

    注意分类讨论模式（[Hn | Hm]）可以给子目标中的假设命名。 *)

(** 相应地，要证析取命题，只需证其中一边成立。
    我们可以用 [left] 和 [right] 策略来选取命题。顾名思义，[left]
    会选取待析取证命题的左边，而 [right] 则会选取它的右边。
    下面是一种平凡的用法... *)

Lemma or_intro_l : forall A B : Prop, A -> A \/ B.
Proof.
  intros A B HA.
  left.
  apply HA.
Qed.

(** ...而这个更有趣的示例则同时需要 [left] 和 [right]： *)

Lemma zero_or_succ :
  forall n : nat, n = 0 \/ n = S (pred n).
Proof.
  (* WORKED IN CLASS *)
  intros [|n'].
  - left. reflexivity.
  - right. reflexivity.
Qed.

(** **** Exercise: 2 stars, standard (mult_is_O) *)
Lemma mult_is_O :
  forall n m, n * m = 0 -> n = 0 \/ m = 0.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard (or_commut) *)
Theorem or_commut : forall P Q : Prop,
  P \/ Q  -> Q \/ P.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 假命题与否定 *)

(** 目前我们主要在证【真】：加法结合律、列表连接结合律，等等。
    我们也关心【否定】：证明某命题【不】真。在 Rocq 中，
    否定语句用逻辑否定运算符 [~] 表达。 *)

(** 为了理解否定背后的原理，我们需要回想一下[Tactics]一章中的【爆炸原理】。
    爆炸原理断言，当我们假设了矛盾存在时，就能推出任何命题。

    遵循这一直觉，我们可以将 [~ P]（即非 [P]）定义为 [forall Q, P -> Q]。 *)

(** 不过 Rocq 选了稍不同但等价的写法：把 [~ P] 定义为 [P -> False]，
    其中 [False] 是标准库里特设的不可证命题。 *)

Module NotPlayground.

Definition not (P:Prop) := P -> False.

Check not : Prop -> Prop.

Notation "~ x" := (not x) : type_scope.

End NotPlayground.

(** [False] 是矛盾性命题，爆炸原理对它也适用。若语境里出现 [False]，
    可用 [destruct] 完成任何待证目标。 *)

Theorem ex_falso_quodlibet : forall (P:Prop),
  False -> P.
Proof.
  intros P contra.
  destruct contra.  Qed.

(** 拉丁文 _'ex falso quodlibet'_ 字面意为「从谬误出发，
    什么都能证」。这也是爆炸原理的另一个常见名字。 *)

(** **** Exercise: 2 stars, standard, optional (not_implies_our_not)

    证明 Rocq 对否定的定义蕴含前面提到的直觉上的定义。

   提示：熟悉 Rocq 对 [not] 的定义后，你会发现在证明开头
    用 [unfold not] 很有帮助。 *)

Theorem not_implies_our_not : forall (P:Prop),
  ~ P -> (forall (Q:Prop), P -> Q).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 不等性是十分常见的否定句的示例，，它有一个特别的记法：*)

Notation "x <> y" := (~(x = y)) : type_scope.

(** 例如： *)

Theorem zero_not_one : 0 <> 1.
Proof.
  (** 命题 [0 <> 1] 与 [~(0 = 1)] 完全相同，也就是
      [not (0 = 1)]，它会展开为 [(0 = 1) -> False]。
      （我们在这里显式使用 [unfold not] 来说明这一点，
      但通常可以省略它。） *)
  unfold not.
  (** 要证明一个【不等式|Inequality】，我们可以假设相反的等式... *)
  intros contra.
  (** ...并从中推出【矛盾|Contradiction】。在这里，
      等式 [O = S O] 与构造子 [O] 和 [S] 的不相交性相矛盾，
      因此 [discriminate] 可以处理它。 *)
  discriminate contra.
Qed.

(** 要习惯在 Rocq 中处理否定，需要一点练习。即便【你】完全看得出
    某个否定断言为何成立，开头仍可能觉得棘手：
    不知如何让 Rocq 理解它！

    下面先证几个熟悉的事实，帮你热身。 *)

Theorem not_False :
  ~ False.
Proof.
  unfold not. intros H. destruct H. Qed.

Theorem contradiction_implies_anything : forall P Q : Prop,
  (P /\ ~P) -> Q.
Proof.
  (* WORKED IN CLASS *)
  intros P Q [HP HNP]. unfold not in HNP.
  apply HNP in HP. destruct HP.  Qed.

Theorem double_neg : forall P : Prop,
  P -> ~~P.
Proof.
  (* WORKED IN CLASS *)
  intros P H. unfold not. intros G. apply G. apply H.  Qed.

(** **** Exercise: 2 stars, advanced, optional (double_neg_informal)

    请写出 [double_neg] 的【非形式化】证明：

   【定理】：对于任何命题 [P] 而言，[P] 蕴含 [~~P]。 *)

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_double_neg_informal : option (nat*string) := None.
(** [] *)

(** **** Exercise: 1 star, standard, especially useful (contrapositive) *)
Theorem contrapositive : forall (P Q : Prop),
  (P -> Q) -> (~Q -> ~P).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard (not_both_true_and_false) *)
Theorem not_both_true_and_false : forall P : Prop,
  ~ (P /\ ~P).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, advanced (not_PNP_informal)

    请写出 [forall P : Prop, ~(P /\ ~P)] 的非形式化证明。 *)

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_not_PNP_informal : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard (de_morgan_not_or)

    【德摩根律|De Morgan's Laws】以 Augustus De Morgan 命名，
    描述了否定如何与合取和【析取|Disjunction】交互。以下法则表明，
    「析取的否定就是否定的合取」。还有一个【对偶|Dual】法则
    [de_morgan_not_and_not]，我们将在本章末尾回到它。 *)
Theorem de_morgan_not_or : forall (P Q : Prop),
    ~ (P \/ Q) -> ~P /\ ~Q.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard, optional (not_S_inverse_pred)

    由于我们处理的是自然数，因此可以否证 [S] 和 [pred] 互为逆： *)
Lemma not_S_pred_n : ~(forall n : nat, S (pred n) = n).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 由于不等性包含一个否定，因此在能够熟练地使用它前还需要一些练习。
    这里有个有用的技巧：

    如果你需要证明某个目标不可能时（例如当前的目标陈述为
    [false = true]），请使用 [ex_falso_quodlibet] 将该目标转换为 [False]。

    如果在当前语境中存在形如 [~P] 的假设，特别是形如 [x<>y] 的假设，
    那么此技巧会让这些假设用起来更容易些。 *)

Theorem not_true_is_false : forall b : bool,
  b <> true -> b = false.
Proof.
  intros b H. destruct b eqn:HE.
  - (* b = true *)
    unfold not in H.
    apply ex_falso_quodlibet.
    apply H. reflexivity.
  - (* b = false *)
    reflexivity.
Qed.

(** 由于用 [ex_falso_quodlibet] 推理十分常用，因此 Rocq 提供了内建的策略
    [exfalso]。 *)

Theorem not_true_is_false' : forall b : bool,
  b <> true -> b = false.
Proof.
  intros [] H.             (* 注意这里隐式的 [destruct b]！ *)
  - (* b = true *)
    unfold not in H.
    exfalso.               (* <=== *)
    apply H. reflexivity.
  - (* b = false *) reflexivity.
Qed.

(** **** Exercise: 2 stars, standard, optional (S_pred_not_zero)

    我们也可以证明对于非负自然数，后继函数是前驱函数的逆。 *)
Lemma S_pred_not_zero : forall n, n<>0 -> S (pred n) = n.
Proof.
   (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 真值 *)

(** 除 [False] 外，Rocq 的标准库中还定义了 [True]，一个明显真的命题。
    为了证明它，我们使用了预定义的常量 [I : True]，它在标准库中也有定义： *)

Lemma True_is_true : True.
Proof. apply I. Qed.

(** 和常用的 [False] 不同，[True] 很少用：作证明目标太平凡，
    作假设又不含任何有用信息。 *)

(** 不过用条件子句定义复杂 [Prop]，或作高阶 [Prop] 的参数时，
    它仍有用。后面会看到一些例子。

    现在来看：不直接用 [discriminate] 时，
    如何用 [True] 和 [False] 达到类似效果。 *)

(** 模式匹配可以让我们对不同的构造子做不同的事情。
    若假设两个不同构造子的结果相等，可用 [match]
    把不可证的语句（如 [False]）换成可证的（如 [True]）。 *)

Definition disc_fn (n: nat) : Prop :=
  match n with
  | O => True
  | S _ => False
  end.

Theorem disc_example : forall n, ~ (O = S n).
Proof.
  intros n contra.
  assert (H : disc_fn O). { simpl. apply I. }
  rewrite contra in H. simpl in H. apply H.
Qed.

(** 要将它推广到其它构造子，我们只需提供对应的 [disc_fn] 的推广即可。
    为了将它推广到其它结论，我们可以用 [exfalso] 来代替它们。

    不过 [discriminate] 可以为我们解决一切。 *)

(** **** Exercise: 2 stars, advanced, optional (nil_is_not_cons) *)

(** 使用和上面相同的技术证明 [nil <> x :: xs]。不要使用 [discriminate] 策略。 *)

Theorem nil_is_not_cons : forall X (x : X) (xs : list X), ~ (nil = x :: xs).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 逻辑等价 *)
Print "<->".
(** 「当且仅当」用起来很方便。它是两个蕴含式的合取，
    断言两命题有相同的真值。

      Print "<->".
*)
(* ===>
     Notation "A <-> B" := (iff A B)

     iff = fun A B : Prop => (A -> B) /\ (B -> A)
         : Prop -> Prop -> Prop

     Arguments iff (A B)%type_scope  *)

Theorem iff_sym : forall P Q : Prop,
  (P <-> Q) -> (Q <-> P).
Proof.
  (* WORKED IN CLASS *)
  intros P Q [HAB HBA].
  split.
  - (* -> *) apply HBA.
  - (* <- *) apply HAB.  Qed.

Lemma not_true_iff_false : forall b,
  b <> true <-> b = false.
Proof.
  intros b. split.
  - (* -> *) apply not_true_is_false.
  - (* <- *)
    intros H. rewrite H. intros H'. discriminate H'.
Qed.

(** [<->] 也可在任意方向用 [apply]，
    不必显式想到它底层其实是 [and]。 *)

Lemma apply_iff_example1:
  forall P Q R : Prop, (P <-> Q) -> (Q -> R) -> (P -> R).
Proof.
  intros P Q R Hiff H HP. apply H. apply Hiff (* P -> Q *). apply HP.
Qed.

Lemma apply_iff_example2:
  forall P Q R : Prop, (P <-> Q) -> (P -> R) -> (Q -> R).
Proof.
  intros P Q R Hiff H HQ. apply H. apply Hiff (* Q -> P *). apply HQ.
Qed.

(** **** Exercise: 1 star, standard, optional (iff_properties)

    以上面证明 [<->] 是【对称|Symmetric】的 ([iff_sym]) 为参照，
    证明它也是【自反|Reflexive】和【传递|Transitive】的。 *)

Theorem iff_refl : forall P : Prop,
  P <-> P.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem iff_trans : forall P Q R : Prop,
  (P <-> Q) -> (Q <-> R) -> (P <-> R).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (or_distributes_over_and) *)
Theorem or_distributes_over_and : forall P Q R : Prop,
  P \/ (Q /\ R) <-> (P \/ Q) /\ (P \/ R).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 广集与逻辑等价 *)

(** Rocq 的某些策略会特殊处理 [iff] 语句，
    以免直接操作底层的证明状态。
    特别地，[rewrite] 和 [reflexivity] 不只用于相等关系，
    也可用于 [iff]。要开启此行为，需导入相应库： *)
From Stdlib Require Import Setoids.Setoid.

(** 「【广集|Setoid】」指配备了等价关系的集合。该关系需满足
    自反性、对称性和传递性。两元素在此关系上等价时，
    可用 [rewrite] 把一个换成另一个。

    我们在 Rocq 里见过相等关系 [=]：[x = y] 时，
    可用 [rewrite] 把 [x] 换成 [y]，反之亦可。

    逻辑等价 [<->] 也满足自反、对称、传递。
    于是可用它替换命题的一部分：若 [P <-> Q]，
    则可用 [rewrite] 把 [P] 换成 [Q]，反之亦可。 *)

(** 下面是一个简单的示例，它展示了这些策略如何使用 [iff]。

    首先，我们来证明一些基本的 [iff] 等价关系命题。
    （对于这些证明，我们现在还不使用广集。） *)

Lemma mul_eq_0 : forall n m, n * m = 0 <-> n = 0 \/ m = 0.
Proof.
  split.
  - apply mult_is_O.
  - apply factor_is_O.
Qed.

Theorem or_assoc :
  forall P Q R : Prop, P \/ (Q \/ R) <-> (P \/ Q) \/ R.
Proof.
  intros P Q R. split.
  - intros [H | [H | H]].
    + left. left. apply H.
    + left. right. apply H.
    + right. apply H.
  - intros [[H | H] | H].
    + left. apply H.
    + right. left. apply H.
    + right. right. apply H.
Qed.

(** 现在可用这些事实，配合 [rewrite] 与 [reflexivity]，
    证出前面 [mult_eq_0] 的三元版本，【不必】再拆顶层的 iff：*)

Lemma mul_eq_0_ternary :
  forall n m p, n * m * p = 0 <-> n = 0 \/ m = 0 \/ p = 0.
Proof.
  intros n m p.
  rewrite mul_eq_0. rewrite mul_eq_0. rewrite or_assoc.
  reflexivity.
Qed.

(* ================================================================= *)
(** ** 存在量化 *)

(** 【存在量化|Existential Quantification】也是十分重要的逻辑联结词。
    我们说存在某个类型为 [T] 的 [x]，使得某些性质 [P] 对于 [x] 成立，
    写作 [exists x : T, P]。
    和 [forall] 一样，如果 Rocq 能从语境中推断出 [x] 的类型，那么类型标注
    [: T] 就可以省略。*)

(** 为了证明形如 [exists x, P] 的语句，我们必须证明 [P] 对某个特定的 [x] 成立。
    这样的 [x] 叫作存在性的【证据】。证明分两步：
    先用 [exists t] 告诉 Rocq 证据 [t] 已知；
    再证明把所有 [x] 换成 [t] 后的 [P]。 *)

Definition Even x := exists n : nat, x = double n.
Check Even : nat -> Prop.

Lemma four_is_Even : Even 4.
Proof.
  unfold Even. exists 2. reflexivity.
Qed.

(** 反过来，若语境中有形如 [exists x, P] 的存在假设，
    可解构它，得到例证 [x]，以及 [P] 对 [x] 成立的假设。 *)

Theorem exists_example_2 : forall n,
  (exists m, n = 4 + m) ->
  (exists o, n = 2 + o).
Proof.
  (* WORKED IN CLASS *)
  intros n [m Hm]. (* 注意这里隐式使用了 [destruct] *)
  exists (2 + m).
  apply Hm.  Qed.

(** **** Exercise: 1 star, standard, especially useful (dist_not_exists)

    请证明「[P] 对所有 [x] 成立」蕴含「不存在 [x] 使得 [P] 不成立。」
    （提示：[destruct H as [x E]] 可以用于存在假设！） *)

Theorem dist_not_exists : forall (X:Type) (P : X -> Prop),
  (forall x, P x) -> ~ (exists x, ~ P x).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (dist_exists_or)

    请证明存在量化对析取满足分配律。 *)

Theorem dist_exists_or : forall (X:Type) (P Q : X -> Prop),
  (exists x, P x \/ Q x) <-> (exists x, P x) \/ (exists x, Q x).
Proof.
   (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (leb_plus_exists) *)
Theorem leb_plus_exists : forall n m, n <=? m = true -> exists x, m = n+x.
Proof.
(* FILL IN HERE *) Admitted.

Theorem plus_exists_leb : forall n m, (exists x, m = n+x) -> n <=? m = true.
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 概要 -- Rocq 中的逻辑联结词 *)

(** 以下是 Rocq 中逻辑联结词的总结: *)

(** **** 【基本联结词|Basic Connective】：
       - [and : Prop -> Prop -> Prop]（【合取|Conjunction】）：
         - 用 [split] 策略【引入|Introduce】
         - 用 [destruct H as [H1 H2]]【消去|Eliminate】
       - [or : Prop -> Prop -> Prop]（【析取|Disjunction】）：
         - 用 [left] 和 [right] 策略引入
         - 用 [destruct H as [H1 | H2]] 消去
       - [False : Prop]
         - 用 [destruct H as []] 消去
       - [True : Prop]
         - 用 [apply I] 引入，但并不那么有用
       - [ex : forall A:Type, (A -> Prop) -> Prop]（【存在量化|Existential】）
         - 用 [exists w] 引入
         - 用 [destruct H as [x H]] 消去
*)
(** **** 【派生联结词|Derived Connective】：
       - [not : Prop -> Prop]（否定|Negation）：
         - [not P] 定义为 [P -> False]
       - [iff : Prop -> Prop -> Prop]（【逻辑等价|Logical Equivalence】）：
         - [iff P Q] 定义为 [(P -> Q) /\ (Q -> P)]

    **** 从一开始我们就一直在使用的【基础联结词|Fundamental Connective】：
       - 相等关系 ([e1 = e2])
       - 蕴含 ([P -> Q])
       - 【全称量化|Universal Quantification】([forall x, P]) *)

(* ################################################################# *)
(** * 使用命题编程 *)

(** 学过的逻辑联结词，提供了用简单命题构造复杂命题的丰富词汇。
    为了说明，我们来看一下如何表达「元素 [x] 出现在列表 [l] 中」这一断言。
    注意此性质有着简单的递归结构：

       - 若 [l] 为空列表，则 [x] 无法在其中出现，因此性质「[x] 出现在 [l] 中」
         为假。

       - 否则，若 [l] 的形式为 [x' :: l']，此时 [x] 是否出现在 [l] 中，
         取决于它是否等于 [x'] 或出现在 [l'] 中。 *)

(** 我们可以将此定义直接翻译成递归函数，它接受一个元素和一个列表，
    返回...一个命题！： *)

Fixpoint In {A : Type} (x : A) (l : list A) : Prop :=
  match l with
  | [] => False
  | x' :: l' => x' = x \/ In x l'
  end.

(** 当 [In] 应用于具体的列表时，它会被展开为一系列具体的嵌套析取式。 *)

Example In_example_1 : In 4 [1; 2; 3; 4; 5].
Proof.
  (* WORKED IN CLASS *)
  simpl. right. right. right. left. reflexivity.
Qed.

Example In_example_2 :
  forall n, In n [2; 4] -> Even n.
Proof.
  (* WORKED IN CLASS *)
  intros n H. unfold Even. simpl in H.
  destruct H as [H | [H | []]].
  - rewrite <- H. exists 1. reflexivity.
  - rewrite <- H. exists 2. reflexivity.
Qed.
(** （顺带一提，注意我们用空模式【消除】了最后一种情况。） *)

(** 我们还可以对涉及 [In] 的更一般性的语句进行推理。 *)

Theorem In_map :
  forall (A B : Type) (f : A -> B) (l : list A) (x : A),
         In x l ->
         In (f x) (map f l).
Proof.
  intros A B f l x H.
  induction l as [|x' l' IHl'].
  - (* l = nil，矛盾 *)
    simpl. simpl in H. destruct H as [].
  - (* l = x' :: l' *)
    simpl. simpl in H. destruct H as [H | H].
    + rewrite H. left. reflexivity.
    + right. apply IHl'. apply H.
Qed.

(** （注意，首先 [In] 会被应用到一个变量上，只有当我们对它进行分类讨论时，
    它才会被展开。） *)

(** 虽然递归定义命题在某些情况下会很方便，但这种方式也有其劣势。特别是，
    这类命题会受到 Rocq 对递归函数要求的限制，例如，在 Rocq 中递归函数必须是
    「明显会终止」的。

    在下一章中，我们会了解如何【归纳地】定义命题，
    这是一种与之不同的技巧，有着其独特的优势和限制。 *)

(** **** Exercise: 2 stars, standard (In_map_iff) *)
Theorem In_map_iff :
  forall (A B : Type) (f : A -> B) (l : list A) (y : B),
         In y (map f l) <->
         exists x, f x = y /\ In x l.
Proof.
  intros A B f l y. split.
  - induction l as [|x l' IHl'].
    (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard (In_app_iff) *)
Theorem In_app_iff : forall A l l' (a:A),
  In a (l++l') <-> In a l \/ In a l'.
Proof.
  intros A l. induction l as [|a' l' IH].
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard, especially useful (All)

    回忆一下，返回命题的函数，可以看作对其参数【性质】的定义。例如，若
    [P] 的类型为 [nat -> Prop]，那么 [P n] 就陈述了性质 [P] 对 [n] 成立。

    以 [In] 作为参考，请写出递归函数 [All]，它陈述某个 [P] 对列表 [l]
    中的所有元素成立。为了确定你的定义是正确的，请在下方证明 [All_In] 引理。
    （当然，你的定义【不应该】为了通过测试就把 [All_In] 的左边复述一遍。 ） *)

Fixpoint All {T : Type} (P : T -> Prop) (l : list T) : Prop
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Theorem All_In :
  forall T (P : T -> Prop) (l : list T),
    (forall x, In x l -> P x) <->
    All P l.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (combine_odd_even)

    完成以下 [combine_odd_even] 函数的定义。它接受两个对数字成立的性质
    [Podd] 与 [Peven]，返回性质 [P] 使得当 [n] 为奇数时 [P n] 等价于 [Podd n]，
    否则等价于 [Peven n]。*)

Definition combine_odd_even (Podd Peven : nat -> Prop) : nat -> Prop
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

(** 为了测试你的定义，请证明以下事实： *)

Theorem combine_odd_even_intro :
  forall (Podd Peven : nat -> Prop) (n : nat),
    (odd n = true -> Podd n) ->
    (odd n = false -> Peven n) ->
    combine_odd_even Podd Peven n.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem combine_odd_even_elim_odd :
  forall (Podd Peven : nat -> Prop) (n : nat),
    combine_odd_even Podd Peven n ->
    odd n = true ->
    Podd n.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem combine_odd_even_elim_even :
  forall (Podd Peven : nat -> Prop) (n : nat),
    combine_odd_even Podd Peven n ->
    odd n = false ->
    Peven n.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 对参数应用定理 *)

(** Rocq 不同于其它证明助理（如 ACL2 与 Isabelle）的一点是：
    它把【证明】本身也当作一等对象。

    这里可谈的很多，但用 Rocq 不必了解全部细节。
    本节到此为止；深入讨论见 [ProofObjects] 与 [IndPrinciples]。 *)

(** 我们已经知道 [Check] 命令可以让 Rocq 来检查一个表达式是否有给定的类型了： *)

Check plus : nat -> nat -> nat.
Check @rev : forall X, list X -> list X.

(** 不过它还可以用来查找某个标识符所指代的定理： *)

Check add_comm        : forall n m : nat, n + m = m + n.
Check plus_id_example : forall n m : nat, n = m -> n + n = m + m.

(** 检查定理 [add_comm] 与 [plus_id_example] 的【陈述】时，
    Rocq 用的方式与检查任意项（如 plus）的【类型】相同。
    若保留冒号后的部分，就会打印出来。

    为什么？ *)

(** 因为标识符 [add_comm] 实际指代一个【证明对象|Proof Object】。
    它表示在命题 [forall n m : nat, n + m = m + n] 为真之上建立的逻辑推导。
    该对象的类型，就是所证命题的陈述。

    【普通函数|Ordinary Function】的类型说明能用它做什么。
       - 若有一项类型为 [nat -> nat -> nat]，
         可给它两个 [nat] 实参，得到一个 [nat]。

    定理的陈述也说明能用该定理做什么。
       - 若有一项类型为 [forall n m, n = m -> n + n = m + m]，
         给它两个数 [n]、[m]，再给第三个类型为 [n = m] 的「实参」，
         就得到类型为 [n + n = m + m] 的证明对象。 *)

(** 操作上还能更进一步：定理可当函数用，
    应用到相应类型的假设上，从而直接得到结论，中途不必用断言。
    例如，假设要证下面的结论： *)

Lemma add_comm3 :
  forall x y z, x + (y + z) = (z + y) + x.

(** 乍看起来，我们似乎可以用 [add_comm] 改写两次使两边匹配来证明它。
    然而问题是，第二次 [rewrite] 会抵消第一次的效果。 *)

Proof.
  intros x y z.
  rewrite add_comm.
  rewrite add_comm.
  (* 我们又回到了开始的地方... *)
Abort.

(** [Induction] 中见过类似问题。简单的绕法是用 [assert]
    导出 [add_comm] 的特例，再按预期改写。 *)

Lemma add_comm3_take2 :
  forall x y z, x + (y + z) = (z + y) + x.
Proof.
  intros x y z.
  rewrite add_comm.
  assert (H : y + z = z + y).
    { rewrite add_comm. reflexivity. }
  rewrite H.
  reflexivity.
Qed.

(** 更优雅的做法是把要实例化的参数直接应用到 [add_comm] 上，
    就像把多态函数应用到类型参数上。 *)

Lemma add_comm3_take3 :
  forall x y z, x + (y + z) = (z + y) + x.
Proof.
  intros x y z.
  rewrite add_comm.
  rewrite (add_comm y z).
  reflexivity.
Qed.

(** 如果确实需要，我们实际上可以为两个改写都这样做。 *)

Lemma add_comm3_take4 :
  forall x y z, x + (y + z) = (z + y) + x.
Proof.
  intros x y z.
  rewrite (add_comm x (y + z)).
  rewrite (add_comm y z).
  reflexivity.
Qed.

(** 我们来看看另一个像函数那样使用定理的示例。
    假设我们想要证明以下关于列表的简单事实... *)

Theorem in_not_nil :
  forall A (x : A) (l : list A), In x l -> l <> [].
Proof.
  intros A x l H. unfold not. intro Hl.
  rewrite Hl in H.
  simpl in H.
  apply H.
Qed.

(** （也就是说，如果列表 [l] 包含某个元素 [x]，那么 [l] 必定【非空|Nonempty】。） *)

(** 注意，有一个量化变量（[x]）并没有出现在【结论|Conclusion】（[l <> []]）中。 *)

(** 直观上，我们应该可以使用此定理来证明 [x] 为 [42] 的【特殊情况|Special Case】。
    然而，简单地在目标上调用策略 [apply in_not_nil] 会失败，因为它无法推断出 [x] 的值。 *)

Lemma in_not_nil_42 :
  forall l : list nat, In 42 l -> l <> [].
Proof.
  intros l H.
  Fail apply in_not_nil.
Abort.

(** 有一些方法可以绕开它： *)

(** 我们可以转而使用 [apply ... in ...] 进行正向证明： *)
Lemma in_not_nil_42_take2 :
  forall l : list nat, In 42 l -> l <> [].
Proof.
  intros l H.
  apply in_not_nil in H.
  apply H.
Qed.

(** 或者可以坚持使用 [apply ... with ...] 进行逆向证明： *)
Lemma in_not_nil_42_take3 :
  forall l : list nat, In 42 l -> l <> [].
Proof.
  intros l H.
  apply in_not_nil with (x := 42).
  apply H.
Qed.

(** 或者 -- 这是新的 -- 我们可以显式地为 [x] 应用该引理到值 [42]： *)
Lemma in_not_nil_42_take4 :
  forall l : list nat, In 42 l -> l <> [].
Proof.
  intros l H.
  apply (in_not_nil nat 42).
  apply H.
Qed.

(** 我们也可以显式地对假设应用引理，从而推断出另一个参数的值： *)
Lemma in_not_nil_42_take5 :
  forall l : list nat, In 42 l -> l <> [].
Proof.
  intros l H.
  apply (in_not_nil _ _ _ H).
Qed.

(** 对于几乎所有将定理名作为参数的策略而言，你都可以「将定理作为函数」来使用。

    注意，定理应用与函数应用用同一套类型推导机制。
    所以可以把通配符作定理参数，
    或为定理声明默认的隐式假设。下面的证明展示了这些用法。
    （不必关心此证明如何工作；这里只为展示用途。） *)

Example lemma_application_ex :
  forall {n : nat} {ns : list nat},
    In n (map (fun m => m * 0) ns) ->
    n = 0.
Proof.
  intros n ns H.
  destruct (proj1 _ _ (In_map_iff _ _ _ _ _) H)
           as [m [Hm _]].
  rewrite mul_0_r in Hm. rewrite <- Hm. reflexivity.
Qed.

(** 在以后的章节中我们将会看到更多这方面的示例。 *)

(* ################################################################# *)
(** * 处理可判定性质 *)

(** 我们见过在 Rocq 中表达逻辑断言的两种方式：
    用【布尔值|Boolean】（类型为 [bool]），以及用命题（类型为 [Prop]）。

    以下是 [bool] 和 [Prop] 之间的关键区别：

                                           bool      Prop
                                           ====     ====
           可判定？                         是        否
           可用于 match？                   是        否
           可用于 rewrite 策略？            否        是
*)

(** 这两个世界之间的关键区别是【可判定性|Decidability】。
    每个类型为 [bool] 的（闭合）Rocq 表达式，都能在有限步内化简为
    [true] 或 [false]。也就是说，存在一个会终止的【机械过程|Mechanical Procedure】
    判定它是否为 [true]。

    这意味着，例如，类型 [nat -> bool] 只由这样的函数居留：
    给定一个 [nat]，它总能在有限时间内产生 [true] 或 [false]；这反过来意味着（按标准的【可计算性|Computability】论证）：
    [nat -> bool] 中不存在能检查给定数字是否为会终止的
    【图灵机|Turing Machine】编码的函数。

    相比之下，类型 [Prop] 包含【可判定|Decidable】和【不可判定|Undecidable】
    的数学命题；特别地，类型 [nat -> Prop] 的确包含表示「第 n 台图灵机停机」
    之类性质的函数。

    表中的第二行直接来自这一本质差异。要对布尔值上的模式匹配
    （或条件表达式）求值，我们需要知道被匹配者会求值为 [true] 还是 [false]；
    这只适用于 [bool]，而不适用于 [Prop]。

    第三行强调了一个重要的实践差异：像 [eqb_nat] 这样返回布尔值的相等函数，
    不能直接用来保证 [rewrite] 所需的改写合理性；为此需要命题相等。 *)



(** [Prop] 【同时】包含可判定与不可判定性质。
    要【形式化|Formalize】一个碰巧可判定的性质时，有两条路：
    表示成【布尔计算|Boolean Computation】，
    或表示成到 [Prop] 的函数。 *)

Example even_42_bool : even 42 = true.
Proof. reflexivity. Qed.

(** ...也可以说存在某个 [k] 使得 [n = double k]。 *)
Example even_42_prop : Even 42.
Proof. unfold Even. exists 21. reflexivity. Qed.

(** 当然，如果这两种对【偶性|Evenness】的刻画没有描述同一组自然数，
    那就太奇怪了！

    幸运的是，它们确实描述了同一组自然数！ *)

(** 要证明这一点，我们首先需要两个辅助引理。 *)

Lemma even_double : forall k, even (double k) = true.
Proof.
  intros k. induction k as [|k' IHk'].
  - reflexivity.
  - simpl. apply IHk'.
Qed.

(** **** Exercise: 3 stars, standard (even_double_conv) *)
Lemma even_double_conv : forall n, exists k,
  n = if even n then double k else S (double k).
Proof.
  (* 提示，使用来自 [Induction.v] 的 [even_S] 引理。 *)
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 现在，主定理： *)

Theorem even_bool_prop : forall n,
  even n = true <-> Even n.
Proof.
  intros n. split.
  - intros H. destruct (even_double_conv n) as [k Hk].
    rewrite Hk. rewrite H. exists k. reflexivity.
  - intros [k Hk]. rewrite Hk. apply even_double.
Qed.

(** 根据这个定理，我们可以说布尔计算 [even n] 被【反映|Reflected】在命题
    [exists k, n = double k] 的【真值|Truth】中。 *)

(** 类似地，要陈述两个数 [n] 和 [m] 相等，我们既可以说
      - (1) [n =? m] 返回 [true]，或者
      - (2) [n = m]。
    同样，这两个【概念|Notion】是等价的： *)

Theorem eqb_eq : forall n1 n2 : nat,
  n1 =? n2 = true <-> n1 = n2.
Proof.
  intros n1 n2. split.
  - apply eqb_true.
  - intros H. rewrite H. rewrite eqb_refl. reflexivity.
Qed.

(** 那么，如果某个断言既可以形式化为命题，又可以形式化为布尔计算，
    我们应该怎么做呢？应该选择哪一个？

    一般来说，【二者】都可能有用。 *)

(** 例如，布尔值在定义计算时更有用。不存在有效的方法来测试一个 [Prop]
    是否为真，因此我们不能在条件表达式中使用 [Prop]。以下定义会被拒绝： *)

Fail
Definition is_even_prime n :=
  if n = 2 then true
  else false.

(** Rocq 会抱怨 [n = 2] 的类型为 [Prop]，但它期待的是 [bool]
    的元素（或某个有两个构造子的其它归纳类型）。这与 Rocq 核心语言的
    【计算式|Computational】本质有关：它被设计为使其能表达的每个函数都是
    可计算且【全函数|Total】的。（其中一个原因是允许从 Rocq 开发中
    【提取|Extraction】可执行程序。）因此，Rocq 中的 [Prop] 【没有】通用的情况分析操作，
    不能判断任意给定命题的真假。因为这种操作会让我们写出
    【不可计算|Non-Computable】函数。  *)

(** 相反，我们必须使用布尔相等性测试来陈述此定义。 *)

Definition is_even_prime n :=
  if n =? 2 then true
  else false.

(** 除不可计算性质通常无法写成布尔计算外，许多【可计算|Computable】
    性质用 [Prop] 表达也比用 [bool] 容易。因为 Rocq 中递归函数定义
    受到较多限制。例如，下一章会展示如何用 [Prop] 定义「某个正则表达式
    匹配给定字符串」。若用 [bool] 做同样的事，就等于编写一个正则表达式匹配算法。
    它比该性质的简单定义（【非算法式|Non-Algorithmic】）
    更复杂、更难理解，也更难推理。

    反过来，用布尔值陈述事实有个重要好处：
    可通过对 Rocq 项求值来启用某些【证明自动化|Proof Automation】。
    这种技术叫【反射证明|Proof By Reflection】。

    考虑以下语句： *)

Example even_1000 : Even 1000.

(** 证明这一点最直接的方式是显式给出 [k] 的值。 *)

Proof. unfold Even. exists 500. reflexivity. Qed.

(** 对应布尔语句的证明更简单，因为我们不必想出【证据|Witness】 [500]：
    Rocq 的计算机制会替我们完成！ *)

Example even_1000' : even 1000 = true.
Proof. reflexivity. Qed.

(** 有用的观察是：两个概念等价，
    所以可用布尔【表述|Formulation】证明另一个概念，
    而不必显式写出值 500： *)

Example even_1000'' : Even 1000.
Proof. apply even_bool_prop. reflexivity. Qed.

(** 尽管在这个示例中，证明脚本的行数并没有减少多少，
    但使用【反射|Reflection】通常可以让更大的证明显著简化。
    极端的例子是：关于【四色定理|Four-Color Theorem】的一份著名 Rocq 证明，
    用反射把数百种不同情况的分析化约为布尔计算。 *)

(** 布尔值的另一优势：布尔断言的否定很好写。
    它为真时也很好证：只需把预期的布尔结果取反。 *)

Example not_even_1001 : even 1001 = false.
Proof.
  reflexivity.
Qed.

(** 相比之下，【命题式否定|Propositional Negation】可能难以直接处理。

    例如，假设我们以命题方式陈述 [1001] 的非偶性： *)

Example not_even_1001' : ~(Even 1001).

(** 直接证明这一点，也就是假设存在某个 [n] 使得 [1001 = double n]，
    然后以某种方式推理出矛盾，会相当复杂。

    但如果我们将其转换为关于布尔函数 [even] 的断言，就可以让 Rocq 替我们完成工作。 *)

Proof.
  (* WORKED IN CLASS *)
  rewrite <- even_bool_prop.
  unfold not.
  simpl.
  intro H.
  discriminate H.
Qed.

(** 反过来，在某些情况下，处理命题可能比处理布尔值更容易。

    特别是，在涉及 [n] 和 [m] 的证明中间，知道 [(n =? m) = true]
    通常没有多少直接帮助。但如果我们将该语句转换为等价形式
    [n = m]，那么就可以轻松地用它来 [rewrite]。 *)

Lemma plus_eqb_example : forall n m p : nat,
  n =? m = true -> n + p =? m + p = true.
Proof.
  (* WORKED IN CLASS *)
  intros n m p H.
  rewrite eqb_eq in H.
  rewrite H.
  rewrite eqb_eq.
  reflexivity.
Qed.

(** 我们暂时不会进一步讨论反射，但它很好地展示了布尔值和一般命题各自的长处。 *)

(** 在后续章节中，能够在布尔世界和命题世界之间来回切换通常会很方便。 *)

(** **** Exercise: 2 stars, standard (logical_connectives)

    以下定理将本章中学习的命题联结词与对应的【布尔操作|Boolean Operation】关联起来。 *)

Theorem andb_true_iff : forall b1 b2:bool,
  b1 && b2 = true <-> b1 = true /\ b2 = true.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem orb_true_iff : forall b1 b2,
  b1 || b2 = true <-> b1 = true \/ b2 = true.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard (eqb_neq)

    以下定理是 [eqb_eq] 的另一种「【负向|Negative】」表述，
    它在某些情况下更加方便。（我们会在后续章节中看到示例。）
    提示：[not_true_iff_false]。 *)

Theorem eqb_neq : forall x y : nat,
  x =? y = false <-> x <> y.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (eqb_list)

    给定测试类型 [A] 中元素相等性的【布尔运算符|Boolean Operator】[eqb]，
    可以定义 [eqb_list] 来测试 [A] 中元素构成的列表是否相等。
    请完成下面 [eqb_list] 的定义。为确保定义正确，
    请证明引理 [eqb_list_true_iff]。 *)

Fixpoint eqb_list {A : Type} (eqb : A -> A -> bool)
                  (l1 l2 : list A) : bool
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Theorem eqb_list_true_iff :
  forall A (eqb : A -> A -> bool),
    (forall a1 a2, eqb a1 a2 = true <-> a1 = a2) ->
    forall l1 l2, eqb_list eqb l1 l2 = true <-> l1 = l2.
Proof.
(* FILL IN HERE *) Admitted.

(** [] *)

(** **** Exercise: 2 stars, standard, especially useful (All_forallb)

    请证明下面的定理，它将 [Tactics] 一章练习 [forall_exists_challenge]
    中的 [forallb] 与上面定义的 [All] 性质关联起来。 *)

(** 请将你在 [Tactics] 中写的 [forallb] 定义复制到这里，
    这样此文件就可以被独立评分。 *)
Fixpoint forallb {X : Type} (test : X -> bool) (l : list X) : bool
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Theorem forallb_true_iff : forall X test (l : list X),
  forallb test l = true <-> All (fun x => test x = true) l.
Proof.
  (* FILL IN HERE *) Admitted.

(** （未评分思考题）函数 [forallb] 是否有某些重要性质没有被这个【规范|Specification】
    捕捉到？ *)

(* FILL IN HERE

    [] *)

(* ################################################################# *)
(** * Rocq 的逻辑 *)

(** Rocq 的逻辑核心，即【归纳构造演算|Calculus of Inductive Constructions】，
    在几个重要方面不同于数学家用来写下精确严谨定义与证明的形式化系统，
    尤其是【策梅洛-弗兰克尔集合论|Zermelo-Fraenkel Set Theory (ZFC)】。
    ZFC 是最流行的纸笔数学基础。

    在本章的结尾，我们将简要探讨这两个世界之间最显著的差别。 *)

(* ================================================================= *)
(** ** 函数外延性 *)

(** Rocq 的逻辑相当【极简|Minimalistic】。这意味着偶尔会遇到这样的情况：
    若不给核心逻辑加上额外的【公理|Axiom】，
    把标准数学推理译到 Rocq 就会很繁琐，甚至不可能。 *)

(** 例如，到目前为止，我们见过的相等断言大多关乎归纳类型
    （[nat]、[bool] 等）的元素。不过，由于 Rocq 的相等运算符是多态的，
    因此我们可以在【任意|Any】类型上使用它。特别地，
    我们可以写出断言两个函数彼此相等的命题：

    在某些情况下，Rocq 可以成功证明断言两个函数彼此相等的相等命题： **)

Example function_equality_ex1 :
  (fun x => 3 + x) = (fun x => (pred 4) + x).
Proof. reflexivity. Qed.

(** 这两个函数仅通过简化就能相等，但通常情况下，
    函数相等可能还有更有趣的原因。 **)

(** 在一般数学中，任意两个函数 [f] 和 [g]，
    只要对相同输入产生相等结果，就被认为相等：

    (forall x, f x = g x) -> f = g

    这叫【函数外延性|Functional Extensionality】原理。 *)

(** （不甚严谨地说，所谓「外延性」是指某个对象可观察到的行为。
    因此，函数的外延性就是指函数的标识完全由其行为来决定。
    用 Rocq 的术语来说，就是函数的身份视其被应用后的结果而定。） *)

(** 然而，函数的外延性并不在 Rocq 的基本公理之内，
    因此某些「合理」的命题是不可证明的。 *)

Example function_equality_ex2 :
  (fun x => plus x 1) = (fun x => plus 1 x).
Proof.
  Fail reflexivity. Fail rewrite add_comm.
  (* Stuck *)
Abort.

(** 不过我们可以用 [Axiom] 指令将函数外延性添加到 Rocq 中。 *)

Axiom functional_extensionality : forall {X Y: Type}
                                    {f g : X -> Y},
  (forall (x:X), f x = g x) -> f = g.

(** 用 [Axiom] 把某条陈述定为公理，效果与写定理再用 [Admitted] 跳过证明相同。
    不同的是：它会提醒读者这是公理，我们无需证明！*)

(** 现在我们可以在证明中调用函数的外延性了： *)

Example function_equality_ex2 :
  (fun x => plus x 1) = (fun x => plus 1 x).
Proof.
  apply functional_extensionality. intros x.
  apply add_comm.
Qed.

(** 当然，给 Rocq 加公理必须十分小心，否则系统可能
    【不一致】。系统一旦不一致，任何命题都能在其中证明，
    包括 [False] 和 [2+2=5] 等等！

    不幸的是，没有简单办法判断加某条公理是否安全：
    一般说来，确认任一组公理的一致性，都需要训练有素的数学家付出艰苦努力。

    然而，我们已经知道了添加函数外延性后的公理系统【确实是】一致的。 *)

(** 我们可以用 [Print Assumptions] 指令查看某个证明依赖的所有附加公理：

      Print Assumptions function_equality_ex2.
*)
(* ===>
     Axioms:
     functional_extensionality :
         forall (X Y : Type) (f g : X -> Y),
                (forall x : X, f x = g x) -> f = g

    （如果你自己尝试，可能还会看到 [add_comm] 被列为一条假设，
    这取决于本地目录中的 [Tactics.v] 副本是否已经补全了 [add_comm] 的证明。） *)

(** **** Exercise: 4 stars, standard (tr_rev_correct)

    我们已有的列表反转函数 [rev] 的定义有一个问题：
    它在每一步都会调用一次 [app]。运行 [app] 所花的时间与列表大小
    【渐近线性|Asymptotically Linear】相关，这意味着 [rev] 是
    【渐近二次|Asymptotically Quadratic】的。

    我们可以用以下双参数定义来改进它： *)

Fixpoint rev_append {X} (l1 l2 : list X) : list X :=
  match l1 with
  | [] => l2
  | x :: l1' => rev_append l1' (x :: l2)
  end.

Definition tr_rev {X} (l : list X) : list X :=
  rev_append l [].

(** 此版本的 [rev] 是【尾递归|Tail Recursive】的：
    对函数自身的递归调用是最后一步操作
    （即递归调用之后不再执行 [++]）。在这种情况下，
    一个足够好的编译器会为此生成十分高效的代码。

    请证明这两个定义确实等价。 *)

Theorem tr_rev_correct : forall X, @tr_rev X = @rev X.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 经典逻辑 vs. 构造逻辑 *)

(** 我们已经知道了，在定义 Rocq 函数时是无法判断命题 [P] 是否成立。
    然而【证明】也存在类似的限制！换句话说，以下推理原则即便符合直觉，
    不过在 Rocq 中它是不可证明的： *)

Definition excluded_middle := forall P : Prop,
  P \/ ~ P.

(** 操作上要理解为何如此：证形如 [P \/ Q] 的陈述时，
    我们用 [left] 与 [right] 策略。它们能有效指出析取的哪边成立。
    但在 [excluded_middle] 中，[P] 是被全称量化的【任意】命题，我们对它一无所知。
    信息不足以选用 [left] 还是 [right]。 *)

(** 然而，若恰好知道 [P] 反射在某个布尔项 [b] 中，
    就很容易知道它是否成立：只需检查 [b] 的值。 *)

Theorem restricted_excluded_middle : forall P b,
  (P <-> b = true) -> P \/ ~ P.
Proof.
  intros P [] H.
  - left. rewrite H. reflexivity.
  - right. rewrite H. intros contra. discriminate contra.
Qed.

(** 特别来说，对于自然数 [n] 和 [m] 的 [n = m] 而言，排中律是成立的。 *)

Theorem restricted_excluded_middle_eq : forall (n m : nat),
  n = m \/ n <> m.
Proof.
  intros n m.
  apply (restricted_excluded_middle (n = m) (n =? m)).
  symmetry.
  apply eqb_eq.
Qed.

(** 遗憾的是，此技巧只能用于可判定的命题。 *)

(** 一般的排中律在 Rocq 中默认并不可用，这似乎有些奇怪，
    因为它是常见的逻辑系统（如 ZFC）中的标准特性。
    尽管如此，【不】假定排中律仍有独特好处：
    Rocq 中的陈述可以构造出比标准数学中同样陈述更强的断言。特别是，
    有 [exists x, P x] 的 Rocq 证明时，我们可以直接给出使 [P x]
    得证的值 [x]。换言之，任何存在性证明必定是【构造性】的。 *)

(** 像 Rocq 一样不假设排中律成立的逻辑系统被称作【构造逻辑|Constructive Logic】。

    像 ZFC 这样更加传统的，排中律对于任何命题都成立的逻辑系统则被称作
    【经典逻辑|Classical Logic】。 *)

(** 以下示例展示了为何假设排中律成立会导致非构造性证明：

    【命题】：存在无理数 [a] 和 [b] 使得 [a ^ b]（[a] 的 [b] 次方）为有理数。

    【证明】：易知 [sqrt 2] 为无理数。若 [sqrt 2 ^ sqrt 2] 为有理数，
    那么可以取 [a = b = sqrt 2] 证明结束；否则 [sqrt 2 ^ sqrt 2] 为无理数。
    此时，我们可以取 [a = sqrt 2 ^ sqrt 2] 和 [b = sqrt 2]，因为
    [a ^ b = sqrt 2 ^ (sqrt 2 * sqrt 2) = sqrt 2 ^ 2 = 2].  []

    看到发生什么了吗？我们使用排中律在不知道 [sqrt 2 ^ sqrt 2]
    是否为有理数的情况下就分别考虑了这两种情况！因此，我们通过证明知道了这样的
    [a] 和 [b] 存在，但却无法确切知道它们的值。

    即便构造逻辑很有用，它也有自身限制：
    有些命题用经典逻辑很好证，构造证明却更复杂；
    对某些已知命题，构造性证明甚至不存在！
    幸运的是，排中律与函数外延性一样，都与 Rocq 的逻辑系统兼容，
    可安全地作为公理添加。但本书不必如此：
    我们涉及的结构都能完全用构造逻辑得到，额外代价微不足道。

    需要一些实践，才能知道哪些证明技巧不该用于构造推理。
    反证法尤其臭名昭著：它会导向非构造性证明。这里有个典型例子：
    假设要证存在具有性质 [P] 的 [x]，即 [P x]。先假设结论为假，
    也就是 [~ exists x, P x]。由此不难推出 [forall x, ~ P x]。
    若能从这一中间事实得到矛盾，就得到存在性证明，
    而完全不必指出使 [P x] 成立的 [x] 值！

    从构造性的角度来看，这里存在着技术上的瑕疵，即我们试图通过对
    [~ ~ (exists x, P x)] 的证明来证明 [exists x, P x]。从以下练习中我们会看到，
    允许自己从任意陈述中去掉双重否定等价于引入排中律。因此，只要我们不引入排中律，
    就无法在 Rocq 中编码此推理。 *)

(** **** Exercise: 3 stars, standard (excluded_middle_irrefutable)

    证明通用排中律公理与 Rocq 的一致性需要复杂的推理，而且并不能在 Rocq
    自身中进行。然而，以下定理蕴含了假设可判定性公理（即排中律的一个特例）
    成立对于任何【具体的】命题 [P] 而言总是安全的。之所以如此，
    是因为我们无法证明这类公理的否定命题。假如我们可以的话，就会同时有
    [~ (P \/ ~P)] 和 [~ ~ (P \/ ~P)]（因为根据引理 [double_neg]，[P] 蕴含 [~ ~ P]），
    而这会产生矛盾。但因为我们不能，所以将 [P \/ ~P] 作为公理加入是安全的。

    简言之：对于任意命题 [P]，
        [Rocq 是一致的 ==> Rocq + (P \/ ~P) 是一致的]。 *)

Theorem excluded_middle_irrefutable: forall (P : Prop),
  ~ ~ (P \/ ~ P).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, advanced (not_exists_dist)

    在经典逻辑中有这样一条定理，它断言以下两条命题是等价的：

    ~ (exists x, ~ P x)
    forall x, P x

    之前的 [dist_not_exists] 证明了此等价式的一个方向。有趣的是，
    我们无法用构造逻辑证明另一个方向。你的任务就是证明排中律蕴含此方向的证明。 *)

Theorem not_exists_dist :
  excluded_middle ->
  forall (X:Type) (P : X -> Prop),
    ~ (exists x, ~ P x) -> (forall x, P x).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 5 stars, standard, optional (classical_axioms)

    对于喜欢挑战的读者，以下练习来自于 Bertot 与 Casteran 所著的
    Coq'Art 一书中第 123 页。以下四条陈述的每一条，加上 [excluded_middle]
    可以认为刻画了经典逻辑。我们无法在 Rocq 中证明其中任意一条。
    但若希望在经典逻辑下工作，可安全地把其中【任意一条】
    作为公理加进 Rocq，而不会破坏一致性。

    请证明所有五个命题都是等价的（这四个再加上 [excluded_middle]）。

    提示：不要去分别考虑每一对命题，而是证明一条将它们连接起来的单向蕴含环链。
*)

Definition peirce := forall P Q: Prop,
  ((P -> Q) -> P) -> P.

Definition double_negation_elimination := forall P:Prop,
  ~~P -> P.

Definition de_morgan_not_and_not := forall P Q:Prop,
  ~(~P /\ ~Q) -> P \/ Q.

Definition implies_to_or := forall P Q:Prop,
  (P -> Q) -> (~P \/ Q).

Definition consequentia_mirabilis := forall P:Prop,
  (~P -> P) -> P.

(* FILL IN HERE

    [] *)

(* 2026-11-26 07:18 *)
