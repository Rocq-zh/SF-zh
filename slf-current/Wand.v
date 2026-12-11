(** * Wand: 魔杖与其他算子 *)

Set Implicit Arguments.
From SLF Require Import LibSepReference.
From SLF Require Repr.
Close Scope trm_scope.

Implicit Types h : heap.
Implicit Types P : Prop.
Implicit Types H : hprop.
Implicit Types Q : val->hprop.

(* ################################################################# *)
(** * 初读 *)

(** 本章介绍若干额外的【分离逻辑|Separation Logic】算子：

    - 【析取|Disjunction】，写作 [hor H1 H2]，
    - 【非分离合取|Non-Separating Conjunction】，写作 [hand H1 H2]，
    - 「全称」算子，名为 [hforall]，写作 [\forall x, H]，
    - 「【魔杖|Magic Wand】」，名为 [hwand]，写作 [H1 \-* H2]，
    - 「用于后置条件的魔杖」，名为 [qwand]，写作 [Q1 \--* Q2]。

    魔杖算子有多种用途：

    - 它是表述「【分支框架规则|Ramified Frame Rule】」的关键，该规则在利用
      【框架|Frame】与后果性质时更加实用，
    - 它将在 [WPgen] 一章中用于定义【最弱前置条件生成器|Weakest-Precondition Generator】，
    - 它也有助于陈述某些数据结构的【规约|Specification】。

    本章的组织结构如下：

    - [hand]、[hor] 与 [hforall] 的定义与性质，
    - 魔杖算子的定义与性质，
    - 魔杖向【后置条件|Postcondition】的推广，
    - 扩展 [xsimpl] 【策略|Tactic】以处理魔杖，
    - 分支框架规则的陈述与优势。

    「选读材料」部分还将展示魔杖的几种等价定义。 *)

(* ================================================================= *)
(** ** 算子 [hforall] 的定义 *)

Module Hforall.

(** 【堆谓词|Heap Predicate】 [\forall x, H] 对【堆|Heap】 [h] 成立，当且仅当对于
    [x] 的任意可能取值，[h] 都满足 [H]。初看之下，这种【全称量化|Universal Quantification】
    的用途或许令人费解，但本章将展示若干示例，特别是非分离合取（[hand]）以及
    后置条件上的魔杖（[qwand]）的编码。

    谓词 [\forall x, H] 表示 [hforall (fun x => H)]，其中 [hforall] 的定义遵循与
    [hexists] 相同的模式。 *)

Definition hforall (A : Type) (J : A -> hprop) : hprop :=
  fun h => forall x, J x h.

Notation "'\forall' x1 .. xn , H" :=
  (hforall (fun x1 => .. (hforall (fun xn => H)) ..))
  (at level 39, x1 binder, H at level 50, right associativity,
   format "'[' '\forall' '/ '  x1  ..  xn , '/ '  H ']'").

(** 要理解本章后续内容，只需记住 [hforall] 的引入规则与消去规则即可。 *)

Lemma hforall_intro : forall A (J:A->hprop) h,
  (forall x, J x h) ->
  (hforall J) h.
Proof using. introv M. applys* M. Qed.

Lemma hforall_inv : forall A (J:A->hprop) h,
  (hforall J) h ->
  forall x, J x h.
Proof using. introv M. applys* M. Qed.

(** [\forall] 在【蕴含式|Entailment】中的引入规则如下所示。要证明某个堆满足
    [\forall x, J x]，必须证明对于任意 [x]，该堆都满足 [J x]。 *)

Lemma himpl_hforall_r : forall A (J:A->hprop) H,
  (forall x, H ==> J x) ->
  H ==> (\forall x, J x).
Proof using. introv M. intros h K x. apply~ M. Qed.

(** [\forall] 在蕴含式中的消去规则如下所示。假定某个堆满足 [\forall x, J x]，
    则可推导出同一个堆对于任意所需的值 [v] 都满足 [J v]。 *)

Lemma hforall_specialize : forall A (v:A) (J:A->hprop),
  (\forall x, J x) ==> (J v).
Proof using. intros. intros h K. apply* K. Qed.

(** 引理 [hforall_specialize] 也可等价地表述为如下形式，在某些情形下更便于应用。 *)

Lemma himpl_hforall_l : forall A (v:A) (J:A->hprop) H,
  J v ==> H ->
  (\forall x, J x) ==> H.
Proof using. introv M. applys himpl_trans_r M. applys hforall_specialize. Qed.

(** 出现在三元组【前置条件|Precondition】中的【全称量词|Universal Quantifier】，
    可与出现在蕴含式左侧的全称量词一样进行【特化|Specialization】。 *)

Lemma triple_hforall : forall A (v:A) t (J:A->hprop) Q,
  triple t (J v) Q ->
  triple t (\forall x, J x) Q.
Proof.
  introv M. applys triple_conseq M.
  { applys hforall_specialize. }
  { applys qimpl_refl. }
Qed.

End Hforall.

(* ================================================================= *)
(** ** 算子 [hor] 的定义 *)

Module Hor.

(** 堆谓词 [hor H1 H2] 描述满足 [H1] 或满足 [H2]（或者两者皆满足）的堆。换言之，
    堆谓词 [hor H1 H2] 将析取算子 [P1 \/ P2] 从 [Prop] 提升到了 [hprop]。

    析取算子在实践中并非不可或缺，因为它可用 Rocq 的条件构造或模式匹配来编码。
    不过，在不少情形下它依然十分顺手。

    堆析取谓词可直接定义为堆上的函数，写作 [hor']。 *)

Definition hor' (H1 H2 : hprop) : hprop :=
  fun h => H1 h \/ H2 h.

(** 另一种定义借助了 [\exists] 量词。如下定义可读作：「存在某个未指定的布尔值 [b]，
    若 [b] 为真则 [H1] 成立，若 [b] 为假则 [H2] 成立」。

    这种定义的优势在于，无需显式操作堆即可确立其各项性质。 *)

Definition hor (H1 H2 : hprop) : hprop :=
  \exists (b:bool), if b then H1 else H2.

(** **** 练习： 3 stars，标准，可选 (hor_eq_hor')

    证明定义 [hor] 与 [hor'] 等价。 *)

Lemma hor_eq_hor' :
  hor = hor'.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** [hor] 的两条引入规则断言：若 [H1] 成立，则 [hor H1 H2] 成立；对称地，
    若 [H2] 成立，则 [hor H1 H2] 成立。 *)

Lemma himpl_hor_r_l : forall H1 H2,
  H1 ==> hor H1 H2.
Proof using. intros. unfolds hor. exists* true. Qed.

Lemma himpl_hor_r_r : forall H1 H2,
  H2 ==> hor H1 H2.
Proof using. intros. unfolds hor. exists* false. Qed.

(** 在实践中，将这些规则与传递性步骤结合起来会更便于使用。 *)

Lemma himpl_hor_r_l_trans : forall H1 H2 H3,
  H3 ==> H1 ->
  H3 ==> hor H1 H2.
Proof using. introv W. applys himpl_trans W. applys himpl_hor_r_l. Qed.

Lemma himpl_hor_r_r_trans : forall H1 H2 H3,
  H3 ==> H2 ->
  H3 ==> hor H1 H2.
Proof using. introv W. applys himpl_trans W. applys himpl_hor_r_r. Qed.

(** 消去规则断言：若 [hor H1 H2] 成立，则可对究竟是 [H1] 还是 [H2] 成立进行
    【分类讨论|Case Analysis】。具体而言，要证明 [hor H1 H2] 蕴含堆谓词 [H3]，
    必须同时证明 [H1] 蕴含 [H3] 且 [H2] 蕴含 [H3]。 *)

Lemma himpl_hor_l : forall H1 H2 H3,
  H1 ==> H3 ->
  H2 ==> H3 ->
  hor H1 H2 ==> H3.
Proof using.
  introv M1 M2. unfolds hor. applys himpl_hexists_l. intros b. case_if*.
Qed.

(** 算子 [hor] 满足交换律。为确立此性质，可借助下述引理 [if_neg]，它通过对布尔条件
    取反来交换条件表达式的两个分支。 *)

Lemma if_neg : forall (b:bool) A (X Y:A),
  (if b then X else Y) = (if neg b then Y else X).
Proof using. intros. case_if*. Qed.

(** **** 练习： 2 stars，标准，特别有用 (hor_comm)

    证明 [hor] 是对称算子。提示：利用 [hprop_op_comm]（来自 [Himpl] 一章）
    与 [if_neg]。 *)

Lemma hor_comm : forall H1 H2,
  hor H1 H2 = hor H2 H1.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

Module HorExample.
Import Repr.
Implicit Types q : loc.

(** **** 练习： 4 stars，标准，特别有用 (hor_comm)

    证明 [Repr] 一章引入的【表示谓词|Representation Predicate】 [MList] 可用
    谓词 [hor] 等价地刻画如下。提示：证明该等价性时，不要尝试归纳证明，也不要展开
    [MList]，而是利用等式 [MList_nil] 与 [MList_cons]。你可以先应用
    [himpl_antisym]，并对 [L] 调用 [destruct] 来开始证明。 *)

Lemma MList_using_hor : forall L p,
  MList L p =
     hor (\[L = nil /\ p = null])
         (\exists x q L', \[L = x::L']
                       \* (p ~~~>`{ head := x; tail := q})
                       \* (MList L' q)).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End HorExample.
End Hor.

(* ================================================================= *)
(** ** 算子 [hand] 的定义 *)

Module Hand.
Import Hforall Hor.

(** 堆谓词 [hand H1 H2] 描述同时满足 [H1] 与 [H2] 的同一个堆。换言之，堆谓词
    [hand H1 H2] 将【合取|Conjunction】算子 [P1 /\ P2] 从 [Prop] 提升到了 [hprop]。
    堆谓词 [hand] 可直接定义为堆上的函数。 *)

Definition hand' (H1 H2 : hprop) : hprop :=
  fun h => H1 h /\ H2 h.

(** 另一种定义借助了 [\forall] 量词。该定义可读作：「对于任意布尔值 [b]，若 [b]
    为真则 [H1] 应成立，若 [b] 为假则 [H2] 应成立」。 *)

Definition hand (H1 H2 : hprop) : hprop :=
  \forall (b:bool), if b then H1 else H2.

(** **** 练习： 2 stars，标准，特别有用 (hand_eq_hand')

    证明定义 [hand] 与 [hand'] 等价。可使用【函数外延性|Functional Extensionality】
    作为起点。 *)

Lemma hand_eq_hand' :
  hand = hand'.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** [hand] 的引入规则与消去规则如下。

    - 若「[H1] 与 [H2]」成立，则 [H1] 必然成立。
    - 对称地，若「[H1] 与 [H2]」成立，则 [H2] 必然成立。
    - 反过来，要证明堆谓词 [H3] 蕴含「[H1] 与 [H2]」，必须证明 [H3] 蕴含 [H1]，
      且 [H3] 蕴含 [H2]。
*)

Lemma himpl_hand_l_r : forall H1 H2,
  hand H1 H2 ==> H1.
Proof using. intros. unfolds hand. applys* himpl_hforall_l true. Qed.

Lemma himpl_hand_l_l : forall H1 H2,
  hand H1 H2 ==> H2.
Proof using. intros. unfolds hand. applys* himpl_hforall_l false. Qed.

Lemma himpl_hand_r : forall H1 H2 H3,
  H3 ==> H1 ->
  H3 ==> H2 ->
  H3 ==> hand H1 H2.
Proof using. introv M1 M2 Hh. intros b. case_if*. Qed.

(** **** 练习： 1 star，标准，特别有用 (hand_comm)

    证明 [hand] 是对称的。提示：使用 [hprop_op_comm] 与 [rewrite if_neg]，
    或对来自 [hand] 的布尔值进行分类讨论。 *)

Lemma hand_comm : forall H1 H2,
  hand H1 H2 = hand H2 H1.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End Hand.

(* ================================================================= *)
(** ** 魔杖算子 [hwand] 的定义 *)

Module Hwand.

(* ----------------------------------------------------------------- *)
(** *** [hwand] 的定义 *)

(** 魔杖运算 [H1 \-* H2]（读作「H1 魔杖 H2」）定义了这样一个堆谓词：若用 [H1]
    对其扩展，则可得到 [H2]。形式上，如下蕴含式成立：

      H1 \* (H1 \-* H2) ==> H2.

    直观上，若将星号 [H1 \* H2] 看作某种加法 [H1 + H2]，则可将 [H1 \-* H2] 看作
    减法 [-H1 + H2]。上述蕴含式直观地刻画了 [(-H1 + H2) + H1] 化简为 [H2] 的思想。

    不过需注意，运算 [H1 \-* H2] 仅在 [H1] 描述了一块「可」从 [H2] 中减去的堆时才有意义。
    否则，谓词 [H1 \-* H2] 刻画的是根本不可能存在的堆。非正式地说，要使减法
    [-H1 + H2] 有意义，[H1] 在某种程度上必须是 [H2] 的子集。

    另一种类比来自逻辑算子。若 [P1] 与 [P2] 是普通命题（类型为 [Prop]），则
    [P1 \* P2] 对应于 [P1 /\ P2]，而 [P1 \-* P2] 对应于 [P1 -> P2]。此时蕴含式
    [P1 \* (P1 \-* P2) ==> P2] 就对应于【重言式|Tautology】 [(P1 /\ (P1 -> P2)) -> P2]。

    从技术上讲，[H1 \-* H2] 对堆 [h] 成立，当且仅当对于任意与 [h] 不相交且满足 [H1]
    的堆 [h']，[h] 与 [h'] 的并集满足 [H2]。因此，实现【记法|Notation】 [H1 \-* H2]
    的算子 [hwand] 可定义如下。 *)

Definition hwand' (H1 H2:hprop) : hprop :=
  fun h => forall h', Fmap.disjoint h h' -> H1 h' -> H2 (h \u h').

(** 上述定义完全没有问题，但在实践中采用另一种等价定义会更为便利：用先前已引入的
    分离逻辑算子来表达 [hwand]。如此一来，便能利用策略 [xsimpl] 确立魔杖的所有性质，
    从而全程在 [hprop] 层面上推理，而不必直接处理具体的堆。

    该替代定义断言 [H1 \-* H2] 对应于某个堆谓词 [H0]，使得 [H0] 与 [H1] 作分离合取
    能得到 [H2]。换言之，[H0] 满足 [(H1 \* H0) ==> H2]。请注意下方定义中 [H0] 是
    如何被存在量化的。 *)

Definition hwand (H1 H2:hprop) : hprop :=
  \exists H0, H0 \* \[ H1 \* H0 ==> H2 ].

Notation "H1 \-* H2" := (hwand H1 H2) (at level 43, right associativity).

(* ----------------------------------------------------------------- *)
(** *** [hwand] 的特征等价式 *)

(** 魔杖初看之下并不容易理解，阅读其引入规则与消去规则有助于进一步体会它的含义。

    算子 [H1 \-* H2] 满足如下等价式。非正式地说，可以把它想象为 [H0 = -H1+H2] 与
    [H1+H0 = H2] 彼此等价。 *)

Lemma hwand_equiv : forall H0 H1 H2,
  (H0 ==> H1 \-* H2) <-> (H1 \* H0 ==> H2).
Proof using.
  unfold hwand. iff M.
  { xchange M. intros H N. xchange N. }
  { xsimpl H0. xchange M. }
Qed.

(** 事实上，后文将看到，魔杖算子由等价式 [(H0 ==> H1 \-* H2) <-> (H1 \* H0 ==> H2)]
    【唯一定义】。换言之，任何满足上述等价式的算子都可证明等于 [hwand]。 *)

(** 该等价式从右向左的方向是引入规则：它指明了要从状态 [H0] 构造出魔杖 [H1 \-* H2]
    需要证明什么。

    要确立 [H0] 蕴含 [H1 \-* H2]，必须证明 [H0] 与 [H1] 的合取能推出 [H2]。 *)

Lemma himpl_hwand_r : forall H0 H1 H2,
  (H1 \* H0) ==> H2 ->
  H0 ==> (H1 \-* H2).
Proof using. introv M. applys hwand_equiv. applys M. Qed.

(** 该等价式从左向右的方向是消去规则：它指明了从蕴含式 [H0 ==> (H1 \-* H2)] 中
    可推导出什么，即若将 [H0] 与 [H1] 作分离合取，便可恢复出 [H2]。 *)

Lemma himpl_hwand_r_inv : forall H0 H1 H2,
  H0 ==> (H1 \-* H2) ->
  (H1 \* H0) ==> H2.
Proof using. introv M. applys hwand_equiv. applys M. Qed.

(** 这条消去规则还可等价地改写为如下便捷形式：[H1 \-* H2] 与 [H1] 作分离合取即可
    得到 [H2]。 *)

Lemma hwand_cancel : forall H1 H2,
  H1 \* (H1 \-* H2) ==> H2.
Proof using. intros. applys himpl_hwand_r_inv. applys himpl_refl. Qed.

Arguments hwand_cancel : clear implicits.

(* ----------------------------------------------------------------- *)
(** *** [hwand] 的更多性质 *)

(** 接下来介绍魔杖算子最重要的若干性质。此处仅可使用受限版本的 [xsimpl] 策略，
    它尚不支持魔杖。（完整版的 [xsimpl] 策略能平凡地解决其中许多引理，但在此处使用
    它无异于作弊，因为 [xsimpl] 自身的实现正依赖于这些引理中的多条。） *)

(** 算子 [H1 \-* H2] 对 [H1] 【逆变|Contravariant】、对 [H2] 【协变|Covariant】，
    正如蕴含算子 [->] 一般。 *)

Lemma hwand_himpl : forall H1 H1' H2 H2',
  H1' ==> H1 ->
  H2 ==> H2' ->
  (H1 \-* H2) ==> (H1' \-* H2').
Proof using.
  introv M1 M2. applys himpl_hwand_r. xchange M1.
  xchange (hwand_cancel H1 H2). applys M2.
Qed.

(** 谓词 [H1 \-* H2] 与 [H2 \-* H3] 合在一起可化简为 [H1 \-* H3]。这让人联想到
    算术恒等式 [(-H1 + H2) + (-H2 + H3) = (-H1 + H3)]，也对应于普通蕴含的传递性。 *)

Lemma hwand_trans_elim : forall H1 H2 H3,
  (H1 \-* H2) \* (H2 \-* H3) ==> (H1 \-* H3).
Proof using.
  intros. applys himpl_hwand_r. xchange (hwand_cancel H1 H2).
Qed.

(** 谓词 [H \-* H] 对空堆成立。直观上，我们可以将 [0] 改写为 [-H + H]。 *)

Lemma himpl_hempty_hwand_same : forall H,
  \[] ==> (H \-* H).
Proof using. intros. apply himpl_hwand_r. xsimpl. Qed.

(** 下面研究 [hwand] 与 [hempty]、[hpure] 之间的交互。 *)

(** 堆谓词 [\[] \-* H] 等价于 [H]。直观上，我们可以将 [-0+H] 改写为 [+H]。 *)

Lemma hwand_hempty_l : forall H,
  (\[] \-* H) = H.
Proof using.
  intros. unfold hwand. xsimpl.
  { intros H0 M. xchange M. }
  { xsimpl. }
Qed.

(** 上述引理表明，可以从魔杖的左侧移除 [\[]]。

    更一般地，只要 [P] 为真，纯谓词 [\[P]] 便可从魔杖的左侧移除。形式上： *)

(** **** 练习： 2 stars，标准，特别有用 (hwand_hpure_l) *)

Lemma hwand_hpure_l : forall P H,
  P ->
  (\[P] \-* H) = H.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 反过来，要证明某个堆满足 [\[P] \-* H2]，只需在假定 [P] 为真的条件下证明该堆
    满足 [H2]。形式上： *)

Lemma himpl_hwand_hpure_r : forall H1 H2 P,
  (P -> H1 ==> H2) ->
  H1 ==> (\[P] \-* H2).
Proof using. introv M. applys himpl_hwand_r. xsimpl. applys M. Qed.

(** **** 练习： 2 stars，标准，可选 (himpl_hwand_hpure_lr)

    证明 [\[P1 -> P2]] 蕴含 [\[P1] \-* \[P2]]。提示：先使用 [xpull]，再调用
    [xsimpl] 并提供一个显式实参，以指明蕴含式右侧的 [\exists] 应如何实例化。 *)
Lemma himpl_hwand_hpure_lr : forall (P1 P2:Prop),
  \[P1 -> P2] ==> (\[P1] \-* \[P2]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 另一条有趣的性质是，魔杖左侧的参数可以等价地【柯里化|Currying】或
    【反柯里化|Uncurrying】，正如类型为 [(A * B) -> C] 的函数等价于类型为
    [A -> B -> C] 的函数。

    堆谓词 [(H1 \* H2) \-* H3]、[H1 \-* (H2 \-* H3)] 与 [H2 \-* (H1 \-* H3)]
    彼此等价。直观上，它们都描述了缺失 [H1] 与 [H2] 两部分的 [H3]。 *)

(** 反柯里化形式 [(H1 \* H2) \-* H3] 与柯里化形式 [H1 \-* (H2 \-* H3)] 之间的等价性
    由下述引理形式化。第三种形式 [H2 \-* (H1 \-* H3)] 则由交换律 [H1 \* H2 = H2 \* H1]
    直接得出。 *)

Lemma hwand_curry_eq : forall H1 H2 H3,
  (H1 \* H2) \-* H3 = H1 \-* (H2 \-* H3).
Proof using.
  intros. applys himpl_antisym.
  { apply himpl_hwand_r. apply himpl_hwand_r.
    xchange (hwand_cancel (H1 \* H2) H3). }
  { apply himpl_hwand_r. xchange (hwand_cancel H1 (H2 \-* H3)).
    xchange (hwand_cancel H2 H3). }
Qed.

(** 还有一条有趣的性质：魔杖的右侧可以吸收与该魔杖作分离合取的资源。

    具体而言，由 [(H1 \-* H2) \* H3] 出发，可让魔杖中的 [H2] 吸收谓词 [H3]，从而
    得到 [H1 \-* (H2 \* H3)]。可以这样理解：「若你拥有 [H3]，且在获得 [H1] 时便拥有
    [H2]，那么在获得 [H1] 时，你就同时拥有 [H2] 与 [H3]。」 *)

Lemma hstar_hwand : forall H1 H2 H3,
  (H1 \-* H2) \* H3 ==> H1 \-* (H2 \* H3).
Proof using.
  intros. applys himpl_hwand_r. xsimpl. xchange (hwand_cancel H1 H2).
Qed.

(** 反向蕴含式并不成立：[H1 \-* (H2 \* H3)] 并不蕴含 [(H1 \-* H2) \* H3]。

    为看清原因，可将 [H1] 实例化为 [\[False]]。谓词 [\[False] \-* (H2 \* H3)] 等价于
    [True]，因而对堆不施加任何限制。然而要确立 [(\[False] \-* H2) \* H3]，就必须给出
    一块满足 [H3] 的堆。 *)

(** **** 练习： 1 star，标准，特别有用 (himpl_hwand_hstar_same_r)

    证明 [H1] 蕴含 [H2 \-* (H2 \* H1)]。 *)

Lemma himpl_hwand_hstar_same_r : forall H1 H2,
  H1 ==> (H2 \-* (H2 \* H1)).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，特别有用 (hwand_cancel_part)

    证明 [H1 \* ((H1 \* H2) \-* H3)] 可化简为 [H2 \-* H3]。 *)

Lemma hwand_cancel_part : forall H1 H2 H3,
  H1 \* ((H1 \* H2) \-* H3) ==> (H2 \-* H3).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准，可选 (hwand_frame)

    证明 [H1 \-* H2] 蕴含 [(H1 \* H3) \-* (H2 \* H3)]。提示：使用 [xsimpl]。 *)

Lemma hwand_frame : forall H1 H2 H3,
  H1 \-* H2 ==> (H1 \* H3) \-* (H2 \* H3).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 3 stars，标准，可选 (hwand_inv)

    证明如下关于 [hwand] 的【反演引理|Inversion Lemma】。该引理本质上刻画了
    [hwand] 蕴含名为 [hwand'] 的替代定义这一事实。 *)

Lemma hwand_inv : forall h1 h2 H1 H2,
  (H1 \-* H2) h2 ->
  H1 h1 ->
  Fmap.disjoint h1 h2 ->
  H2 (h1 \u h2).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End Hwand.

(* ================================================================= *)
(** ** 后置条件上的魔杖算子：[qwand] 的定义 *)

Module Qwand.
Import Hwand.

(** 接下来我们将魔杖推广到后置条件上，引入形如 [Q1 \--* Q2]、类型为 [hprop] 的堆谓词。

    注意，两个后置条件之间的魔杖产生的是一个堆谓词，而非后置条件。 *)

(** 定义算子 [qwand] 有两种方式。第一种遵循与 [hwand] 相同的模式，即存在量化某个
    堆谓词 [H0]，使得 [H0] 与 [Q1] 作分离合取能得到 [Q2]。 *)

Definition qwand' (Q1 Q2:val->hprop) : hprop :=
  \exists H0, H0 \* \[ Q1 \*+ H0 ===> Q2 ].

(** 第二种方式是借助 [hforall] 量词，直接在 [hwand] 之上定义 [qwand]。 *)

Definition qwand (Q1 Q2:val->hprop) : hprop :=
  \forall v, (Q1 v) \-* (Q2 v).

Notation "Q1 \--* Q2" := (qwand Q1 Q2) (at level 43).

(** 正如本章后文将确立的那样，[qwand] 与 [qwand'] 定义的是同一个算子。我们更倾向于
    采用 [qwand] 作为定义，因为在实践中，实例化全称量词是利用后置条件间魔杖的最常用
    方式。下述引理形式化了这一特化操作，它是 [\forall] 特化结果的直接推论。 *)

Lemma qwand_specialize : forall (v:val) (Q1 Q2:val->hprop),
  (Q1 \--* Q2) ==> (Q1 v \-* Q2 v).
Proof using.
  intros. unfold qwand. applys himpl_hforall_l v. xsimpl.
Qed.

(** 谓词 [qwand] 满足诸多与 [hwand] 性质一一对应的性质。首先，[qwand] 满足一条
    特征等价规则。 *)

Lemma qwand_equiv : forall H Q1 Q2,
      H ==> (Q1 \--* Q2)
  <-> (Q1 \*+ H) ===> Q2.
Proof using.
  intros. iff M.
  { intros x. xchange M. xchange (qwand_specialize x).
    xchange (hwand_cancel (Q1 x)). }
  { applys himpl_hforall_r. intros x. applys himpl_hwand_r.
    xchange (M x). }
Qed.

(** 其次，[qwand] 满足一条【抵消规则|Cancellation Rule】。 *)

Lemma qwand_cancel : forall Q1 Q2,
  Q1 \*+ (Q1 \--* Q2) ===> Q2.
Proof using. intros. rewrite <- qwand_equiv. applys qimpl_refl. Qed.

(** 第三，运算 [Q1 \--* Q2] 对 [Q1] 逆变、对 [Q2] 协变。 *)

Lemma qwand_himpl : forall Q1 Q1' Q2 Q2',
  Q1' ===> Q1 ->
  Q2 ===> Q2' ->
  (Q1 \--* Q2) ==> (Q1' \--* Q2').
Proof using.
  introv M1 M2. rewrite qwand_equiv. intros x.
  xchange (qwand_specialize x). xchange M1.
  xchange (hwand_cancel (Q1 x)). xchange M2.
Qed.

(** 第四，运算 [Q1 \--* Q2] 可以在其右侧吸收与之作分离合取的资源。 *)

Lemma hstar_qwand : forall Q1 Q2 H,
  (Q1 \--* Q2) \* H ==> Q1 \--* (Q2 \*+ H).
Proof using.
  intros. rewrite qwand_equiv. xchange (@qwand_cancel Q1).
Qed.

(** **** 练习： 1 star，标准，特别有用 (himpl_qwand_hstar_same_r)

    证明 [H] 蕴含 [Q \--* (Q \*+ H)]。 *)

Lemma himpl_qwand_hstar_same_r : forall H Q,
  H ==> Q \--* (Q \*+ H).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，可选 (qwand_cancel_part)

    证明 [H \* ((Q1 \*+ H) \--* Q2)] 可化简为 [Q1 \--* Q2]。提示：使用 [xchange]。 *)

Lemma qwand_cancel_part : forall H Q1 Q2,
  H \* ((Q1 \*+ H) \--* Q2) ==> (Q1 \--* Q2).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End Qwand.

(* ================================================================= *)
(** ** 使用 [xsimpl] 化简魔杖 *)

(** 我们可以扩展策略 [xsimpl]，使其能够识别魔杖并自动执行若干显而易见的化简。
    该扩展实现在文件 [LibSepSimpl] 中，它导出了此处演示的 [xsimpl] 版本。 *)

Module XsimplDemo.

(** [xsimpl] 能够识别可相互抵消的魔杖。例如，若一个迭代【分离合取|Separating Conjunction】
    同时包含 [H2 \-* H3] 与 [H2]，则这两个堆谓词可化简为 [H3]。 *)

Lemma xsimpl_demo_hwand_cancel : forall H1 H2 H3 H4 H5,
  H1 \* (H2 \-* H3) \* H4 \* H2 ==> H5.
Proof using. intros. xsimpl. Abort.

(** [xsimpl] 能够化简反柯里化形式的魔杖。例如，若一个迭代分离合取同时包含
    [(H1 \* H2 \* H3) \-* H4] 与 [H2]，则这两个谓词可化简为 [(H1 \* H3) \-* H4]。 *)

Lemma xsimpl_demo_hwand_cancel_partial : forall H1 H2 H3 H4 H5 H6,
  ((H1 \* H2 \* H3) \-* H4) \* H5 \* H2 ==> H6.
Proof using. intros. xsimpl. Abort.

(** 当蕴含式右侧经过初步化简后仅剩一个魔杖时，[xsimpl] 会自动应用引入规则
    [himpl_hwand_r]。在下例中，两侧先抵消 [H1]，随后 [H3] 从右侧移至左侧。 *)

Lemma xsimpl_demo_himpl_hwand_r : forall H1 H2 H3 H4 H5,
  H1 \* H2 ==> H1 \* (H3 \-* (H4 \* H5)).
Proof using. intros. xsimpl. Abort.

(** [xsimpl] 能够迭代执行涉及多个不同魔杖的化简。 *)

Lemma xsimpl_demo_hwand_iter : forall H1 H2 H3 H4 H5,
  H4 \* H3 ==> H5 ->
  H2 \* (H1 \-* H3) \* H4 \* (H2 \-* H1) ==> H5.
Proof using. intros. xsimpl. auto. Qed.

(** [xsimpl] 能够在两侧迭代执行化简。 *)

Lemma xsimpl_demo_hwand_iter_2 : forall H1 H2 H3 H4 H5,
  H1 \* H2 \* ((H1 \* H3) \-* (H4 \-* H5)) \* H4 ==> ((H2 \-* H3) \-* H5).
Proof using. intros. xsimpl. Qed.

(** [xsimpl] 也能处理后置条件上的魔杖。特别地，它能将 [Q1 \--* Q2] 与 [Q1 v] 的
    合取化简为 [Q2 v]。 *)

Lemma xsimpl_demo_qwand_cancel : forall v (Q1 Q2:val->hprop) H1 H2,
  (Q1 \--* Q2) \* H1 \* (Q1 v) ==> H2.
Proof using. intros. xsimpl. Abort.

(** [xsimpl] 能够证明右侧为魔杖的蕴含式。 *)
Lemma xsimpl_hwand_frame : forall H1 H2 H3,
  (H1 \-* H2) ==> ((H1 \* H3) \-* (H2 \* H3)).
Proof using.
  intros.
  (* [xsimpl] 的第一步是将目标转化为 [(H1 \-* H2) \* (H1 \* H3) ==> (H2 \* H3)]。 *)
  xsimpl.
Qed.

End XsimplDemo.

(* ================================================================= *)
(** ** 所有分离逻辑算子的小结 *)

Module SummaryHprop.

(** 核心算子直接定义为堆上的函数。 *)

  Definition hempty : hprop :=
    fun h => (h = Fmap.empty).

  Definition hsingle (p:loc) (v:val) : hprop :=
    fun h => (h = Fmap.single p v).

  Definition hstar (H1 H2 : hprop) : hprop :=
    fun h => exists h1 h2, H1 h1
                                /\ H2 h2
                                /\ Fmap.disjoint h1 h2
                                /\ h = Fmap.union h1 h2.

  Definition hexists A (J:A->hprop) : hprop :=
    fun h => exists x, J x h.

  Definition hforall (A : Type) (J : A -> hprop) : hprop :=
    fun h => forall x, J x h.

(** 其余算子均可借助核心算子来定义。 *)

Module ReaminingOperatorsDerived.

  Definition hpure (P:Prop) : hprop :=
    \exists (p:P), \[].

  Definition hand (H1 H2 : hprop) : hprop :=
    \forall (b:bool), if b then H1 else H2.

  Definition hor (H1 H2 : hprop) : hprop :=
    \exists (b:bool), if b then H1 else H2.

  Definition hwand (H1 H2 : hprop) : hprop :=
    \exists H0, H0 \* \[ (H1 \* H0) ==> H2 ].

  Definition qwand (Q1 Q2 : val->hprop) : hprop :=
    \forall v, (Q1 v) \-* (Q2 v).

End ReaminingOperatorsDerived.

(** 当然，这些派生算子也可直接定义为堆上的谓词，如下所示。但为这类底层定义确立性质，
    比为上述派生定义确立性质要耗费更多精力。确实，当算子定义为派生运算时，可以借助
    强大的蕴含式化简策略 [xsimpl] 来确立其性质。 *)

Module ReaminingOperatorsDirect.

  Definition hpure (P:Prop) : hprop :=
    fun h => (h = Fmap.empty) /\ P.

  Definition hor (H1 H2 : hprop) : hprop :=
    fun h => H1 h \/ H2 h.

  Definition hand (H1 H2 : hprop) : hprop :=
    fun h => H1 h /\ H2 h.
  Definition hwand (H1 H2:hprop) : hprop :=
    fun h => forall h', Fmap.disjoint h h' -> H1 h' -> H2 (h \u h').

  Definition qwand (Q1 Q2:val->hprop) : hprop :=
    fun h => forall v h', Fmap.disjoint h h' -> Q1 v h' -> Q2 v (h \u h').

End ReaminingOperatorsDirect.

End SummaryHprop.

(* ================================================================= *)
(** ** 分支框架规则 *)

Module RamifiedFrame.
Import Hwand Qwand.

(** 回顾后果-框架规则，它随处可见，例如策略 [xapp] 就用它来推理函数应用。 *)

Parameter triple_conseq_frame : forall H2 H1 Q1 t H Q,
  triple t H1 Q1 ->
  H ==> H1 \* H2 ->
  Q1 \*+ H2 ===> Q ->
  triple t H Q.

(** 该规则在实践中存在一个问题，后文将通过具体示例详加说明。不过从宏观上看，问题源于
    应用该规则时必须实例化 [H2]。手动提供 [H2] 并不切实际，因此需要将其推断出来。
    [H2] 的值可由 [H] 减去 [H1] 算出，所得结果随后用于最后一个前提以构造 [Q1 \*+ H2]。
    这种经由 [H2] 在子目标间传递信息的做法，可以通过为 [H2] 引入一个「evar」（即 Rocq
    的【归一变量|Unification Variable】）来实现。但当 [H] 包含存在量词时，该方法
    效果不佳。原因在于，策略 [xsimpl] 通常会先将这些存在量词从蕴含式 [H ==> H1 \* H2]
    中提取出来，而这些存在量化的变量并不在 [H2] 的作用域内，导致与 [H2] 关联的 evar
    往往实例化失败。 *)

(** 「分支框架规则」利用魔杖算子绕开了这一问题，它将 [H ==> H1 \* H2] 与
    [Q1 \*+ H2 ===> Q] 这两条前提合并为一条不再提及 [H2] 的前提，即
    [H ==> H1 \* (Q1 \--* Q)]。要理解它的由来，只需注意第二条前提 [Q1 \*+ H2 ===> Q]
    等价于 [H2 ==> (Q1 \--* Q)]。将第一条前提 [H ==> H1 \* H2] 中的 [H2] 替换为
    [Q1 \--* Q]，便得到新前提 [H ==> H1 \* (Q1 \--* Q)]。这一合并引导我们得出如下所示的
    「分支框架规则」陈述。 *)

Lemma triple_ramified_frame : forall H1 Q1 t H Q,
  triple t H1 Q1 ->
  H ==> H1 \* (Q1 \--* Q) ->
  triple t H Q.
Proof using.
  introv M W. applys triple_conseq_frame (Q1 \--* Q) M.
  { applys W. } { applys qwand_cancel. }
Qed.

(** 反过来，我们也能证明分支框架规则可推出后果-框架规则。因此，分支框架规则与
    后果-框架规则具有相同的表达能力。 *)

Lemma triple_conseq_frame_of_ramified_frame : forall H2 H1 Q1 t H Q,
  triple t H1 Q1 ->
  H ==> H1 \* H2 ->
  Q1 \*+ H2 ===> Q ->
  triple t H Q.
Proof using.
  introv M WH WQ. applys triple_ramified_frame M.
  xchange WH. xsimpl. rewrite qwand_equiv. applys WQ.
Qed.

(* ################################################################# *)
(** * 更多细节 *)

(* ================================================================= *)
(** ** 分支框架规则的优势 *)

(** 前文我们简要说明了后果-框架规则并不太适合在实际证明中使用，原因在于用 evar
    实例化规则中的堆谓词 [H2] 会引发问题。现在回到这一点，通过具体示例深入探讨该问题，
    并展示分支框架规则如何顺畅地处理同一示例。 *)

(** 再次回顾后果-框架规则。 *)

Parameter triple_conseq_frame' : forall H2 H1 Q1 t H Q,
  triple t H1 Q1 ->
  H ==> H1 \* H2 ->
  Q1 \*+ H2 ===> Q ->
  triple t H Q.

(** 这条规则在实践中的一个隐患在于必须确定 [H2]，它对应于 [H] 与 [H1] 之差。在实践中，
    显式提供 [H2] 极为繁琐。替代方案是将 [H2] 留作 evar，并指望将策略 [xsimpl] 应用于
    [H ==> H1 \* H2] 时能正确实例化 [H2]。这种方法在简单情形下可行，但在 [H] 包含
    存在量词时会失效。

    作为具体示例，回顾分配引用的原语 [ref] 的规约。 *)

Parameter triple_ref : forall (v:val),
  triple (val_ref v)
    \[]
    (funloc p => p ~~> v).

(** 假定我们希望导出如下三元组，它在 [triple_ref] 的前置条件与后置条件中都扩展了
    堆谓词 [\exists l' v', l' ~~> v']。

    该谓词描述了另一个完全未指定的引用单元的存在。这个例子虽有些刻意，但足以说明问题。 *)

Lemma triple_ref_extended : forall (v:val),
  triple (val_ref v)
    (\exists l' v', l' ~~> v')
    (funloc p => p ~~> v \* \exists l' v', l' ~~> v').

(** 让我们尝试从原始的 [triple_ref] 导出该规约。 *)

Proof using.
  intros. applys triple_conseq_frame.
  (* 观察出现在第二个与第三个子目标中的 evar [?H2] *)
  { applys triple_ref. }
  { (* 此处 [?H2] 理论上应当用左侧来实例化。但 [xsimpl] 的【概略|Strategy】
       是先从左侧提取量词。此后 [?H2] 的实例化便会失败，因为左侧包含了在
       引入 evar [?H2] 时其作用域中尚未定义的变量。 *)
    xsimpl.
Abort.

(** 现在改用分支框架规则完成同一个证明，观察上述问题如何不再出现。 *)

Lemma triple_ref_extended' : forall (v:val),
  triple (val_ref v)
    (\exists l' v', l' ~~> v')
    (funloc p => p ~~> v \* \exists l' v', l' ~~> v').
Proof using.
  intros. applys triple_ramified_frame.
  { applys triple_ref. }
  { xsimpl.
    (* 此处 [xsimpl] 的概略同样会从左侧拉出存在量化的变量。但这里一切顺利，
       因为后续推理仍在同一个子目标中，处于扩展后的 Rocq 语境作用域内。 *)
    intros l' v'.
     (* 现在的【证明义务|Proof Obligation】形如 [(l' ~~> v) ==> (Q1 \--* Q2)]，
        根据引理 [qwand_equiv]，它等价于 [Q1 \*+ (l' ~~> v) ===> Q2]。 *)
    rewrite qwand_equiv. (* 等同于 [apply qwand_equiv] *)
    intros x. xsimpl. auto. }
Qed.

End RamifiedFrame.

(* ================================================================= *)
(** ** 魔杖若干看似诱人却不成立的性质 *)

Module HwandFalse.
Import Hwand.

(** 蕴含式 [\[] ==> (H \-* H)] 对任意 [H] 都成立，但对称的蕴含式 [(H \-* H) ==> \[]]
    并不成立。作为【反例|Counterexample】，将 [H] 实例化为 [\[False]]。任意堆都满足
    [\[False] \-* \[False]]，但只有空堆才满足 [\[]]。 *)

Lemma himpl_hwand_same_hempty_counterexample :
  ~ (forall H, (H \-* H) ==> \[]).
Proof using.
  rew_logic. (* 将「非全称」改写为「存在非」 *)
  exists \[False]. intros M.
  lets (h,Hh): (@Fmap.exists_not_empty val _).
  forwards K: M h.
  { applys* himpl_hwand_r (fun h => h <> Fmap.empty). xsimpl*. }
  lets: hempty_inv K. false* Hh.
Qed.

(** 另一条看似诱人却不成立的魔杖性质是抵消引理的逆命题，即 [H2 ==> H1 \* (H1 \-* H2)]。
    它一般并不成立。作为反例，考虑 [H2 = \[]] 与 [H1 = \[False]]。空堆满足该蕴含式的
    左侧，但并不满足 [\[False] \* (\[False] \-* \[])]，因为无法凭空证明 [False]。 *)

Lemma not_himpl_hwand_r_inv_reciprocal : exists H1 H2,
  ~ (H2 ==> H1 \* (H1 \-* H2)).
Proof using.
  exists \[False] \[]. intros N. forwards K: N (Fmap.empty:heap).
  applys hempty_intro. rewrite hstar_hpure_l in K. destruct K. auto.
Qed.

(** 更一般地，任何「凭空」引入魔杖的蕴含式都值得警惕。

    蕴含式 [hwand_trans_elim]（即 [(H1 \-* H2) \* (H2 \-* H3) ==> (H1 \-* H3)]）
    是正确的，因为直观上其左侧表达了 [H1 <= H2] 且 [H2 <= H3]（其中 [<=] 粗略表示
    「作为子集」）。相反，逆向蕴含式 [(H1 \-* H3) ==> (H1 \-* H2) \* (H2 \-* H3)]
    并不成立。直观上，由 [H1 <= H3] 无法推出 [H1 <= H2] 或 [H2 <= H3]。 *)

End HwandFalse.

(* ################################################################# *)
(** * 选读材料 *)

(* ================================================================= *)
(** ** 魔杖各种替代定义之间的等价性 *)

Module HwandEquiv.
Implicit Type op : hprop->hprop->hprop.

(** 下面我们证明已介绍的 [hwand H1 H2] 四种【刻画|Characterization】之间的等价性：

    1. 直接以堆来表达的定义 [hwand]：
    [fun h => forall h', Fmap.disjoint h h' -> H1 h' -> H2 (h' \u h)]

    2. 借助已有算子表达的定义 [hwand]：
    [\exists H0, H0 \* \[ (H1 \* H0) ==> H2]]

    3. 通过等价式 [hwand_equiv] 给出的刻画：
    [forall H0 H1 H2, (H0 ==> H1 \-* H2) <-> (H1 \* H0 ==> H2)]。

    4. 通过引入规则 [himpl_hwand_r] 与消去规则 [hwand_cancel] 共同给出的刻画。

    为证明这四者等价，我们先证明 (1) 与 (2) 等价，再证明 (2) 与 (3) 等价，最后证明
    (3) 与 (4) 等价。 *)

Definition hwand_characterization_1 (op:hprop->hprop->hprop) :=
  op = (fun H1 H2 =>
         (fun h => forall h', Fmap.disjoint h h' -> H1 h' -> H2 (h' \u h))).

Definition hwand_characterization_2 (op:hprop->hprop->hprop) :=
  op = (fun H1 H2 => \exists H0, H0 \* \[ H1 \* H0 ==> H2 ]).

Definition hwand_characterization_3 (op:hprop->hprop->hprop) :=
  forall H0 H1 H2, (H0 ==> op H1 H2) <-> (H1 \* H0 ==> H2).

Definition hwand_characterization_4 (op:hprop->hprop->hprop) :=
     (forall H0 H1 H2, (H1 \* H0 ==> H2) -> (H0 ==> op H1 H2))
  /\ (forall H1 H2, (H1 \* (op H1 H2) ==> H2)).

(** 此处给出等价性证明以供参考，读者不必逐行细究其中的证明细节。 *)

Lemma hwand_characterization_1_eq_2 :
  hwand_characterization_1 = hwand_characterization_2.
Proof using.
  applys pred_ext_1. intros op.
  unfold hwand_characterization_1, hwand_characterization_2.
  asserts K: (forall A B, A = B -> (op = A <-> op = B)).
  { intros. iff; subst*. } apply K; clear K.
  apply pred_ext_3. intros H1 H2 h. iff M.
  { exists (=h). rewrite hstar_hpure_r. split.
    { auto. }
    { intros h3 K3. rewrite hstar_comm in K3.
      destruct K3 as (h1&h2&K1&K2&D&U). subst h1 h3.
      rewrites (>> union_comm_of_disjoint D). applys M D K2. } }
  { (* 此方向复现了 [hwand_inv] 的证明。 *)
    intros h1 D K1. destruct M as (H0&M).
    destruct M as (h0&h2&K0&K2&D'&U).
    lets (N&E): hpure_inv (rm K2). subst h h2.
    rewrite Fmap.union_empty_r in *.
    applys N. applys hstar_intro K1 K0. applys disjoint_sym D. }
Qed.

Lemma hwand_characterization_2_eq_3 :
  hwand_characterization_2 = hwand_characterization_3.
Proof using.
  applys pred_ext_1. intros op.
  unfold hwand_characterization_2, hwand_characterization_3. iff K.
  { subst. intros. (* apply hwand_equiv. *) iff M.
    { xchange M. intros H3 N. xchange N. }
    { xsimpl H0. xchange M. } }
  { apply fun_ext_2. intros H1 H2. apply himpl_antisym.
    { lets (M&_): (K (op H1 H2) H1 H2). xsimpl (op H1 H2).
      applys M. applys himpl_refl. }
    { xsimpl. intros H0 M. rewrite K. applys M. } }
Qed.

Lemma hwand_characterization_3_eq_4 :
  hwand_characterization_3 = hwand_characterization_4.
Proof using.
  applys pred_ext_1. intros op.
  unfold hwand_characterization_3, hwand_characterization_4. iff K.
  { split.
    { introv M. apply <- K. apply M. }
    { intros. apply K. auto. } }
  { destruct K as (K1&K2). intros. split.
    { introv M. xchange M. xchange (K2 H1 H2). }
    { introv M. applys K1. applys M. } }
Qed.

End HwandEquiv.

(* ================================================================= *)
(** ** 后置条件上魔杖的等价性结果 *)

Module QwandEquiv.
Implicit Type op : (val->hprop)->(val->hprop)->hprop.

(** 下面我们证明 [qwand H1 H2] 五种等价刻画之间的等价性：

    1. 直接以堆来表达的定义：
    [fun h => forall v h', Fmap.disjoint h h' -> Q1 v h' -> Q2 v (h \u h')]

    2. 借助已有算子表达的定义 [qwand]：
    [\exists H0, H0 \* \[ (Q1 \*+ H0) ===> Q2]]

    3. 借助全称量词表达的定义：
    [\forall v, (Q1 v) \-* (Q2 v)]

    4. 通过等价式 [hwand_equiv] 给出的刻画：
    [forall H0 H1 H2, (H0 ==> H1 \-* H2) <-> (H1 \* H0 ==> H2)]。

    5. 通过引入规则 [himpl_qwand_r] 与消去规则 [qwand_cancel] 共同给出的刻画。

    除 [qwand] 特有的定义 (3) 外，其余证明与 [hwand] 的等价性证明基本一致。 *)

Definition qwand_characterization_1 op :=
  op = (fun Q1 Q2 => (fun h => forall v h', Fmap.disjoint h h' ->
                                            Q1 v h' -> Q2 v (h \u h'))).

Definition qwand_characterization_2 op :=
  op = (fun Q1 Q2 => \exists H0, H0 \* \[ Q1 \*+ H0 ===> Q2 ]).

Definition qwand_characterization_3 op :=
  op = (fun Q1 Q2 => \forall v, (Q1 v) \-* (Q2 v)).

Definition qwand_characterization_4 op :=
  forall H0 Q1 Q2, (H0 ==> op Q1 Q2) <-> (Q1 \*+ H0 ===> Q2).

Definition qwand_characterization_5 op :=
     (forall H0 Q1 Q2, (Q1 \*+ H0 ===> Q2) -> (H0 ==> op Q1 Q2))
  /\ (forall Q1 Q2, (Q1 \*+ (op Q1 Q2) ===> Q2)).

(** 这里同样给出证明以供参考，读者不必细究其中的细节。 *)

Lemma hwand_characterization_1_eq_2 :
  qwand_characterization_1 = qwand_characterization_2.
Proof using.
  applys pred_ext_1. intros op.
  unfold qwand_characterization_1, qwand_characterization_2.
  asserts K: (forall A B, A = B -> (op = A <-> op = B)).
  { intros. iff; subst*. } apply K; clear K.
  apply pred_ext_3. intros Q1 Q2 h. iff M.
  { exists (=h). rewrite hstar_hpure_r. split.
    { auto. }
    { intros v h3 K3. rewrite hstar_comm in K3.
      destruct K3 as (h1&h2&K1&K2&D&U). subst h1 h3. applys M D K2. } }
  { intros v h1 D K1. destruct M as (H0&M).
    destruct M as (h0&h2&K0&K2&D'&U).
    lets (N&E): hpure_inv (rm K2). subst h h2.
    rewrite Fmap.union_empty_r in *.
    applys N. rewrite hstar_comm. applys hstar_intro K0 K1 D. }
Qed.

Lemma qwand_characterization_2_eq_3 :
  qwand_characterization_2 = qwand_characterization_3.
Proof using.
  applys pred_ext_1. intros op.
  unfold qwand_characterization_2, qwand_characterization_3.
  asserts K: (forall A B, A = B -> (op = A <-> op = B)).
  { intros. iff; subst*. } apply K; clear K.
  apply fun_ext_2. intros Q1 Q2. apply himpl_antisym.
  { xpull. intros H0 M. applys himpl_hforall_r. intros v.
    rewrite hwand_equiv. xchange M. }
  { xsimpl (qwand Q1 Q2). applys qwand_cancel. }
Qed.

Lemma qwand_characterization_2_eq_4 :
  qwand_characterization_2 = qwand_characterization_4.
Proof using.
  applys pred_ext_1. intros op.
  unfold qwand_characterization_2, qwand_characterization_4. iff K.
  { subst. intros. iff M.
    { xchange M. intros v H3 N. xchange N. }
    { xsimpl H0. xchange M. } }
  { apply fun_ext_2. intros H1 H2. apply himpl_antisym.
    { lets (M&_): (K (op H1 H2) H1 H2). xsimpl (op H1 H2).
      applys M. applys himpl_refl. }
    { xsimpl. intros H0 M. rewrite K. applys M. } }
Qed.

Lemma qwand_characterization_4_eq_5 :
  qwand_characterization_4 = qwand_characterization_5.
Proof using.
  applys pred_ext_1. intros op.
  unfold qwand_characterization_4, qwand_characterization_5. iff K.
  { split.
    { introv M. apply <- K. apply M. }
    { intros. apply K. auto. } }
  { destruct K as (K1&K2). intros. split.
    { introv M. xchange M. xchange (K2 Q1 Q2). }
    { introv M. applys K1. applys M. } }
Qed.

End QwandEquiv.

(* ================================================================= *)
(** ** 历史注记 *)

(** 魔杖算子早在分离逻辑诞生之初便已引入。从逻辑视角看，拥有这一算子合情合理；
    但从实践视角看，魔杖究竟如何简化规约与证明，最初并不总是显而易见。CFML-1.0 的
    经验表明，完全可以开发出一个验证框架并验证数千行高级数据结构与算法，而全程无需
    用到魔杖算子。然而，当魔杖被用于 (1) 分支框架规则，以及 (2) 【最弱前置条件|Weakest Precondition】
    风格的推理规则时，其价值便充分显现出来。

    分支框架规则的思想由 [Krishnaswami, Birkedal, and Aldrich 2010] (in Bib.v) 提出。
    本章表述的一般形式则由 [Hobor and Villard 2013] (in Bib.v) 提出。该规则后来尤其通过
    Iris 框架得到了广泛推广。 *)

(* 2026-12-11 18:05 *)
