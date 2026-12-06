(** * WPsound: 最弱前置条件生成器的可靠性 *)

Set Implicit Arguments.
From SLF Require Import WPsem WPgen.
Import WPgenRec.

Implicit Types f : var.
Implicit Types b : bool.
Implicit Types v : val.
Implicit Types h : heap.
Implicit Types P : Prop.
Implicit Types H : hprop.
Implicit Types Q : val->hprop.

(* ################################################################# *)
(** * 更多细节 *)

(** 本章展开对 [wpgen] 的【可靠性|Soundness】证明。核心定理断言：对任意项与
    【后置条件|Postcondition】，在空【替换|Substitution】【语境|Context】下，
    [wpgen] 生成的公式蕴含 [wp]。形式化地写为：[wpgen nil t Q ==> wp t Q]。
    本「更多细节」一节包含该定理的证明；「可选内容」一节则详述两个关于替换排列
    的技术引理的证明。本章可以安全跳过。 *)

(* ================================================================= *)
(** ** 谓词 [formula_sound] 的定义 *)

(** 我们旨在为 [wpgen] 确立的可靠性定理如下：

    Parameter wpgen_sound : forall E t Q,
      wpgen E t Q ==> wp (isubst E t) Q.
*)

(** 在深入证明细节之前，让我们先重新表述该可靠性定理，使【证明义务|Proof Obligation】
    和【归纳假设|Induction Hypothesis】更易阅读。为此，我们引入谓词
    [formula_sound t F]，读作「F 是对 t 可靠的公式」。它断言 [F] 是一个
    【最弱前置条件|Weakest Precondition】风格的公式，且蕴含 [wp t]。形式化定义如下： *)

Definition formula_sound (t:trm) (F:formula) : Prop :=
  forall Q, F Q ==> wp t Q.

(** 借助 [formula_sound]，[wpgen] 的可靠性定理可以重新表述如下：

    Parameter wpgen_sound : forall E t,
      formula_sound (isubst E t) (wpgen E t).
*)

(** 可靠性定理 [wpgen_sound] 通过对 [t] 归纳来证明。此归纳证明的每种情况对应一种
    项构造。对每种项构造，我们需要利用两个引理。第一个引理对所有项构造通用，称为
    [mkstruct_sound]，用于论证 [wpgen] 定义中出现 [mkstruct] 是可靠的。第二个引理
    则特定于该项构造。例如，[wpgen_sound_seq] 具有形式
    [formula_sound (trm_seq t1 t2) (wpgen_seq F1 F2)]。接下来我们详细说明如何陈述并
    证明 [wpgen_sound_seq]，然后给出完成 [wpgen_sound] 归纳证明所需的其他辅助引理。 *)

(* ================================================================= *)
(** ** 顺序执行情况下的可靠性 *)

(** 考虑可靠性定理 [wpgen_sound]，将其特化为 [t] 形如 [trm_seq t1 t2] 的情形。
    对应的陈述为： *)

Parameter wpgen_sound_seq_1 : forall E t1 t2,
  formula_sound (isubst E (trm_seq t1 t2))
                (wpgen E (trm_seq t1 t2)).

(** 让我们暂且忽略 [mkstruct]，也就是说，假装 [wpgen] 的定义中不含 [mkstruct]。
    在此假定下，[wpgen E (trm_seq t1 t2)] 求值为
    [wpgen_seq (wpgen E t1) (wpgen E t2)]。此外，表达式
    [isubst E (trm_seq t1 t2)] 求值为
    [trm_seq (isubst E t1) (isubst E t2)]。因此，待确立的可靠性陈述可改写为： *)

Parameter wpgen_sound_seq_2 : forall E t1 t2,
  formula_sound (trm_seq (isubst E t1) (isubst E t2))
                (wpgen_seq (wpgen E t1) (wpgen E t2)).

(** 由归纳假设，我们可假定 [wpgen E t1] 是对 [isubst E t1] 可靠的公式，同理
    [wpgen E t2] 是对 [isubst E t2] 可靠的公式。因此，在归纳步骤中实际需要证明的是： *)

Parameter wpgen_sound_seq_3 : forall E t1 t2,
  formula_sound (isubst E t1) (wpgen E t1) ->
  formula_sound (isubst E t2) (wpgen E t2) ->
  formula_sound (trm_seq (isubst E t1) (isubst E t2))
                (wpgen_seq (wpgen E t1) (wpgen E t2)).

(** 在上述陈述中，将 [isubst E t1] 抽象为 [t1']、[wpgen t1] 抽象为 [F1]，同样将
    [isubst E t2] 抽象为 [t2']、[wpgen t2] 抽象为 [F2]。该陈述改写为： *)

Lemma wpgen_seq_sound : forall t1' t2' F1 F2,
  formula_sound t1' F1 ->
  formula_sound t2' F2 ->
  formula_sound (trm_seq t1' t2') (wpgen_seq F1 F2).

(** 该陈述刻画了 [wpgen_seq] 定义正确性的本质。现在来证明它。 *)

Proof using.
  introv S1 S2.
  (* 展开可靠性陈述 *)
  unfolds formula_sound.
  (* 考虑任意后置条件 [Q] *)
  intros Q.
  (* 展开 [wpgen_seq F1 F2]，其定义为 [F1 (fun v => F2 Q)]。 *)
  unfolds wpgen_seq.
  (* 由【蕴含式|Entailment】的【传递性|Transitivity】 *)
  applys himpl_trans.
  (* 应用顺序执行的 wp 风格推理规则：
     [wp t1 (fun v => wp t2 Q) ==> wp (trm_seq t1 t2) Q]。 *)
  2:{ applys wp_seq. }
  (* 利用归纳假设完成证明 *)
  { applys himpl_trans.
    { applys S1. }
    { applys wp_conseq. intros v. applys S2. } }
Qed.

(* ================================================================= *)
(** ** 其他项构造的可靠性 *)

(** 类似地，对其他每一种语言构造，我们都陈述并证明关于 [formula_sound] 的引理。
    读者可以跳过证明细节，此处最值得关注的是这些陈述所遵循的模式。 *)

Lemma wpgen_val_sound : forall v,
  formula_sound (trm_val v) (wpgen_val v).
Proof using. intros. intros Q. unfolds wpgen_val. applys wp_val. Qed.

Lemma wpgen_let_sound : forall F1 F2of x t1 t2,
  formula_sound t1 F1 ->
  (forall v, formula_sound (subst x v t2) (F2of v)) ->
  formula_sound (trm_let x t1 t2) (wpgen_let F1 F2of).
Proof using.
  introv S1 S2. intros Q. unfolds wpgen_let. applys himpl_trans_r wp_let.
  applys himpl_trans S1. applys wp_conseq. intros v. applys S2.
Qed.

Lemma wpgen_if_sound : forall F1 F2 t0 t1 t2,
  formula_sound t1 F1 ->
  formula_sound t2 F2 ->
  formula_sound (trm_if t0 t1 t2) (wpgen_if t0 F1 F2).
Proof using.
  introv S1 S2. intros Q. unfold wpgen_if. xpull. intros b ->.
  applys himpl_trans_r wp_if. case_if. { applys S1. } { applys S2. }
Qed.

Lemma wpgen_app_sound : forall t,
  formula_sound t (wpgen_app t).
Proof using.
  intros t Q. unfold wpgen_app. xpull. intros H M. rewrite wp_equiv. apply M.
Qed.

Lemma wpgen_fail_sound : forall t,
  formula_sound t wpgen_fail.
Proof using. intros. intros Q. unfold wpgen_fail. xpull. Qed.

Lemma wpgen_fun_sound : forall x t1 Fof,
  (forall vx, formula_sound (subst x vx t1) (Fof vx)) ->
  formula_sound (trm_fun x t1) (wpgen_fun Fof).
Proof using.
  introv M. intros Q. unfolds wpgen_fun. applys himpl_hforall_l (val_fun x t1).
  xchange hwand_hpure_l.
  { intros. applys himpl_trans_r. { applys* wp_app_fun. } { applys* M. } }
  { applys wp_fun. }
Qed.

Lemma wpgen_fix_sound : forall f x t1 Fof,
  (forall vf vx, formula_sound (subst x vx (subst f vf t1)) (Fof vf vx)) ->
  formula_sound (trm_fix f x t1) (wpgen_fix Fof).
Proof using.
  introv M. intros Q. unfolds wpgen_fix.
  applys himpl_hforall_l (val_fix f x t1). xchange hwand_hpure_l.
  { intros. applys himpl_trans_r. { applys* wp_app_fix. } { applys* M. } }
  { applys wp_fix. }
Qed.

(** 以下附加引理确立了不在局部函数定义内部递归的 [wpgen] 版本的可靠性。 *)

Lemma wpgen_fun_val_sound : forall x t,
  formula_sound (trm_fun x t) (wpgen_val (val_fun x t)).
Proof using. intros. intros Q. unfolds wpgen_val. applys wp_fun. Qed.

Lemma wpgen_fix_val_sound : forall f x t,
  formula_sound (trm_fix f x t) (wpgen_val (val_fix f x t)).
Proof using. intros. intros Q. unfolds wpgen_val. applys wp_fix. Qed.

(* ================================================================= *)
(** ** 谓词变换器 [mkstruct] 的可靠性 *)

(** 上文忽略了 [wpgen] 所生成公式开头的 [mkstruct]。接下来我们证明，在公式中插入
    [mkstruct] 保持其可靠性。换言之，若公式 [F] 是 [t] 的合法最弱前置条件，则
    [mkstruct F] 亦然。

    Lemma mkstruct_sound : forall t F,
      formula_sound t F ->
      formula_sound t (mkstruct F).

    为证明此结论，首先需表明 [mkstruct] 这一【谓词变换器|Predicate Transformer】不改变
    任何形如 [wp t] 的公式的含义。直观上，[mkstruct] 为应用【分离逻辑|Separation Logic】
    的【结构规则|Structural Rules】提供支持；但公式 [wp t] 【天然】满足所有结构规则，
    因此将 [wp t] 包裹在 [mkstruct] 调用中既不增强也不削弱其表达能力。 *)

Lemma mkstruct_wp : forall t,
  mkstruct (wp t) = (wp t).
Proof using.
  intros. applys fun_ext_1. intros Q. applys himpl_antisym.
  { unfold mkstruct. xpull. intros H Q' M. applys wp_conseq_frame M. xsimpl. }
  { applys mkstruct_erase. }
Qed.

(** 现在我们可以证明目标结论 [mkstruct_sound] 了。 *)

Lemma mkstruct_sound : forall t F,
  formula_sound t F ->
  formula_sound t (mkstruct F).
Proof using.
  introv M. unfolds formula_sound. intros Q.
  rewrite <- mkstruct_wp. applys mkstruct_monotone. applys M.
Qed.

(** 同一结论还有另一种更底层的证明方式：展开 [mkstruct] 的定义，并利用 [wp] 的
    后果-框架规则。 *)

Lemma mkstruct_sound' : forall t F,
  formula_sound t F ->
  formula_sound t (mkstruct F).
Proof using.
  introv M. unfolds formula_sound.
  (* 考虑任意后置条件 [Q] *)
  intros Q.
  (* 展开 [mkstruct] 的定义 *)
  unfolds mkstruct.
  (* 提取 [mkstruct] 定义中量化的 [Q'] *)
  xsimpl. intros Q'.
  (* 利用假设 [forall Q, F Q ==> wp t Q] *)
  xchange (M Q').
  (* 利用 [wp] 的结构规则完成证明。 *)
  applys wp_ramified.
Qed.

(** [mkstruct] 的另一有趣性质是【幂等性|Idempotence】，即
    [mkstruct (mkstruct F) = mkstruct F]。幂等性断言，多次应用谓词 [mkstruct]
    并不会比仅应用一次提供更强的表达能力。

    直观上，幂等性特别反映了以下事实：由于蕴含式具有传递性，两次嵌套应用
    【后果规则|Rule of Consequence】总可合并为一次应用；类似地，两次嵌套应用
    【框架规则|Frame Rule】也总可合并为一次应用（先对 [H1] 应用框架规则再对 [H2]
    应用框架规则，等价于直接对 [H1 \* H2] 应用框架规则）。 *)

(** **** 练习： 3 stars，标准，特别有用 (mkstruct_idempotent)

    完成 [mkstruct] 幂等性的证明。提示：善用 [xpull] 和 [xsimpl]。 *)

Lemma mkstruct_idempotent : forall F,
  mkstruct (mkstruct F) = mkstruct F.
Proof using.
  intros. apply fun_ext_1. intros Q. applys himpl_antisym.
  (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 刻画迭代替换性质的引理 *)

(** 在 [wpgen] 的可靠性证明中，我们需要用到【迭代替换|Iterated Substitution】函数
    [isubst] 的两条基本性质。第一条性质断言，空语境上的替换是恒等变换。该结论有助于
    美化最终可靠性定理的陈述。 *)

Parameter isubst_nil : forall t,
  isubst nil t = t.

(** 第二条性质断言，对语境 [(x,v)::E] 进行替换，等价于先对语境 [rem x E] 替换，
    再执行 [subst x v] 替换。该性质用于处理 let 绑定情形。 *)

Parameter isubst_rem : forall x v E t,
  isubst ((x,v)::E) t = subst x v (isubst (rem x E) t).

(** 这两条引理的证明颇具技术性，且对本课程而言意义有限，读者可在本章末尾的
    「可选内容」中查阅。 *)

(* ================================================================= *)
(** ** [wpgen] 可靠性证明的主归纳 *)

(** 至此，我们终于可以确立 [wpgen E t] 的可靠性。如前所述，证明通过对 [t] 实施
    【结构归纳|Structural Induction】完成。对每种项构造，证明分为两步：

    - 第一步，调用引理 [mkstruct_sound] 论证 [wpgen] 所生成前导 [mkstruct] 的可靠性；
    - 第二步，调用该项构造专属的可靠性引理，例如顺序执行对应的 [wpgen_seq_sound]。 *)

Lemma wpgen_sound_induct : forall E t,
  formula_sound (isubst E t) (wpgen E t).
Proof using.
  intros. gen E. induction t; intros; simpl;
   applys mkstruct_sound. (* 对所有情况通用 *)
  { applys wpgen_val_sound. }
  { rename v into x. unfold wpgen_var. case_eq (lookup x E).
    { intros v EQ. applys wpgen_val_sound. }
    { intros N. applys wpgen_fail_sound. } }
  { applys wpgen_fun_sound.
     { intros vx. rewrite <- isubst_rem. applys IHt. } }
  { introv IH. applys wpgen_fix_sound IH.
    { intros vf vx. rewrite <- isubst_rem_2. applys IHt. } }
  { applys wpgen_app_sound. }
  { applys wpgen_seq_sound. { applys IHt1. } { applys IHt2. } }
  { rename v into x. applys wpgen_let_sound.
    { applys IHt1. }
    { intros v. rewrite <- isubst_rem. applys IHt2. } }
  { applys wpgen_if_sound. { applys IHt2. } { applys IHt3. } }
Qed.

(* ================================================================= *)
(** ** 闭项上 [wpgen] 可靠性的陈述 *)

(** 对于【闭项|Closed Term】 [t]，语境 [E] 实例化为 [nil]，而 [isubst nil t]
    化简为 [t]。由此可推导出 [wpgen] 的主可靠性陈述。 *)

Lemma wpgen_sound : forall t Q,
  wpgen nil t Q ==> wp t Q.
Proof using.
  introv M. lets N: (wpgen_sound nil t). rewrite isubst_nil in N. applys* N.
Qed.

(** 引理 [triple_of_wpgen] 对出现在三元组中的给定程序 [t] 触发 [wpgen] 的初始求值。 *)

Lemma triple_of_wpgen : forall t H Q,
  H ==> wpgen nil t Q ->
  triple t H Q.
Proof using.
  introv M. rewrite <- wp_equiv. xchange M. applys wpgen_sound.
Qed.

(** 引理 [triple_app_fun_from_wpgen] 是【策略|Tactic】 [xwp] 实现的核心。它是
    [triple_of_wpgen] 的特化版本，专门用于为函数应用确立三元组。本质上，该引理是对
    规则 [triple_app_fun] 的重新表述，但会对函数体触发一次 [wpgen] 求值。 *)

Lemma triple_app_fun_from_wpgen : forall v1 v2 x t1 H Q,
  v1 = val_fun x t1 ->
  H ==> wpgen ((x,v2)::nil) t1 Q ->
  triple (trm_app v1 v2) H Q.
Proof using.
  introv M1 M2. applys triple_app_fun M1.
  asserts_rewrite (subst x v2 t1 = isubst ((x,v2)::nil) t1).
  { rewrite isubst_rem. rewrite* isubst_nil. }
  rewrite <- wp_equiv. xchange M2. applys wpgen_sound_induct.
Qed.

(** 引理 [triple_app_fix_from_wpgen] 与之类似，但用于处理递归函数。 *)

Lemma triple_app_fix_from_wpgen : forall v1 v2 f x t1 H Q,
  v1 = val_fix f x t1 ->
  H ==> wpgen ((f,v1)::(x,v2)::nil) t1 Q ->
  triple (trm_app v1 v2) H Q.
Proof using.
  introv M1 M2. applys triple_app_fix M1.
  asserts_rewrite (subst x v2 (subst f v1 t1)
                 = isubst ((f,v1)::(x,v2)::nil) t1).
  { rewrite isubst_rem_2. rewrite* isubst_nil. }
  rewrite <- wp_equiv. xchange M2. applys wpgen_sound_induct.
Qed.

(* ################################################################# *)
(** * 可选内容 *)

(* ================================================================= *)
(** ** 迭代替换性质的证明 *)

Module IsubstProp.

Open Scope liblist_scope.

Implicit Types E : ctx.

(** 回顾 [isubst E t] 表示将【关联列表|Association List】 [E] 中的所有绑定对项 [t]
    执行【多重替换|Multi-Substitution】。对 [wpgen] 的可靠性证明及其推论
    [triple_app_fun_from_wpgen] 的证明，依赖于迭代替换的两条核心性质，分别由引理
    [isubst_nil] 和 [isubst_rem] 刻画，下面我们来陈述并证明它们：

    isubst nil t = t

    subst x v (isubst (rem x E) t) = isubst ((x,v)::E) t
*)

(** 第一条引理通过归纳即可直接证明。TLC 策略 [fequals] 是 Rocq 策略 [f_equal] 的
    增强变体。 *)

Lemma isubst_nil : forall t,
  isubst nil t = t.
Proof using.
  intros t. induction t; simpl; fequals.
Qed.

(** 第二条引理的证明要复杂得多。我们先引入「两个等价语境」 [E1] 与 [E2] 的概念，
    并论证对两个等价语境执行替换会得到相同结果。随后再引入「定义域互不相交的语境」
    这一概念，论证若 [E1] 与 [E2] 互不相交，则
    [isubst (E1 ++ E2) t = isubst E1 (isubst E2 t)]。

    在开始之前，我们先介绍策略 [case_var]，它有助于对变量相等性进行
    【分类讨论|Case Analysis】；此外我们还会证明一条辅助引理，用于刻画从语境中
    移除某条绑定后的查找结果。该策略在文件 [LibSepVar.v] 中的定义如下：

    Tactic Notation "case_var" :=
      repeat rewrite var_eq_spec in *; repeat case_if.

    策略 [case_var*] 是 [case_var] 后接自动化（本质上即 [eauto]）的简写。 *)

(** 一条核心辅助引理将 [subst] 与 [isubst] 联系起来。 *)

Lemma subst_eq_isubst_one : forall x v t,
  subst x v t = isubst ((x,v)::nil) t.
Proof using.
  intros. induction t; simpl.
  { fequals. }
  { case_var*. }
  { fequals. case_var*. { rewrite* isubst_nil. } }
  { fequals. case_var; try case_var; simpl; try case_var;
              try rewrite isubst_nil; auto. }
  { fequals*. }
  { fequals*. }
  { fequals*. case_var*. { rewrite* isubst_nil. } }
  { fequals*. }
Qed.

(** 关于在移除绑定后的语境中查找的引理。 *)

Lemma lookup_rem : forall x y E,
  lookup x (rem y E) = if var_eq x y then None else lookup x E.
Proof using.
  intros. induction E as [|(z,v) E'].
  { simpl. case_var*. }
  { simpl. case_var*; simpl; case_var*. }
Qed.

(** 关于在拼接语境上移除绑定的引理。 *)

Lemma rem_app : forall x E1 E2,
  rem x (E1 ++ E2) = rem x E1 ++ rem x E2.
Proof using.
  intros. induction E1 as [|(y,w) E1']; rew_list; simpl. { auto. }
  { case_var*. { rew_list. fequals. } }
Qed.

(** 等价语境的定义。 *)

Definition ctx_equiv E1 E2 :=
  forall x, lookup x E1 = lookup x E2.

(** 移除操作保持语境等价性。 *)

Lemma ctx_equiv_rem : forall x E1 E2,
  ctx_equiv E1 E2 ->
  ctx_equiv (rem x E1) (rem x E2).
Proof using.
  introv M. unfolds ctx_equiv. intros y.
  do 2 rewrite lookup_rem. case_var*.
Qed.

(** 对等价语境执行替换会得到相等的结果。 *)

Lemma isubst_ctx_equiv : forall t E1 E2,
  ctx_equiv E1 E2 ->
  isubst E1 t = isubst E2 t.
Proof using.
  hint ctx_equiv_rem.
  intros t. induction t; introv EQ; simpl; fequals*.
  { rewrite EQ. auto. }
Qed.

(** 互不相交语境的定义。 *)

Definition ctx_disjoint E1 E2 :=
  forall x v1 v2, lookup x E1 = Some v1 -> lookup x E2 = Some v2 -> False.

(** 移除操作保持不相交性。 *)

Lemma ctx_disjoint_rem : forall x E1 E2,
  ctx_disjoint E1 E2 ->
  ctx_disjoint (rem x E1) (rem x E2).
Proof using.
  introv D. intros y v1 v2 K1 K2. rewrite lookup_rem in *.
  case_var. applys* D K1 K2.
Qed.

(** 在两个互不相交语境 [E1] 与 [E2] 的拼接中查找，若在 [E1] 中查找成功则等价于
    在 [E1] 中查找，否则等价于在 [E2] 中查找。 *)

Lemma lookup_app : forall x E1 E2,
  lookup x (E1 ++ E2) = match lookup x E1 with
                        | None => lookup x E2
                        | Some v => Some v
                        end.
Proof using.
  introv. induction E1 as [|(y,w) E1']; rew_list; simpl; intros.
  { auto. }
  { case_var*. }
Qed.

(** 核心归纳表明 [isubst] 对语境拼接具有分配律。 *)

Lemma isubst_app : forall t E1 E2,
  isubst (E1 ++ E2) t = isubst E2 (isubst E1 t).
Proof using.
  hint ctx_disjoint_rem.
  intros t. induction t; simpl; intros.
  { fequals. }
  { rename v into x. rewrite* lookup_app.
    case_eq (lookup x E1); introv K1; case_eq (lookup x E2); introv K2; auto.
    { simpl. rewrite* K2. }
    { simpl. rewrite* K2. } }
  { fequals. rewrite* rem_app. }
  { fequals. do 2 rewrite* rem_app. }
  { fequals*. }
  { fequals*. }
  { fequals*. { rewrite* rem_app. } }
  { fequals*. }
Qed.

(** 下一条引理断言，若语境的定义域互不相交，则替换中语境的拼接顺序无关紧要。 *)

Lemma isubst_app_swap : forall t E1 E2,
  ctx_disjoint E1 E2 ->
  isubst (E1 ++ E2) t = isubst (E2 ++ E1) t.
Proof using.
  introv D. applys isubst_ctx_equiv. applys* ctx_disjoint_equiv_app.
Qed.

(** 最后，我们推导出 [isubst] 的目标性质。 *)

Lemma isubst_rem : forall x v E t,
  isubst ((x, v)::E) t = subst x v (isubst (rem x E) t).
Proof using.
  intros. rewrite subst_eq_isubst_one. rewrite <- isubst_app.
  rewrite isubst_app_swap.
  { applys isubst_ctx_equiv. intros y. rew_list. simpl. case_var*.
    { rewrite lookup_rem. case_var*. } }
  { intros y v1 v2 K1 K2. simpls. case_var.
    { subst. rewrite lookup_rem in K1. case_var*. } }
Qed.

(** 我们还证明一条变体引理，用于在 [wpgen] 的可靠性证明中处理递归函数。 *)

Lemma isubst_rem_2 : forall f x vf vx E t,
    isubst ((f,vf)::(x,vx)::E) t
  = subst x vx (subst f vf (isubst (rem x (rem f E)) t)).
Proof using.
  intros. do 2 rewrite subst_eq_isubst_one. do 2 rewrite <- isubst_app.
  rewrite isubst_app_swap.
  { applys isubst_ctx_equiv. intros y. rew_list. simpl.
    do 2 rewrite lookup_rem. case_var*. }
  { intros y v1 v2 K1 K2. rew_listx in *. simpls.
    do 2 rewrite lookup_rem in K1. case_var. }
Qed.

End IsubstProp.

(* 2026-12-06 15:08 *)
