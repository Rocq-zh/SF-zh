(** * WPsem: 最弱前置条件的语义 *)

Set Implicit Arguments.
From SLF Require Export Rules.

Implicit Types f : var.
Implicit Types b : bool.
Implicit Types v w : val.
Implicit Types p : loc.
Implicit Types h : heap.
Implicit Types P : Prop.
Implicit Types H : hprop.
Implicit Types Q : val->hprop.

(* ################################################################# *)
(** * 初步浏览 *)

(** 本章介绍【分离逻辑|Separation Logic】三元组的【最弱前置条件|Weakest Precondition】
    概念，写作 [wp t Q]。

    [wp t Q] 旨在作为一个【堆谓词|Heap Predicate】（类型为 [hprop]），满足
    [H ==> wp t Q] 当且仅当 [triple t H Q]。 *)

(** 引入最弱前置条件有两方面好处：

      - 使用 [wp] 能大幅减少所需的【结构规则|Structural Rules】数量，
        从而减少实际证明中所需的【策略|Tactic】数量；

      - 谓词 [wp] 将为下一章构建「【特征公式|Characteristic Formula】生成器」提供指导，
        而该生成器正是 CFML 工具的核心组件。 *)

(** 从宏观上看：

       - (1) wp 与三元组是同一事物的等价表述。

       - (2) wp 具有实用优势，能大幅减少所需的【推理规则|Reasoning Rule】与策略数量。

       - (3) 函数【规约|Specification】用三元组书写时依然更直观易读。
*)

(** 本章内容包括：

      - 由 [wp] 刻画的最弱前置条件概念，
      - [wp] 风格下结构规则的重新表述，以及
      - [wp] 风格下推理规则的重新表述。

    贯穿本章，我们的目标是直接基于 [eval] 所定义的语义来建立 [wp] 风格的推理规则，
    而非从前几章已证明的三元组推理规则推导出 [wp] 风格的规则。
    这样做的意义在于展示基于 [wp] 构建程序验证框架时最直接的证明过程。
    *)

(** 「选学内容」一节将介绍 [wp] 的几种等价定义、推导 [wp] 风格推理规则的替代证明，
    以及「【德州三元组|Texan Triple】」的介绍，后者使用【魔杖|Magic Wand】而非三元组
    来重新表述函数规约。 *)

(* ================================================================= *)
(** ** 最弱前置条件的定义 *)

(** 考虑一个项 [t] 与一个【后置条件|Postcondition】 [Q]。

    表达式 [wp t Q] 称为项 [t] 关于后置条件 [Q] 的「最弱前置条件」。

    它是一个堆谓词，使得对于任意堆谓词 [H]，【蕴含式|Entailment】
    [H ==> wp t Q] 成立当且仅当 [triple t H Q] 成立。 *)

(** 此时 [wp] 的概念或许显得有些神秘，希望它在本章余下部分会变得越来越清晰。 *)

(** 第一个关键观察是，[wp] 实际上只是谓词 [eval] 的一种重新表述。
    为理解这一点，请回顾 [triple t H Q] 的定义：

    Definition triple (t:trm) (H:hprop) (Q:val->hprop) : Prop :=
      forall s, H s -> eval s t Q.

    根据定义，谓词 [wp] 应当满足 [H ==> wp t Q] 等价于 [triple t H Q]。
    而 [H ==> wp t Q] 展开为 [forall s, H s -> wp t Q s]。
    若将 [forall s, H s -> eval s t Q] 与 [forall s, H s -> wp t Q s] 对比，
    便可见 [wp t Q s] 应当对应于 [eval s t Q]。换言之，[wp t Q] 应当对应于
    [fun s => eval s t Q]。 *)

Definition wp (t : trm) (Q : val->hprop) : hprop :=
  fun s => eval s t Q.

(** 注：读者可能会疑惑，为何不通过调整先前 [eval] 定义的参数顺序，直接将 [wp]
    定义为 [eval] 本身。这当然可行，但将 [wp] 与 [eval] 等同起来的好处有限，
    且有两个相互独立的理由促使我们不走这条路。

    首先，【全大步|Omni-Big-Step】谓词 [eval s t Q] 是作为【大步|Big-Step】谓词
    [eval s t s' v] 的直接推广而设计的，它将单个终止配置 [(s',v)] 推广为终止配置
    的集合 [Q]。从语义的视角来看，我们将配置 [(s,t)] 视为输入、集合 [Q] 视为输出，
    因此把输入状态 [s] 放在最后一个参数、写成 [eval t Q s] 会显得相当别扭。

    其次，我们这里考察的是一种简单的分离逻辑，其中堆谓词是关于物理状态的谓词，
    类型为 [heap->Prop]，而 [heap] 恰好对应状态 [s] 的类型。更高级的分离逻辑则具有
    所谓「【幽灵状态|Ghost State】」（例如用于表示与锁关联的【不变式|Invariant】）。
    在这类逻辑中，堆谓词同时作用于物理状态和幽灵状态。换言之，[heap] 类型通常
    不仅包含状态 [s]。这段讨论的要点在于：对于更高级的分离逻辑，[wp] 不仅仅是 [eval]，
    因此没有理由试图将二者等同。 *)

(** 如预期所示，蕴含式 [H ==> wp t Q] 成立当且仅当 [triple t H Q] 成立。 *)

Lemma wp_equiv : forall t H Q,
  (H ==> wp t Q) <-> (triple t H Q).
Proof using.
  iff M. { introv Hs. applys M Hs. } { introv Hs. applys M Hs. }
Qed.

(** 定义 [wp] 还有其他几种方式。正如我们将在本章末尾展示的，它们彼此等价。
    上述定义能为推理规则带来最简洁的证明。事实上，推理规则的正确性必须基于语义来证明，
    而语义正是由谓词 [eval] 刻画的。 *)

(** 下面解释为何将 [wp] 称为「最弱前置条件」。首先，[wp t Q] 始终是 [t] 关于
    后置条件 [Q] 的一个【有效】前置条件。 *)

Lemma wp_pre : forall t Q,
  triple t (wp t Q) Q.
Proof using. intros. rewrite <- wp_equiv. applys himpl_refl. Qed.

(** 其次，[wp t Q] 是 [t] 与 [Q] 的所有有效前置条件中「最弱」的一个，
    意思是对于任意其他有效前置条件 [H]（即满足 [triple t H Q]），
    [H] 都蕴含 [wp t Q]。 *)

Lemma wp_weakest : forall t H Q,
  triple t H Q ->
  H ==> wp t Q.
Proof using. introv M. rewrite wp_equiv. applys M. Qed.

(* ================================================================= *)
(** ** 最弱前置条件风格的结构规则 *)

(** 接下来我们以【最弱前置条件风格|Weakest-Precondition Style】重新表述
    【框架规则|Frame Rule】和【后果规则|Rule of Consequence】。

    给定项 [t] 与后置条件 [Q]，若 [t] 终止并产生一个输出值与输出状态，
    且二者共同满足后置条件 [Q]，则称「[t] 产生 [Q]」。 *)

(* ----------------------------------------------------------------- *)
(** *** 框架规则 *)

(** [wp] 的框架规则断言 [(wp t Q) \* H] 蕴含 [wp t (Q \*+ H)]。
    该语句可解读如下：若你同时拥有一块满足 [H] 的状态，以及一块在其上执行 [t]
    会产生 [Q] 的状态，则你拥有一块在其上执行 [t] 会产生 [Q \*+ H]（即同时产生
    [Q] 与 [H]）的状态。 *)

Lemma wp_frame : forall t H Q,
  (wp t Q) \* H ==> wp t (Q \*+ H).

(** 该引理通过利用 [eval] 上的框架性质得以证明。（它也可以通过 [wp_equiv] 与
    [triple_frame] 推导得出，但此处的重点是在不提及 [triple] 的前提下直接推导
    [wp] 的性质。） *)

Proof using.
  intros. unfold wp. intros h HF.
  lets (h1&h2&M1&M2&MD&MU): hstar_inv HF.
  subst. applys eval_conseq.
  { applys eval_frame M1 MD. }
  { xsimpl. intros h' ->. applys M2. }
Qed.

(** 看到 [wp_frame] 所表达的蕴含式，读者可能会好奇反向蕴含是否成立，即
    [wp t (Q \*+ H)] 是否蕴含 [(wp t Q) \* H]。一般而言，该反向蕴含并不成立。
    考虑反例项 [t]，定义为 [let p = ref 1 in 0]。该项返回 [0]，并产生一个可用
    [\exists p, (p ~~> 1)] 描述的【悬垂引用|Dangling Reference】单元。
    令 [Q] 为 [fun r => \[r = 0]]，[H] 为 [\exists p, (p ~~> 1)]。
    项 [t] 在空堆中执行并终止，且满足后置条件 [Q \*+ H]。因此，谓词
    [wp t (Q \*+ H)] 对空堆成立。然而 [(wp t Q) \* H] 对空堆并不成立，
    因为描述单个内存单元的 [H] 无法从空堆中划分出来。
    由此可得，[wp t (Q \*+ H)] 一般并不蕴含 [(wp t Q) \* H]。 *)

(** [wp_frame] 与规则 [triple_frame] 之间的联系未必一目了然。
    回顾三元组框架规则的陈述：

    triple t H1 Q ->
    triple t (H1 \* H) (Q \*+ H)

    根据特征等价式 [wp_equiv]，我们将 [triple t H Q] 模式替换为 [H ==> wp t Q]，
    即得到如下陈述。 *)

Lemma wp_frame_trans : forall t H1 Q H,
  H1 ==> wp t Q ->
  (H1 \* H) ==> wp t (Q \*+ H).

(** 若利用蕴含式的【传递性|Transitivity】消去 [H1]，则恰好得到 [wp_frame]，
    如下方证明脚本所示。 *)

Proof using. introv M. xchange M. applys* wp_frame. Qed.

(* ----------------------------------------------------------------- *)
(** *** 后果规则 *)

(** [wp] 的后果规则是一种【协变性|Covariance】性质：它断言 [wp t Q] 关于 [Q]
    协变。换言之，若 [Q1] 蕴含 [Q2]，则 [wp t Q1] 蕴含 [wp t Q2]。 *)

Lemma wp_conseq : forall t Q1 Q2,
  Q1 ===> Q2 ->
  wp t Q1 ==> wp t Q2.
Proof using. unfold wp. introv M. intros s Hs. applys* eval_conseq. Qed.

(** 这里同样地，它与对应三元组推理规则之间的联系未必一目了然。
    回顾后果规则的陈述：

    triple t H1 Q1 ->
    H2 ==> H1 ->
    Q1 ===> Q2 ->
    triple t H2 Q2

    将 [triple t H Q] 替换为 [H ==> wp t Q]，可得如下陈述： *)

Lemma wp_conseq_trans : forall t H1 H2 Q1 Q2,
  H1 ==> wp t Q1 ->
  H2 ==> H1 ->
  Q1 ===> Q2 ->
  H2 ==> wp t Q2.

(** 若利用蕴含式的传递性消去 [H1] 和 [H2]，则恰好得到 [wp_conseq]，
    如下方证明脚本所示。 *)

Proof using.
  introv M WH WQ. xchange WH. xchange M. applys wp_conseq WQ.
Qed.

(* ----------------------------------------------------------------- *)
(** *** 提取规则 *)

(** 【提取规则|Extraction Rule】 [triple_hpure] 与 [triple_hexists] 在 [wp] 表述中
    没有专门的对应规则。实际上，在最弱前置条件风格的表述中，三元组的提取规则
    恰好对应蕴含式的提取规则。

    为理解这一点，考虑规则 [triple_hpure]。 *)

Parameter triple_hpure : forall t (P:Prop) H Q,
  (P -> triple t H Q) ->
  triple t (\[P] \* H) Q.

(** 将 [triple t H Q] 替换为 [H ==> wp t Q] 可得： *)

Lemma triple_hpure_with_wp : forall t H Q (P:Prop),
  (P -> (H ==> wp t Q)) ->
  (\[P] \* H) ==> wp t Q.

(** 该蕴含只是蕴含式左侧纯事实提取引理 [himpl_hstar_hpure_l] 的特例：

    (P -> (H ==> H')) ->
    (\[P] \* H) ==> H'.
*)

Proof using. introv M. applys himpl_hstar_hpure_l M. Qed.

(** 存在量词的提取规则同理。 *)

(* ----------------------------------------------------------------- *)
(** *** 分支框架规则 *)

(** 回顾【分支框架规则|Ramified Frame Rule】： *)

Parameter triple_ramified_frame : forall H1 Q1 t H Q,
  triple t H1 Q1 ->
  H ==> H1 \* (Q1 \--* Q) ->
  triple t H Q.

(** 最弱前置条件风格的分支框架规则名为 [wp_ramified]，其陈述简洁，
    并涵盖了分离逻辑的所有其他结构规则。它极为优雅的陈述如下。 *)

Lemma wp_ramified : forall t Q1 Q2,
  (wp t Q1) \* (Q1 \--* Q2) ==> (wp t Q2).
Proof using. intros. applys wp_conseq_frame. applys qwand_cancel. Qed.

(** [wp_ramified] 的如下重新表述在实际应用中更为便捷，因为它适用于任意形如
    [H ==> wp t Q] 的目标。 *)

Lemma wp_ramified_trans : forall t H Q1 Q2,
  H ==> (wp t Q1) \* (Q1 \--* Q2) ->
  H ==> (wp t Q2).
Proof using. introv M. xchange M. applys wp_ramified. Qed.

(** **** 练习： 3 stars，标准，特别有用 (wp_conseq_of_wp_ramified)

    证明 [wp_conseq] 可由 [wp_ramified] 推导得出。具体而言，仅使用 [wp_ramified]
    或 [wp_ramified_trans] 以及蕴含关系的性质来证明 [wp_conseq]。 *)

Lemma wp_conseq_of_wp_ramified : forall t Q1 Q2,
  Q1 ===> Q2 ->
  wp t Q1 ==> wp t Q2.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，特别有用 (wp_frame_of_wp_ramified)

    证明 [wp_frame] 可由 [wp_ramified] 推导得出。具体而言，仅使用 [wp_ramified]
    以及蕴含式的性质来证明 [wp_frame]。 *)

Lemma wp_frame_of_wp_ramified : forall t H Q,
  (wp t Q) \* H ==> wp t (Q \*+ H).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 最弱前置条件风格的项推理规则 *)

(* ----------------------------------------------------------------- *)
(** *** 值 *)

(** 回顾为值 [v] 建立三元组的规则 [triple_val]。 *)

Parameter triple_val : forall v H Q,
  H ==> Q v ->
  triple (trm_val v) H Q.

(** 若将该规则改写为 [wp] 风格，可得：

    H ==> Q v ->
    H ==> wp (trm_val v) Q.

    利用蕴含式的传递性消去 [H]，即可得到如下规则：若你拥有一块满足 [Q v]
    的状态，则你拥有一块从其出发求值 [v] 会产生 [Q] 的状态。 *)

Lemma wp_val : forall v Q,
  Q v ==> wp (trm_val v) Q.
Proof using. unfold wp. intros. intros h K. applys* eval_val. Qed.

(* ----------------------------------------------------------------- *)
(** *** 序列 *)

(** 回顾序列 [trm_seq t1 t2] 的推理规则。 *)

Parameter triple_seq : forall t1 t2 H Q H1,
  triple t1 H (fun _ => H1) ->
  triple t2 H1 Q ->
  triple (trm_seq t1 t2) H Q.

(** 将 [triple t H Q] 替换为 [H ==> wp t Q] 可得：

      H ==> (wp t1) (fun _ => H1) ->
      H1 ==> (wp t2) Q ->
      H ==> wp (trm_seq t1 t2) Q.

    该蕴含式对任意 [H] 和 [H1] 均成立。将其特化为 [H1 := (wp t2) Q] 与
    [H := (wp t1) (fun v => (wp t2) Q)]。

    由此得到如下规则：若你拥有一块状态，从其出发求值 [t1] 会产生一块状态，
    而从该状态出发求值 [t2] 又会产生后置条件 [Q]，则你拥有一块从其出发求值序列
    [t1;t2] 会产生 [Q] 的状态。 *)

Lemma wp_seq : forall t1 t2 Q,
  wp t1 (fun v => wp t2 Q) ==> wp (trm_seq t1 t2) Q.
Proof using. unfold wp. intros. intros h K. applys* eval_seq. Qed.

(* ----------------------------------------------------------------- *)
(** *** Let 绑定 *)

(** 回顾项 [trm_let x t1 t2] 的推理规则。 *)

Parameter triple_let : forall x t1 t2 Q1 H Q,
  triple t1 H Q1 ->
  (forall v1, triple (subst x v1 t2) (Q1 v1) Q) ->
  triple (trm_let x t1 t2) H Q.

(** [trm_let x t1 t2] 的规则与 [trm_seq] 极为相似，唯一区别在于用 [v] 替换
    [t2] 中的 [x]，其中 [v] 表示 [t1] 的求值结果。 *)

Lemma wp_let : forall x t1 t2 Q,
  wp t1 (fun v1 => wp (subst x v1 t2) Q) ==> wp (trm_let x t1 t2) Q.
Proof using. unfold wp. intros. intros h K. applys* eval_let. Qed.

(* ----------------------------------------------------------------- *)
(** *** 函数 *)

(** 回顾项 [trm_fun x t1] 的推理规则，该项求值为 [val_fun x t1]。 *)

Parameter triple_fun : forall x t1 H Q,
  H ==> Q (val_fun x t1) ->
  triple (trm_fun x t1) H Q.

(** 函数的规则与值的规则遵循完全相同的模式。 *)

Lemma wp_fun : forall x t Q,
  Q (val_fun x t) ==> wp (trm_fun x t) Q.
Proof using. unfold wp. intros. intros h K. applys* eval_fun. Qed.

(** 递归函数的求值也满足类似规则。 *)

Lemma wp_fix : forall f x t Q,
  Q (val_fix f x t) ==> wp (trm_fix f x t) Q.
Proof using. unfold wp. intros. intros h K. applys* eval_fix. Qed.

(* ----------------------------------------------------------------- *)
(** *** 条件语句 *)

(** 回顾项 [triple_if b t1 t2] 的推理规则。 *)

Parameter triple_if : forall b t1 t2 H Q,
  triple (if b then t1 else t2) H Q ->
  triple (trm_if (val_bool b) t1 t2) H Q.

(** 用 [wp] 蕴含式替换 [triple] 可得：

    H ==> wp (if b then t1 else t2) Q ->
    H ==> wp (trm_if (val_bool b) t1 t2) Q

    证明形如 [forall H, (H ==> H1) -> (H ==> H2)] 的命题的充要条件是
    [H1 ==> H2]。事实上，若将 [H] 实例化为 [H1]，则有 [(H1 ==> H1) -> (H1 ==> H2)]，
    从而推导出 [H1 ==> H2]。反之，若已知 [H1 ==> H2] 与 [H ==> H1]，则由传递性
    [himpl_trans] 可推导出 [H ==> H2]。

    因此，前述蕴含式可化简为：

    wp (if b then t1 else t2) Q ==> wp (trm_if (val_bool b) t1 t2) Q.

    这正是条件语句的 wp 风格推理规则。 *)

Lemma wp_if : forall b t1 t2 Q,
  wp (if b then t1 else t2) Q ==> wp (trm_if (val_bool b) t1 t2) Q.
Proof using. unfold wp. intros. intros h K. applys* eval_if. Qed.

(** 等价地，该规则也可以将条件语句写在 [wp t1 Q] 与 [wp t2 Q] 之外。 *)

(** **** 练习： 1 star，标准，可选 (wp_if')

    证明规则 [wp_if] 的替代陈述，可从 [wp_if] 推导，也可直接从 [eval_if] 证明。 *)

Lemma wp_if' : forall b t1 t2 Q,
  (if b then (wp t1 Q) else (wp t2 Q)) ==> wp (trm_if b t1 t2) Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 函数应用规则 *)

(** 回顾函数应用 [(val_fun x t1) v2] 的推理规则。 *)

Parameter triple_app_fun : forall x v1 v2 t1 H Q,
  v1 = val_fun x t1 ->
  triple (subst x v2 t1) H Q ->
  triple (trm_app v1 v2) H Q.

(** 对应的 [wp] 规则如下： *)

Lemma wp_app_fun : forall x v1 v2 t1 Q,
  v1 = val_fun x t1 ->
  wp (subst x v2 t1) Q ==> wp (trm_app v1 v2) Q.
Proof using. unfold wp. intros. intros h K. applys* eval_app_fun. Qed.

(** 递归函数的应用也满足类似规则。 *)

Lemma wp_app_fix : forall f x v1 v2 t1 Q,
  v1 = val_fix f x t1 ->
  wp (subst x v2 (subst f v1 t1)) Q ==> wp (trm_app v1 v2) Q.
Proof using. unfold wp. intros. intros h K. applys* eval_app_fix. Qed.

(* ################################################################# *)
(** * 更多细节 *)

(* ================================================================= *)
(** ** 组合结构规则 *)

(** 回顾 [triple] 的组合后果-框架规则。 *)

Parameter triple_conseq_frame : forall H2 H1 Q1 t H Q,
  triple t H1 Q1 ->
  H ==> H1 \* H2 ->
  Q1 \*+ H2 ===> Q ->
  triple t H Q.

(** 下面将 [triple t H Q] 替换为 [H ==> wp t Q]，用 [wp] 重新表述该规则。 *)

(** **** 练习： 2 stars，标准，特别有用 (wp_conseq_frame_trans)

    证明 [wp] 风格的组合结构规则。提示：利用 [wp_conseq_trans] 与 [wp_frame]。 *)

Lemma wp_conseq_frame_trans : forall t H H1 H2 Q1 Q,
  H1 ==> wp t Q1 ->
  H ==> H1 \* H2 ->
  Q1 \*+ H2 ===> Q ->
  H ==> wp t Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 实际上，[wp] 的组合结构规则可以表述得更加简洁。其含义如下：若你拥有一块
    从其出发执行 [t] 会产生（满足）[Q1]（的结果与状态）的状态，同时还拥有 [H]；
    此外，若你还能将 [Q1] 与 [H] 的组合替换为 [Q2]；则你拥有一块从其出发执行 [t]
    会产生 [Q2] 的状态。 *)

(** **** 练习： 2 stars，标准，特别有用 (wp_conseq_frame)

    证明 [wp] 风格组合结构规则的简洁版本。（有多种证明方法。） *)

Lemma wp_conseq_frame : forall t H Q1 Q2,
  Q1 \*+ H ===> Q2 ->
  (wp t Q1) \* H ==> (wp t Q2).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 下面用魔杖重新表述规则 [wp_conseq_frame]。前提 [Q1 \*+ H ===> Q2] 可改写为
    [H ==> (Q1 \--* Q2)]。在 [wp_conseq_frame] 的结论中将 [H] 替换为
    [Q1 \--* Q2]，即得到 [wp] 的分支框架规则：

    Lemma wp_ramified : forall t Q1 Q2,
      (wp t Q1) \* (Q1 \--* Q2) ==> (wp t Q2).

    这一解释展示了人们是如何构思出分支框架规则的陈述的。 *)

(* ################################################################# *)
(** * 选学内容 *)

(* ================================================================= *)
(** ** 从三元组推导最弱前置条件：第一条路径 *)

Module WpFromTriple.

(** 引理 [wp_equiv] 刻画了 [wp] 的特征性质，即 [(H ==> wp t Q) <-> (triple t H Q)]。
    谓词 [wp] 可以像 [triple] 那样通过 [eval] 定义。有趣的是，[wp] 也可以通过
    [triple] 定义。其思路是将 [wp t Q] 定义为谓词
    [\exists H, H \* \[triple t H Q]]；按字面理解，任何作为项 [t] 与后置条件 [Q]
    之三元组有效前置条件的堆谓词 [H]，均满足该谓词。 *)

Definition wp_1 (t:trm) (Q:val->hprop) : hprop :=
  \exists (H:hprop), H \* \[triple t H Q].

(** **** 练习： 3 stars，标准，特别有用 (wp_equiv_1)

    证明替代定义 [wp_1] 满足最弱前置条件的特征等价式。
    提示：使用后果规则与提取规则。 *)

Lemma wp_equiv_1 : forall t H Q,
  (H ==> wp_1 t Q) <-> (triple t H Q).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End WpFromTriple.

(* ================================================================= *)
(** ** 从三元组推导最弱前置条件：第二条路径 *)

Module WpFromTriple2.

(** 上述 [wp] 的具体定义是以分离逻辑【组合子|Combinator】表达的。与这种「高层」定义
    相对，还存在一种更「底层」的定义，直接表示为堆上的函数。在这一替代定义中，
    堆谓词 [wp t Q] 定义为对堆 [h] 成立的谓词，当且仅当从恰好为 [h] 的堆出发执行 [t]
    会产生后置条件 [Q]。后一陈述可形式化为 [triple t (fun h' => h' = h) Q]。
    因此 [wp] 的底层定义如下所示。 *)

Definition wp_2 (t:trm) (Q:val->hprop) : hprop :=
  fun (h:heap) => triple t (fun h' => (h' = h)) Q.

(** **** 练习： 4 stars，标准，可选 (wp_equiv_2)

    证明底层定义 [wp_2] 同样满足特征等价式 [H ==> wp Q <-> triple t H Q]。
    提示：利用在 [Triples] 一章作为习题建立的引理 [triple_named_heap]。 *)

Lemma wp_equiv_2 : forall t H Q,
  (H ==> wp_2 t Q) <-> (triple t H Q).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End WpFromTriple2.

(* ================================================================= *)
(** ** [wp] 的等价刻画 *)

(** 首先，我们确立等价式 [(triple t H Q) <-> (H ==> wp t Q)] 唯一确定了一个谓词
    [wp]。换言之，[wp] 的所有可能定义都彼此等价，因此我们采用哪种具体定义并无实质
    差别。具体而言，假设两个谓词 [wp1] 与 [wp2] 均满足特征等价式，我们证明二者相等。 *)

Lemma wp_unique : forall wp1 wp2,
  (forall t H Q, (triple t H Q) <-> (H ==> wp1 t Q)) ->
  (forall t H Q, (triple t H Q) <-> (H ==> wp2 t Q)) ->
  wp1 = wp2.
Proof using.
  introv M1 M2. applys fun_ext_2. intros t Q. applys himpl_antisym.
  { rewrite <- M2. rewrite M1. auto. }
  { rewrite <- M1. rewrite M2. auto. }
Qed.

(** 其次，我们确立「作为最弱前置条件」这一性质同样唯一刻画了 [wp] 的定义。
    该性质是两个事实的合取：[wp t Q] 必须是涉及 [t] 与 [Q] 的三元组的有效前置条件；
    且任何涉及 [t] 与 [Q] 的三元组的有效前置条件都必须蕴含 [wp t Q]。
    这两个事实分别对应 [wp_pre] 与 [wp_weakest]。 *)

(** **** 练习： 2 stars，标准，特别有用 (wp_equiv_iff_wp_pre_and_wp_weakest)

    证明性质 [wp_pre] 与 [wp_weakest] 的合取等价于性质 [wp_equiv]。 *)

Lemma wp_equiv_iff_wp_pre_and_wp_weakest : forall wp',
  (   (forall t Q, triple t (wp' t Q) Q) (* [wp_pre] *)
   /\ (forall t H Q, triple t H Q -> H ==> wp' t Q)) (* [wp_weakest] *)
  <->
  (forall t H Q, H ==> wp' t Q <-> triple t H Q). (* [wp_equiv] *)
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 德州三元组 *)

(** 本节展示如何借助最弱前置条件，以另一种风格表述规约三元组。这种风格在与 Iris 框架
    相关的部分文献中被称为「德州三元组」。其主要动机是略微简化策略 [xapp] 的实现，
    主要缺点则是有人认为它使规约的可读性略有下降。因此，Iris 框架的用户在发表论文时
    通常仍沿用标准三元组记法。尽管存在可读性问题，了解直接用 [wp] 陈述规约的可能性
    仍颇有益处，因为这一技巧在特定场景下可能大有用武之地。 *)

Module TexanTriples.

(* ----------------------------------------------------------------- *)
(** *** 1. 一个示例 *)

(** 考虑内存分配的规约三元组。 *)

Parameter triple_ref : forall v,
  triple (val_ref v)
    \[]
    (funloc p => p ~~> v).

(** 该规约可等价地重新表述为如下蕴含式。注意，我们特意在最前面保留了一个空堆谓词，
    以标明当原前置条件非空时它在该表述中所处的位置。 *)

Parameter wp_ref : forall Q v,
  \[] \* (\forall p, p ~~> v \-* Q (val_loc p)) ==> wp (val_ref v) Q.

(** 下文将描述从三元组形式转换为 [wp] 形式的一系列变换，并确立其逆向转换。
    随后，我们将把三元组到「德州三元组」（即基于 wp 的规约）的转换一般模式形式化。 *)

(** 将 [triple t H Q] 替换为 [H ==> wp t Q]，规约 [triple_ref] 可重新表述如下。 *)

Lemma wp_ref_0 : forall v,
  \[] ==> wp (val_ref v) (funloc p => p ~~> v).
Proof using. intros. rewrite wp_equiv. applys triple_ref. Qed.

(** 我们希望将右侧化为针对抽象后置条件 [Q] 的形式 [wp (val_ref v) Q]。
    为此，我们引入一个连接后置条件 [(funloc p => p ~~> v)] 与 [Q] 的魔杖，
    以重新表述上述陈述。 *)

Lemma wp_ref_1 : forall Q v,
  ((funloc p => p ~~> v) \--* Q) ==> wp (val_ref v) Q.
Proof using. intros. xchange (wp_ref_0 v). applys wp_ramified. Qed.

(** 展开后置条件魔杖的定义可使该陈述略微易读一些，这相当于对名为 [r] 的结果显式量化。 *)

Lemma wp_ref_2 : forall Q v,
  (\forall r,     (\exists p, \[r = val_loc p] \* p ~~> v) \-* Q r)
              ==> wp (val_ref v) Q.
Proof using. intros. applys himpl_trans wp_ref_1. xsimpl. Qed.

(** 有趣的是，等于 [val_loc p] 的变量 [r] 现在可以被替换消去，从而进一步提升可读性。
    由此我们得到「德州三元组风格」的 [val_ref] 规约。 *)

Lemma wp_ref_3 : forall Q v,
  (\forall p, (p ~~> v) \-* Q (val_loc p)) ==> wp (val_ref v) Q.
Proof using.
  intros. applys himpl_trans_r wp_ref_2. xsimpl. intros ? p ->.
  xchange (hforall_specialize p).
Qed.

(* ----------------------------------------------------------------- *)
(** *** 2. 一般模式 *)

(** 大多数规约三元组均可化为如下形式：
    [triple t H (fun r => exists x1 .. xN, \[r = v] \* H')]。在此规约中：

    - 值 [v] 可依赖于变量 [xi]，
    - 堆谓词 [H'] 可依赖于 [r] 与 [xi]，
    - 存在量化变量 [xi] 的个数可变，甚至可以为零，
    - 若无需关于 [r] 的纯事实，可省去等式 [\[r = v]]。

    形如 [triple t H (fun r => exists x1 xN, \[r = v] \* H'] 的规约三元组
    可重新表述为德州三元组：[(\forall x1 xN, H \-* Q v) ==> wp t Q]。

    下面我们针对规约仅含单个辅助变量 [x] 的具体情形，形式化这两种表述之间的等价性。
    下方陈述显式标明了 [v] 可依赖于 [x]，而 [H] 可依赖于 [r] 与 [x]。 *)

Lemma texan_triple_equiv : forall t H A (Hof:val->A->hprop) (vof:A->val),
      (triple t H (fun r => \exists x, \[r = vof x] \* Hof r x))
  <-> (forall Q, H \* (\forall x, Hof (vof x) x \-* Q (vof x)) ==> wp t Q).
Proof using.
  intros. rewrite <- wp_equiv. iff M.
  { intros Q. xchange M. applys wp_ramified_trans.
    xsimpl. intros r x ->.
    xchange (hforall_specialize x). }
  { applys himpl_trans_r M. xsimpl~. }
Qed.

(* ----------------------------------------------------------------- *)
(** *** 3. 更多示例 *)

Section WpSpecRef.

(** 下面展示 [ref]、[get] 与 [set] 的 wp 风格规约。 *)

Lemma wp_get : forall v p Q,
  (p ~~> v) \* (p ~~> v \-* Q v) ==> wp (val_get p) Q.
Proof using.
  intros. rewrite wp_equiv. applys triple_conseq_frame.
  { applys triple_get. } { applys himpl_refl. } { xsimpl. intros ? ->. auto. }
Qed.

Lemma wp_set : forall v w p Q,
  (p ~~> v) \* (\forall r, p ~~> w \-* Q r) ==> wp (val_set p w) Q.
Proof using.
  intros. rewrite wp_equiv. applys triple_conseq_frame.
  { applys triple_set. } { applys himpl_refl. }
  { intros r. xchange (hforall_specialize r). xsimpl. }
Qed.

Lemma wp_free : forall v p Q,
  (p ~~> v) \* (\forall r, Q r) ==> wp (val_free p) Q.
Proof using.
  intros. rewrite wp_equiv. applys triple_conseq_frame.
  { applys triple_free. } { applys himpl_refl. }
  { intros r. xchange (hforall_specialize r). }
Qed.

(** 或者，[set] 与 [free] 的规约也可以明确说明其输出值为单元值。 *)

Parameter triple_set' : forall w p v,
  triple (val_set p w)
    (p ~~> v)
    (fun r => \[r = val_unit] \* p ~~> w).

Lemma wp_set' : forall v w p Q,
  (p ~~> v) \* (p ~~> w \-* Q val_unit) ==> wp (val_set p w) Q.
Proof using.
  intros. rewrite wp_equiv. applys triple_conseq_frame.
  { applys triple_set'. }
  { applys himpl_refl. }
  { xsimpl. intros ? ->. auto. }
Qed.

Parameter triple_free' : forall p v,
  triple (val_free p)
    (p ~~> v)
    (fun r => \[r = val_unit]).

Lemma wp_free' : forall v w p Q,
  (p ~~> v) \* (Q val_unit) ==> wp (val_free p) Q.
Proof using.
  intros. rewrite wp_equiv. applys triple_conseq_frame.
  { applys triple_free'. }
  { applys himpl_refl. }
  { xsimpl. intros ? ->. auto. }
Qed.

End WpSpecRef.

(* ----------------------------------------------------------------- *)
(** *** 4. 习题 *)

(** 下面我们在另一个示例上练习使用德州三元组。
    回顾函数 [incr] 及其规约（来自 [Hprop.v]）。 *)

Parameter incr : val.

Parameter triple_incr : forall (p:loc) (n:int),
  triple (incr p)
    (p ~~> n)
    (fun v => \[v = val_unit] \* (p ~~> (n+1))).

(** **** 练习： 3 stars，高级，特别有用 (wp_incr)

    以引理 [wp_incr] 陈述 [incr] 的德州三元组，并从 [triple_incr] 证明该引理。 *)

(* 在这里填写 *)

(** [] *)

End TexanTriples.

(* ================================================================= *)
(** ** 历史注记 *)

(** 最弱前置条件的思想由 [Dijstra 1975] (in Bib.v) 在其开创性论文《Guarded Commands,
    Nondeterminacy and Formal Derivation of Programs》中提出。最弱前置条件提供了
    【Floyd-Hoare 逻辑|Floyd-Hoare Logic】的一种重新表述。众多实用验证工具均采用
    最弱前置条件，例如 ESC/Java、Why3、Boogie、Spec# 等。

    在证明辅助工具中的分离逻辑领域，自 2015 年起开发的 Iris 框架
    （https://iris-project.org/）广泛利用最弱前置条件来陈述推理规则。
    Iris 与 VST 的开发者均大力提倡该规则。分支框架规则于 2018 年被集成至 CFML 2.0 中。 *)

(* 2026-12-11 18:05 *)
