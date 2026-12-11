(** * Affine: 仿射分离逻辑 *)

Set Implicit Arguments.
From SLF Require Rules.
From SLF Require Export LibSepReference.

Implicit Types f : var.
Implicit Types b : bool.
Implicit Types v : val.
Implicit Types h : heap.
Implicit Types P : Prop.
Implicit Types H : hprop.
Implicit Types Q : val->hprop.

(* ################################################################# *)
(** * 第一遍 *)

(** 我们此前构建的【分离逻辑|Separation Logic】框架非常适用于支持【显式释放|Explicit
    Deallocation】的语言，但无法直接用于配备【垃圾回收器|Garbage Collector】的语言。
    正如 [Basic] 一章所指出的，我们的基础分离逻辑中没有规则允许从【前置条件|
    Precondition】或【后置条件|Postcondition】中丢弃一个【堆谓词|Heap Predicate】。
    从理论视角看，仅能从后置条件中丢弃谓词便已足够；然而从实践视角看，用户可能希望
    在前置条件中的谓词不再有用时就立即将其丢弃，从而使【证明义务|Proof Obligation】
    更加清晰。

    本章将介绍如何泛化分离逻辑框架，以支持一条「【丢弃规则|Discard Rule】」，供我们
    调用以从前置条件或后置条件中丢弃堆谓词。

    扩展了丢弃规则的框架对应于一种「【仿射逻辑|Affine Logic】」，其中堆谓词可以自由
    丢弃；与之相对的是「【线性逻辑|Linear Logic】」，其中堆谓词不可随意丢弃。正如
    我们将要论证的，让一个【程序逻辑|Program Logic】同时容纳「仿射」谓词与「线性」
    谓词会非常有意义。我们将说明如何精细地控制哪些堆谓词可以自由丢弃。

    例如，即使在具备垃圾回收器的编程语言中，确保每个打开的文件句柄最终都会被关闭，
    或每个获取的锁最终都会被释放，也仍然很有用。文件句柄与锁正是可以在分离逻辑中
    描述、但不应允许自由丢弃的【资源|Resource】示例。

    对于受垃圾回收管理的数据，另一种可行方案是要求程序员插入定义为空操作的「释放」
    操作，以显式标出内存单元可以且应当被丢弃的位置。然而，这种方式在释放递归数据
    结构时十分繁琐。例如，为了释放一个可变列表，程序员需要遍历整个列表，逐个释放
    其中的单元。相比之下，在程序逻辑中引入「丢弃规则」后，用户无需任何形式的遍历，
    即可一次性丢弃整个列表的【表示谓词|Representation Predicate】。 *)

(** 本章结构如下：

    - 首先，回顾说明在带垃圾回收的语言中缺乏丢弃规则之局限性的示例；
    - 其次，给出「丢弃规则」的若干种形式；
    - 第三，展示如何精化分离逻辑三元组的定义，使特定类别的堆谓词满足丢弃规则。 *)

(* ================================================================= *)
(** ** 丢弃规则的动机 *)

Module MotivatingExample.
Export DemoPrograms.

(** 回顾 [Basic] 一章中的函数 [succ_using_incr_attempt] 示例。该函数分配一个
    内容为 [n] 的引用，随后递增该引用，最后返回其内容，即 [n+1]。让我们重新审视这一
    示例，这次旨在为其确立一个不会泄漏残留引用单元的后置条件。 *)

Definition succ_using_incr :=
  <{ fun 'n =>
       let 'p = ref 'n in
       incr 'p;
       ! 'p }>.

(** 在目前构建的框架中，由于代码不包含释放操作，描述该函数所分配引用单元的堆谓词
    无法被丢弃。因此，我们不得不在后置条件中用堆谓词描述这一残留引用，例如
    [\exists p, p ~~> (n+1)]，或 [\exists p m, p ~~> m]。 *)

Lemma triple_succ_using_incr : forall (n:int),
  triple (succ_using_incr n)
    \[]
    (fun r => \[r = n+1] \* \exists p, (p ~~> (n+1))).
Proof using.
  xwp. xapp. intros p. xapp. xapp. xsimpl. auto.
Qed.

(** 若我们尝试证明一条不提及该残留引用的【规约|Specification】，则会卡在形如
    [p ~~> (n+1) ==> \[]] 的证明义务上。 *)

Lemma triple_succ_using_incr' : forall (n:int),
  triple (succ_using_incr n)
    \[]
    (fun r => \[r = n+1]).
Proof using.
  xwp. xapp. intros p. xapp. xapp. xsimpl. { auto. } (* 卡在这里 *)
Abort.

(** 接下来，我们将用一条「丢弃规则」扩展我们的分离逻辑，从而能够证明上述关于
    [succ_using_incr] 的规约。 *)

End MotivatingExample.

(* ================================================================= *)
(** ** 丢弃规则的陈述 *)

(** 「丢弃规则」有多种陈述方式。我们先看两种变体：一种用于从后置条件中丢弃堆谓词
    [H']，另一种用于从前置条件中丢弃堆谓词 [H']。

    第一条规则名为 [triple_hany_post]，断言可以从后置条件中丢弃任意堆谓词 [H']，
    将后置条件从 [Q \*+ H'] 化简为 [Q]。 *)

Parameter triple_hany_post : forall t H H' Q,
  triple t H (Q \*+ H') ->
  triple t H Q.

(** 下面展示如何利用规则 [triple_hany_post]，从提及残留后置条件的规约推导出动机示例
    所期望的规约。 *)

Module MotivatingExampleSolved.
Export MotivatingExample.

Lemma triple_succ_using_incr' : forall (n:int),
  triple (succ_using_incr n)
    \[]
    (fun r => \[r = n+1]).
Proof using.
  intros. applys triple_hany_post. applys triple_succ_using_incr.
Qed.

End MotivatingExampleSolved.

(** 一条对称的规则名为 [triple_hany_pre]，断言可以从前置条件中丢弃任意堆谓词 [H']，
    将前置条件从 [H \* H'] 化简为 [H]。 *)

Parameter triple_hany_pre : forall t H H' Q,
  triple t H Q ->
  triple t (H \* H') Q.

(** 观察这两条规则的区别。在 [triple_hany_post] 中，被丢弃的谓词 [H'] 出现在前提里，
    反映了我们在【项|Term】 [t] 求值之后才将其丢弃。

    相反，在 [triple_hany_pre] 中，被丢弃的谓词 [H'] 出现在结论里，反映了我们在项 [t]
    求值之前就将其丢弃。 *)

(** 规则 [triple_hany_pre] 与 [triple_hany_post] 可以相互推导。正如后文将确立的，
    只需简单应用【框架规则|Frame Rule】，即可由 [triple_hany_post] 推导出
    [triple_hany_pre]。反之，[triple_hany_post] 也可由 [triple_hany_pre] 推导得出，
    不过证明略微复杂一些。该证明见「可选材料」一节中的引理
    [triple_hgc_post_from_hgc_pre]。 *)

(* ================================================================= *)
(** ** 可回收谓词的细粒度控制 *)

(* ----------------------------------------------------------------- *)
(** *** [heap_affine] 与 [haffine] 的公理化 *)

(** 正如引言所建议的，将丢弃规则限制为仅能丢弃特定类型的堆谓词、而非任意堆谓词，
    往往很有用。

    其思路在于限制丢弃规则，使得只有满足名为 [haffine] 的谓词的堆谓词才可以被丢弃。

    因此，两条丢弃规则都应带有一条额外前提：要丢弃堆谓词 [H']，命题 [haffine H']
    必须成立。 *)

Module Preview.

Parameter haffine : hprop -> Prop.

Parameter triple_haffine_post : forall t H H' Q,
  haffine H' ->
  triple t H (Q \*+ H') ->
  triple t H Q.

Parameter triple_haffine_pre : forall t H H' Q,
  haffine H' ->
  triple t H Q ->
  triple t (H \* H') Q.

End Preview.

(** 谓词 [haffine H] 基于更底层的谓词 [heap_affine] 定义。命题 [heap_affine h]
    断言【堆|Heap】片 [h] 可以自由丢弃，即它在程序逻辑中不必再被追踪。至于某个堆或
    堆谓词应当是仿射的还是非仿射的，需视具体情况而定，取决于程序逻辑设计者的意图。
    目前，我们先将谓词 [heap_affine] 保持抽象，留待后续自定义。 *)

Parameter heap_affine : heap -> Prop.

(** 我们对 [heap_affine] 唯一需要作出的假设是：它对空堆成立，且在【不交并|Disjoint
    Union】操作下保持不变。 *)

Parameter heap_affine_empty :
  heap_affine Fmap.empty.

Parameter heap_affine_union : forall h1 h2,
  heap_affine h1 ->
  heap_affine h2 ->
  Fmap.disjoint h1 h2 ->
  heap_affine (Fmap.union h1 h2).

(** 稍后我们将展示两种极端的【实例化|Instantiation】：一种得到所有谓词均为仿射的逻辑
    （即可自由丢弃），另一种得到所有谓词均为线性的逻辑（即均不可自由丢弃，与我们
    此前的设定相同）。 *)

(* ----------------------------------------------------------------- *)
(** *** [heap_affine] 的定义与性质 *)

(** 谓词 [haffine H] 刻画了「【仿射堆谓词|Affine Heap Predicate】」这一概念。

    一个堆谓词是仿射的，当且仅当它只对仿射堆成立。 *)

Definition haffine (H:hprop) : Prop :=
  forall h, H h -> heap_affine h.

(** 谓词 [haffine] 自然地分配到分离逻辑的各个算子上，即仿射堆谓词的组合仍然产生仿射
    堆谓词。具体而言：

    - 描述空堆的 [\[]] 与 [\[P]] 总是可以丢弃；
    - 若 [H1] 与 [H2] 均可丢弃，则 [H1 \* H2] 可以丢弃；
    - 若至少存在一个 [x] 使 [H] 可丢弃，则 [\forall x, H] 可以丢弃；
    - 若对每个 [x]，[H] 均可丢弃，则 [\exists x, H] 可以丢弃。

    【全称量词|Universal Quantifier】的处理可以解释如下。考虑一个满足
    [\forall (x:A), H] 的堆 [h]，再考虑类型 [A] 的某个特定值 [v]。堆 [h] 同样满足
    [[x:=v]H]。因此，若堆谓词 [[x:=v]H] 可以丢弃，则更强的谓词 [\forall (x:A), H]
    也可以丢弃。

    【存在量词|Existential Quantifier】则可以解释如下。考虑一个满足
    [\exists (x:A), H] 的堆 [h]。我们知道存在类型 [A] 的某个值 [v] 使 [h] 满足
    [[x:=v]H]，但我们对这个值 [v] 一无所知。因此，要丢弃 [\exists (x:A), H]，我们
    需要知道对每一个可能的 [v]，[[x:=v]H] 都可以丢弃。 *)

Lemma haffine_hempty :
  haffine \[].
Proof using.
  introv K. lets E: hempty_inv K. subst. applys heap_affine_empty.
Qed.

Lemma haffine_hpure : forall P,
  haffine \[P].
Proof using.
  intros. intros h K. lets (HP&M): hpure_inv K.
  subst. applys heap_affine_empty.
Qed.

Lemma haffine_hstar : forall H1 H2,
  haffine H1 ->
  haffine H2 ->
  haffine (H1 \* H2).
Proof using.
  introv M1 M2 K. lets (h1&h2&K1&K2&D&U): hstar_inv K.
  subst. applys* heap_affine_union.
Qed.

Lemma haffine_hexists : forall A (J:A->hprop),
  (forall x, haffine (J x)) ->
  haffine (\exists x, (J x)).
Proof using. introv F1 (x&Hx). applys* F1. Qed.

Lemma haffine_hforall' : forall A (J:A->hprop),
  (exists x, haffine (J x)) ->
  haffine (\forall x, (J x)).
Proof using.
  introv (x&Hx) M. lets N: hforall_inv M. applys* Hx.
Qed.

(** 规则 [haffine_hforall'] 要求用户提供证据，证明至少存在一个类型为 [A] 的值 [x] 使
    [haffine (J x)] 为真。在实践中，用户通常不愿去证明某个特定值 [x] 的性质，而更
    乐意证明对任意 [x] 而言 [J x] 都是仿射的。对应的陈述如下所示，其中附加了假设
    [Inhab A]，断言类型 [A] 是【非空的|Inhabited】。实践中 [\forall] 量词总是作用在
    非空类型上，因此这是一个无伤大雅的限制。 *)

Lemma haffine_hforall : forall A `{Inhab A} (J:A->hprop),
  (forall x, haffine (J x)) ->
  haffine (\forall x, (J x)).
Proof using.
  introv IA M. applys haffine_hforall'. exists (arbitrary (A:=A)). applys M.
Qed.

(** 关于 [haffine] 的另一条有用事实是：要证明 [haffine (\[P] \* H)]，只需在 [P] 为真
    的假设下证明 [haffine H]。形式化表述如下： *)

Lemma haffine_hstar_hpure_l : forall P H,
  (P -> haffine H) ->
  haffine (\[P] \* H).
Proof using. introv M. intros h K. rewrite hstar_hpure_l in K. applys* M. Qed.

(* ================================================================= *)
(** ** 仿射顶堆谓词：[\GC] *)

(* ----------------------------------------------------------------- *)
(** *** 仿射顶谓词的定义 *)

(** 接下来我们引入一个新的堆谓词，称为「【仿射顶|Affine Top】」，用于非常方便地描述
    「丢弃某个堆谓词的可能性」。我们借助该谓词以更简洁、更易用的方式重新表述丢弃
    规则。该谓词写作 [\GC]，在形式化中命名为 [hgc]。谓词 [\GC] 对任意仿射堆成立。

    [\GC] 之所以称为「仿射顶」，是因为它精化了一个名为「顶」（写作 [\Top]）的表示
    谓词。谓词 [\Top] 对任意堆都成立，它可以定义为 [fun (h:heap) => True]，或等价地
    定义为 [\exists (H:hprop), H]。[\Top] 的特征性质是【蕴含式|Entailment】
    [forall H, (H ==> \Top)]。

    仿射顶谓词 [\GC] 可以定义为 [exists H, \[haffine H] \* H]。正如后文将证明的，
    它也可以等价地定义为 [fun h => heap_affine h]。我们更偏爱前一种定义，因为用
    [xsimpl] 【策略|Tactic】操纵它更加容易。 *)

Definition hgc : hprop :=
  \exists H, \[haffine H] \* H.

Declare Scope hgc_scope.
Open Scope hgc_scope.

Notation "\GC" := (hgc) : hgc_scope.

(** 下面的引入引理断言：当 [h] 满足 [heap_affine] 时，[\GC h] 成立。 *)

(** **** 练习： 2 stars，标准，特别有用 (triple_frame)

    证明仿射顶堆谓词对任意仿射堆成立。 *)

Lemma hgc_intro : forall h,
  heap_affine h ->
  \GC h.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 消去引理断言其逆命题。 *)

(** **** 练习： 2 stars，标准，可选 (hgc_inv)

    证明以 [heap_affine] 表述的 [\GC] 消去引理。 *)

Lemma hgc_inv : forall h,
  \GC h ->
  heap_affine h.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 引入规则与消去规则合在一起，说明 [hgc] 本可以等价地定义为 [heap_affine]。 *)

Lemma hgc_eq_heap_affine :
  hgc = heap_affine.
Proof using.
  intros. applys himpl_antisym.
  { intros h M. applys* hgc_inv. }
  { intros h M. applys* hgc_intro. }
Qed.

(* ----------------------------------------------------------------- *)
(** *** 仿射顶谓词的性质 *)

(** [\GC] 有一条在【可靠性|Soundness】证明中十分有用的基本性质：两个 [\GC] 的合取
    可以合并为单个 [\GC]。 *)

Lemma hstar_hgc_hgc :
  (\GC \* \GC) = \GC.
Proof using.
  unfold hgc. applys himpl_antisym.
  { xpull. intros H1 K1 H2 K2. xsimpl (H1 \* H2). applys* haffine_hstar. }
  { xpull. intros H K. xsimpl H \[]. auto. applys haffine_hempty. }
Qed.

(** 另一条有用性质是，堆谓词 [\GC] 本身满足 [haffine]。 *)

Lemma haffine_hgc :
  haffine \GC.
Proof using.
  applys haffine_hexists. intros H. applys haffine_hstar_hpure_l. auto.
Qed.

(** 利用 [\GC] 来「吸收」仿射堆谓词的过程由下述引理刻画：每当堆谓词 [H] 为仿射时，
    [H] 蕴含 [\GC]。 *)

Lemma himpl_hgc_r : forall H,
  haffine H ->
  H ==> \GC.
Proof using. introv M. intros h K. applys hgc_intro. applys M K. Qed.

(** 特别地，空堆谓词 [\[]] 蕴含 [\GC]，因为空堆谓词是仿射的（引理 [haffine_hempty]）。 *)

Lemma hempty_himpl_hgc :
  \[] ==> \GC.
Proof using. applys himpl_hgc_r. applys haffine_hempty. Qed.

(** **** 练习： 3 stars，标准，特别有用 (himpl_hgc_absorb)

    证明对任意满足 [haffine] 的 [H]，[\GC * H] 蕴含 [\GC]。 *)

Lemma himpl_hgc_absorb_r : forall H,
  haffine H ->
  \GC \* H ==> \GC.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 借助谓词 [\GC]，我们可以将受限的丢弃规则 [triple_haffine_post] 重新表述如下。 *)

Parameter triple_hgc_post : forall t H Q,
  triple t H (Q \*+ \GC) ->
  triple t H Q.

(** 该规则比 [triple_haffine_post] 更为简洁。此外，此前用 [H'] 描述的待丢弃堆片不再
    需要在应用规则时预先给出，而是可以在后续推理中，通过利用 [himpl_hgc_r] 证明形如
    [H' ==> \GC] 的蕴含式来确定。 *)

(* ================================================================= *)
(** ** [heap_affine] 的实例化示例 *)

(* ----------------------------------------------------------------- *)
(** *** 完全仿射逻辑的 [heap_affine] 实例化 *)

Module FullyAffineLogic.

(** 为了建立一种完全仿射逻辑，我们考虑一种对任意堆都成立的 [heap_affine] 定义。 *)

Parameter heap_affine_def : forall h,
  heap_affine h = True.

(** 很容易验证 [heap_affine] 满足空堆与堆并集所需的分配性质。 *)

Lemma heap_affine_empty :
  heap_affine Fmap.empty.
Proof using. rewrite* heap_affine_def. Qed.

Lemma heap_affine_union : forall h1 h2,
  heap_affine h1 ->
  heap_affine h2 ->
  Fmap.disjoint h1 h2 ->
  heap_affine (Fmap.union h1 h2).
Proof using. intros. rewrite* heap_affine_def. Qed.

(** 在该实例化下，[haffine] 对任意堆谓词成立。 *)

Lemma haffine_equiv : forall H,
  (haffine H) <-> True.
Proof using.
  intros. iff M.
  { auto. }
  { unfold haffine. intros. rewrite* heap_affine_def. }
Qed.

(** 此外，仿射顶谓词 [\GC] 等价于顶谓词 [htop]，后者定义为 [fun h => True]，或等价地
    定义为 [\exists H, H]。 *)

Definition htop : hprop :=
  \exists H, H.

Lemma hgc_eq_htop : hgc = htop.
Proof using.
  unfold hgc, htop. applys himpl_antisym.
  { xsimpl. }
  { xsimpl. intros. rewrite* haffine_equiv. }
Qed.

End FullyAffineLogic.

(* ----------------------------------------------------------------- *)
(** *** 完全线性逻辑的 [heap_affine] 实例化 *)

Module FullyLinearLogic.

(** 为了建立一种完全线性逻辑，我们考虑一种仅对空堆成立的 [heap_affine] 定义。 *)

Parameter heap_affine_def : forall h,
  heap_affine h = (h = Fmap.empty).

(** 同样，不难验证 [heap_affine] 满足所需的分配性质。 *)

Lemma heap_affine_empty :
  heap_affine Fmap.empty.
Proof using. rewrite* heap_affine_def. Qed.

Lemma heap_affine_union : forall h1 h2,
  heap_affine h1 ->
  heap_affine h2 ->
  Fmap.disjoint h1 h2 ->
  heap_affine (Fmap.union h1 h2).
Proof using.
  introv K1 K2 D. rewrite heap_affine_def in *.
  subst. rewrite* Fmap.union_empty_r.
Qed.

(** 在该实例化下，谓词 [haffine H] 等价于 [H ==> \[]]，即它刻画了仅对空堆成立的
    堆谓词。 *)

Lemma haffine_equiv : forall H,
  haffine H <-> (H ==> \[]).
Proof using.
  intros. unfold haffine. iff M.
  { intros h K. specializes M K. rewrite heap_affine_def in M.
    subst. applys hempty_intro. }
  { intros h K. specializes M K. rewrite heap_affine_def.
    applys hempty_inv M. }
Qed.

(** 此外，仿射顶谓词 [\GC] 等价于空堆谓词 [hempty]。 *)

Lemma hgc_eq_hempty : hgc = hempty.
Proof using.
  unfold hgc. applys himpl_antisym.
  { xpull. introv N. rewrite* haffine_equiv in N. }
  { xsimpl \[]. applys haffine_hempty. }
Qed.

End FullyLinearLogic.

(* ================================================================= *)
(** ** 部分仿射分离逻辑的定义 *)

(* ----------------------------------------------------------------- *)
(** *** 精化后的三元组定义 *)

Module NewTriples.

(** 现在我们说明如何精化分离逻辑三元组的概念，以容纳丢弃规则。回顾此前刻画线性逻辑的
    三元组定义：

    Definition triple (t:trm) (H:hprop) (Q:val->hprop) : Prop :=
      forall s, H s -> eval s t Q.

    新的丢弃规则 [triple_htop_post] 断言后置条件可以用 [\GC] 谓词自由扩展。为了支持
    这条规则，只需修改 [triple] 的定义，在底层【霍尔三元组|Hoare Triple】的后置条件中
    加入 [\GC] 谓词，如下所示。 *)

Definition triple (t:trm) (H:hprop) (Q:val->hprop) : Prop :=
  forall s, H s -> eval s t (Q \*+ \GC).

(** 接下来，对于使用 [\GC] 更新后的 [triple] 定义，我们将确立：

    - 分离逻辑所有既有的推理规则仍然可靠；
    - 新的丢弃规则 [triple_htop_post]、[triple_haffine_hpost] 与
      [triple_haffine_hpre] 均可证明。 *)

(* ----------------------------------------------------------------- *)
(** *** 既有规则的可靠性 *)

(** 让我们更新分离逻辑规则的可靠性证明，以适应 [triple] 定义中新加入的 [\GC]。所有
    规则都使用与之前完全相同的证明脚本即可得证，只是 [xsimpl] 可能会做一些额外工作，
    以消去蕴含式两侧出现的 [\GC]。 *)

Lemma triple_conseq : forall t H' Q' H Q,
  triple t H' Q' ->
  H ==> H' ->
  Q' ===> Q ->
  triple t H Q.
Proof using.
  unfolds triple. introv M MH MQ HF. applys* eval_conseq. xsimpl*.
Qed.

Lemma triple_frame : forall t H Q H',
  triple t H Q ->
  triple t (H \* H') (Q \*+ H').
Proof using.
  introv M HF. lets (h1&h2&M1&M2&MD&MU): hstar_inv (rm HF).
  subst. specializes M M1. applys eval_conseq.
  { applys eval_frame M MD. } { xsimpl. intros h' ->. applys M2. }
Qed.

Lemma triple_hpure : forall t (P:Prop) H Q,
  (P -> triple t H Q) ->
  triple t (\[P] \* H) Q.
Proof using.
  introv M. intros h (h1&h2&M1&M2&D&U). destruct M1 as (M1&HP).
  lets E: hempty_inv HP. subst. rewrite Fmap.union_empty_l. applys~ M.
Qed.

Lemma triple_hexists : forall t (A:Type) (J:A->hprop) Q,
  (forall (x:A), triple t (J x) Q) ->
  triple t (hexists J) Q.
Proof using. introv M (x&K). applys M K. Qed.

(** 我们还需要更新针对项的推理规则。这里给出一个代表性示例：顺序执行的证明规则。 *)

Lemma triple_seq : forall t1 t2 H Q H1,
  triple t1 H (fun v => H1) ->
  triple t2 H1 Q ->
  triple (trm_seq t1 t2) H Q.
Proof using.
(** 证明结构与 [Rules] 一章中的引理 [triple_seq] 相同。 *)
  unfold triple. introv M1 M2. intros s Hs. applys eval_seq.
  { applys M1 Hs. }
  { simpl. intros v1 s2 Hs2. lets (h1&h2&N1&N2&D&->): hstar_inv (rm Hs2).
    applys eval_conseq. { applys eval_frame D. applys* M2. }
(** 主要区别在于需要调用引理 [hstar_hgc_hgc]，将源自 [t1] 的残留部分与源自 [t2] 的
    [\GC] 合并为单个 [\GC]。 *)
    asserts R: ((= h2) ==> \GC). { intros ? ->. auto. } xchange (rm R).
    xchange hstar_hgc_hgc. xsimpl. }
Qed.

(* ----------------------------------------------------------------- *)
(** *** 丢弃规则的可靠性 *)

(** 首先我们确立丢弃规则 [triple_htop_post] 的可靠性。 *)

(** **** 练习： 3 stars，标准，特别有用 (triple_hgc_post)

    针对在后置条件中包含 [\GC] 的精化 [triple] 定义，证明 [triple_hgc_post]。
    提示：借助 [xchange] 与 [xsimpl] 策略，利用 [hstar_hgc_hgc]。 *)

Lemma triple_hgc_post : forall t H Q,
  triple t H (Q \*+ \GC) ->
  triple t H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准，特别有用 (triple_haffine_post)

    证明 [triple_haffine_post] 可由 [triple_hgc_post] 推导得出。提示：使用断言
    [H' ==> \GC] 的性质 [himpl_hgc_r]。 *)

Lemma triple_haffine_post : forall t H H' Q,
  haffine H' ->
  triple t H (Q \*+ H') ->
  triple t H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准，可选 (triple_hgc_post_from_triple_haffine_post)

    反之，证明 [triple_hgc_post] 可由 [triple_haffine_post] 推导得出。 *)

Lemma triple_hgc_post_from_triple_haffine_post : forall t H Q,
  triple t H (Q \*+ \GC) ->
  triple t H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准，可选 (triple_haffine_pre)

    证明 [triple_haffine_pre] 可由 [triple_hgc_post] 推导得出。提示：利用框架规则，
    并直接使用 [triple_hgc_post] 或调用其推论 [triple_haffine_post]。 *)

Lemma triple_haffine_pre : forall t H H' Q,
  haffine H' ->
  triple t H Q ->
  triple t (H \* H') Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 组合结构规则 *)

(** **** 练习： 2 stars，标准，可选 (triple_conseq_frame_hgc)

    证明组合【结构规则|Structural Rules】 [triple_conseq_frame_hgc]，它用丢弃规则扩展了
    [triple_conseq_frame]，将 [Q1 \*+ H2 ===> Q] 替换为 [Q1 \*+ H2 ===> Q \*+ \GC]。 *)

Lemma triple_conseq_frame_hgc : forall H2 H1 Q1 t H Q,
  triple t H1 Q1 ->
  H ==> H1 \* H2 ->
  Q1 \*+ H2 ===> Q \*+ \GC ->
  triple t H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 1 star，标准，可选 (triple_ramified_frame_hgc)

    证明下面这条包含丢弃规则的【分支框架规则|Ramified Frame Rule】泛化版本。
    提示：参考 [Wand] 一章中 [triple_ramified_frame] 的证明。 *)

Lemma triple_ramified_frame_hgc : forall H1 Q1 t H Q,
  triple t H1 Q1 ->
  H ==> H1 \* (Q1 \--* (Q \*+ \GC)) ->
  triple t H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ################################################################# *)
(** * 更多细节 *)

(* ================================================================= *)
(** ** 最弱前置条件风格的丢弃规则 *)

(* ----------------------------------------------------------------- *)
(** *** 部分仿射分离逻辑的最弱前置条件定义 *)

(** 在 [WPsem] 一章中，我们将 [wp t Q s] 定义为 [eval s t Q]。为了适应仿射堆，
    我们将其精化为 [eval s t (Q \*+ \GC)]。 *)

Definition wp (t:trm) (Q:val->hprop) : hprop :=
  fun s => eval s t (Q \*+ \GC).

(** 相对于扩展了 [\GC] 的 [wp] 定义与扩展了 [\GC] 的 [triple] 定义，[wp] 的特征等价性
    依然成立。 *)

Lemma wp_equiv : forall t H Q,
  (H ==> wp t Q) <-> (triple t H Q).
Proof using. iff M; introv Hs; applys M Hs. Qed.

(** 结构推理规则同样依然成立。 *)

Lemma wp_conseq : forall t Q1 Q2,
  Q1 ===> Q2 ->
  wp t Q1 ==> wp t Q2.
Proof using.
  unfold wp. introv M. intros s Hs. applys* eval_conseq. xsimpl*.
Qed.

Lemma wp_frame : forall t H Q,
  (wp t Q) \* H ==> wp t (Q \*+ H).
Proof using.
  intros. unfold wp. intros h HF.
  lets (h1&h2&M1&M2&MD&MU): hstar_inv (rm HF).
  subst. applys eval_conseq.
  { applys eval_frame M1 MD. }
  { xsimpl. intros h' ->. applys M2. }
Qed.

(** 在【最弱前置条件|Weakest Precondition】风格下，丢弃规则 [triple_hgc_post] 转化为
    蕴含式 [wp t (Q \*+ \GC) ==> wp t Q]。 *)

(** **** 练习： 1 star，标准，可选 (wp_hgc_post) *)
Lemma wp_hgc_post : forall t Q,
  wp t (Q \*+ \GC) ==> wp t Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 规则 [triple_hgc_pre] 的 wp 风格表述由下面的引理 [wp_haffine_pre] 刻画。 *)

(** **** 练习： 3 stars，标准，可选 (wp_haffine_pre)

    证明 [wp_haffine_pre]。提示：一种方式是使用 [eval_conseq]、[wp_frame] 以及
    [himpl_hgc_r] 与 [hstar_hgc_hgc]；另一种方式是精化 [wp_frame] 的证明。 *)

Lemma wp_haffine_pre : forall t H Q,
  haffine H ->
  (wp t Q) \* H ==> wp t Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** wp 风格分支框架规则的修订版包含了一个额外的 [\GC] 谓词。这条规则一次性刻画了分离
    逻辑的所有结构性质，包括丢弃规则。 *)

(** **** 练习： 3 stars，标准，可选 (wp_haffine_pre)

    证明支持 [\GC] 的 [wp_ramified]。 *)

Lemma wp_ramified : forall Q1 Q2 t,
  (wp t Q1) \* (Q1 \--* (Q2 \*+ \GC)) ==> (wp t Q2).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 在证明中运用丢弃规则 *)

(** 在实际的验证证明中，有两种有用的方式可以丢弃不再需要的堆谓词：

    - 调用 [triple_haffine_pre] 从当前状态（即前置条件）中移除特定谓词；或
    - 调用 [triple_htop_post] 在当前后置条件中加入一个 [\GC]，从而允许在最终用于
      证明终态满足后置条件的蕴含式中，移除任何可能残留的谓词。

    及早从当前状态移除谓词从来都不是必需的：人们总是可以采取惰性方式，将丢弃规则的
    应用推迟到推理的最后一步。

    要求用户在开始证明一个函数之初就预见到函数体最后一行需要丢弃堆谓词，未免过于
    繁琐。为了减轻用户的负担，只需在每个函数证明的最第一步系统地应用规则
    [triple_htop_post]。其效果是在函数的后置条件中扩展一个 [\GC] 谓词，用来吸收
    函数体证明末尾可能残留的任何垃圾。若没有此类垃圾，[xsimpl] 策略会自动消去这个
    [\GC] 谓词。

    我们将规则 [triple_htop_post] 集成到通过计算【特征公式|Characteristic Formula】
    来建立验证证明的策略 [xwp] 中，从而实现上述概略。为此，我们泛化 [xwp] 所应用的
    引理 [xwp_lemma]，其原始陈述如下。 *)

Parameter xwp_lemma : forall v1 v2 x t1 H Q,
  v1 = val_fun x t1 ->
  H ==> wpgen ((x,v2)::nil) t1 Q ->
  triple (trm_app v1 v2) H Q.

(** 其泛化形式将后置条件从 [Q] 扩展为 [Q \*+ \GC]，如下所示。 *)

Lemma xwp_lemma' : forall v1 v2 x t1 H Q,
  v1 = val_fun x t1 ->
  H ==> wpgen ((x,v2)::nil) t1 (Q \*+ \GC) ->
  triple (trm_app v1 v2) H Q.
Proof using. introv E M. applys triple_hgc_post. applys* xwp_lemma. Qed.

(** 我们更新策略 [xwp]，使其使用引理 [xwp_lemma'] 而非 [xwp_lemma]。 *)

Tactic Notation "xwp" :=
  intros; applys xwp_lemma';
  [ reflexivity | simpl; unfold wpgen_var; simpl ].

(* ----------------------------------------------------------------- *)
(** *** 仿射分离逻辑中的证明示例 *)

(** 使用更新后的 [xwp]，让我们在一个可以丢弃任意谓词的完全仿射逻辑中，重新审视动机
    示例 [succ_using_incr] 的证明。 *)

Module MotivatingExampleWithUpdatedXwp.
Export MotivatingExample.

(** 假定处于完全仿射逻辑中。 *)

Parameter haffine_hany : forall (H:hprop),
  haffine H.

(** 观察下方证明中，调用 [xwp] 在后置条件中引入的 [\GC]。 *)

Lemma triple_succ_using_incr : forall (n:int),
  triple (succ_using_incr n)
    \[]
    (fun r => \[r = n+1]).
Proof using.
  xwp. xapp. intros r. xapp. xapp. xsimpl. { auto. }
  (* 只需将残留引用吸收进 [\GC] 谓词中 *)
  applys himpl_hgc_r. applys haffine_hany.
Qed.

(** 稍后我们将展示如何自动化上述证明最后一行的工作，即配置 [xsimpl] 使其自动解决形如
    [H ==> \GC] 的目标。 *)

End MotivatingExampleWithUpdatedXwp.

(* ================================================================= *)
(** ** [mkstruct] 的修订定义 *)

(** 回顾 [mkstruct] 的定义，它是实现 [wpgen] 与 x 系列策略的关键：

    Definition mkstruct (F:formula) : formula :=
      fun Q => \exists Q', (F Q') \* (Q' \--* Q).

    这一定义可以进一步泛化，不仅处理后果规则与框架规则，也处理丢弃规则。为此，我们
    在 [mkstruct] 中扩展一个额外的 [\GC]，如下所示。 *)

Definition mkstruct (F:formula) : formula :=
  fun Q => \exists Q', F Q' \* (Q' \--* (Q \*+ \GC)).

(** 下面证明这一修订后的 [mkstruct] 定义确实满足 [wp] 风格的丢弃规则，其陈述形式与
    [wp_hgc_post] 类似。 *)

Lemma mkstruct_hgc : forall Q F,
  mkstruct F (Q \*+ \GC) ==> mkstruct F Q.
Proof using.
  intros. unfold mkstruct. set (X := hgc) at 3. replace X with (\GC \* \GC).
  { xsimpl. } { subst X. apply hstar_hgc_hgc. }
Qed.

(** 此外，我们来证明修订后的 [mkstruct] 定义依然满足原先所需的四条性质：擦除、后果、
    框架与单调性。 *)

Lemma mkstruct_erase : forall F Q,
  F Q ==> mkstruct F Q.
Proof using.
  intros. unfold mkstruct. xsimpl Q. apply himpl_hgc_r. apply haffine_hempty.
Qed.

Lemma mkstruct_conseq : forall F Q1 Q2,
  Q1 ===> Q2 ->
  mkstruct F Q1 ==> mkstruct F Q2.
Proof using.
  introv WQ. unfold mkstruct. xpull. intros Q'. xsimpl Q'. xchange WQ.
Qed.

Lemma mkstruct_frame : forall F H Q,
  (mkstruct F Q) \* H ==> mkstruct F (Q \*+ H).
Proof using.
  intros. unfold mkstruct. xpull. intros Q'. xsimpl Q'.
Qed.

Lemma mkstruct_monotone : forall F1 F2 Q,
  (forall Q, F1 Q ==> F2 Q) ->
  mkstruct F1 Q ==> mkstruct F2 Q.
Proof using.
  introv WF. unfolds mkstruct. xpull. intros Q'. xchange WF. xsimpl Q'.
Qed.

(** **** 练习： 2 stars，标准，可选 (mkstruct_haffine_post)

    证明适用于 [mkstruct] 的 [triple_haffine_post] 改写版本，用于丢弃后置条件中的
    仿射部分。 *)

Lemma mkstruct_haffine_post : forall H Q F,
  haffine H ->
  mkstruct F (Q \*+ H) ==> mkstruct F Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，可选 (mkstruct_haffine_pre)

    证明适用于 [mkstruct] 的 [triple_haffine_pre] 改写版本，用于丢弃前置条件中的
    仿射部分。 *)

Lemma mkstruct_haffine_pre : forall H Q F,
  haffine H ->
  (mkstruct F Q) \* H ==> mkstruct F Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End NewTriples.

(* ================================================================= *)
(** ** 策略 [xaffine] 与 [xsimpl] 在 [\GC] 上的行为 *)

Module Xaffine.

(** 策略 [xaffine] 作用于形如 [haffine H] 的目标。它利用与 [haffine] 相关的所有
    分配规则来化简目标，最终调用 [eauto with haffine]，从而可以借助当前分离逻辑配置
    下针对 [haffine] 定义的特定知识。 *)

Create HintDb haffine.

Tactic Notation "xaffine" :=
  repeat match goal with |- haffine ?H =>
    match H with
    | (hempty) => apply haffine_hempty
    | (hpure _) => apply haffine_hpure
    | (hstar _ _) => apply haffine_hstar
    | (hexists _) => apply haffine_hexists
    | (hforall _) => apply haffine_hforall
    | (hgc) => apply haffine_hgc
    | _ => eauto with haffine
    end
  end.

Lemma xaffine_demo : forall H1 H2 H3,
  haffine H1 ->
  haffine H3 ->
  haffine (H1 \* H2 \* H3).
Proof using. introv K1 KJ. xaffine. (* 剩余 [haffine H2] *) Abort.

End Xaffine.

Module XsimplExtended.
Import LibSepReference.

(** 策略 [xsimpl] 经过扩展，支持借助引理 [himpl_hgc_r] 将形如 [H ==> \GC] 的目标
    化简为 [haffine H]。例如，[xsimpl] 可将目标 [H1 \* H2 ==> H2 \* \GC] 直接化简为
    [haffine H1]。 *)

Lemma xsimpl_xgc_demo : forall H1 H2,
  H1 \* H2 ==> H2 \* \GC.
Proof using. intros. xsimpl. (* 剩余 [haffine H1] *) Abort.

(** 此外，[xsimpl] 还会调用策略 [xaffine] 来化简形如 [haffine H] 的附加条件。例如，
    [xsimpl] 可以直接证明以下引理。 *)

Lemma xsimpl_xaffine_demo : forall H1 H2,
  haffine H1 ->
  H1 \* H2 ==> H2 \* \GC.
Proof using. introv K1. xsimpl. Qed.

End XsimplExtended.

(* ================================================================= *)
(** ** 应用丢弃规则的策略 *)

Module XGC.
Import LibSepReference.

(** 本节介绍丢弃策略 [xgc]、[xc_keep] 与 [xgc_post]。它们的实现依赖于 [mkstruct] 的
    丢弃性质，重述如下。 *)

Parameter mkstruct_hgc : forall Q F,
  mkstruct F (Q \*+ \GC) ==> mkstruct F Q.

(** 在使用 [wpgen] 生成的公式进行证明的过程中，策略 [xgc H1] 从前置条件（即当前状态）
    中移除 [H1]。更确切地说，[xgc H1] 从当前前置条件 [H] 中移除 [H1]，它借助
    [xsimpl] 化简蕴含式 [H ==> H1 \* H2] 并推导出 [H2]，后者描述从 [H] 中移除 [H1]
    后剩余的部分。 *)

Lemma xgc_lemma: forall H1 H2 H F Q,
  H ==> H1 \* H2 ->
  haffine H1 ->
  H2 ==> mkstruct F Q ->
  H ==> mkstruct F Q.
Proof using.
  introv WH K M. xchange WH. xchange M.
  applys himpl_trans mkstruct_frame.
  applys himpl_trans_r mkstruct_hgc.
  applys mkstruct_conseq. xsimpl.
Qed.

Tactic Notation "xgc" constr(H) :=
  eapply (@xgc_lemma H); [ xsimpl | xaffine | ].

Lemma xgc_demo : forall H1 H2 H3 F Q,
  haffine H2 ->
  (H1 \* H2 \* H3) ==> mkstruct F Q.
Proof using. introv K2. xgc H2. (* 清除 [H2] *) Abort.

(** 策略 [xgc_keep H] 是 [xgc] 的变体，用于从前置条件中丢弃除 [H] 以外的所有部分。

    该策略的实现复用了同一个引理 [xgc_lemma]，只是传入 [H2] 而非 [H1]。 *)

Tactic Notation "xgc_keep" constr(H) :=
  eapply (@xgc_lemma _ H); [ xsimpl | xaffine | ].

Lemma xgc_keep_demo : forall H1 H2 H3 F Q,
  haffine H1 ->
  haffine H3 ->
  (H1 \* H2 \* H3) ==> mkstruct F Q.
Proof using. introv K1 K3. xgc_keep H2. Abort.

(** 策略 [xgc_post] 只是向后置条件扩展一个 [\GC]，以便在后续的最终蕴含式中丢弃
    堆谓词。 *)

Lemma xgc_post_lemma : forall H Q F,
  H ==> mkstruct F (Q \*+ \GC) ->
  H ==> mkstruct F Q.
Proof using. introv M. xchange M. applys mkstruct_hgc. Qed.

Tactic Notation "xgc_post" :=
  apply xgc_post_lemma.

(** 下面的示例展示了 [xgc_post] 策略的用法。 *)

Lemma xgc_keep_demo : forall H1 H2 H3 F Q,
  haffine H1 ->
  haffine H3 ->
  H1 ==> mkstruct F (Q \*+ H2 \*+ H3) ->
  H1 ==> mkstruct F Q.
Proof using.
  introv K1 K3 M.
  xgc_post. (* 向后置条件 [Q] 添加 [\GC] *)
  xchange M. applys mkstruct_conseq.
  xsimpl.
Qed.

End XGC.

(* ################################################################# *)
(** * 可选材料 *)

(* ================================================================= *)
(** ** [haffine] 在量词上分配的另一种表述 *)

Module HaffineQuantifiers.

(** 回顾引理 [haffine_hexists] 与 [haffine_hforall]：

    Lemma haffine_hexists : forall A (J:A->hprop),
      (forall x, haffine (J x)) ->
      haffine (\exists x, (J x)).
    Lemma haffine_hforall : forall A `{Inhab A} (J:A->hprop),
      (forall x, haffine (J x)) ->
      haffine (\forall x, (J x)).

    它们可以以更简洁的方式重新表述，如下所示。 *)

(** 首先，为了更顺畅地处理在量词上的分配，我们将「仿射性」的概念推广到后置条件。
    谓词 [haffine_post J] 断言对任意 [x]，[haffine] 对 [J x] 成立。 *)

Definition haffine_post (A:Type) (J:A->hprop) : Prop :=
  forall x, haffine (J x).

(** 于是这两条规则可重新表述如下。 *)

Lemma haffine_hexists : forall A (J:A->hprop),
  haffine_post J ->
  haffine (hexists J).
Proof using. introv F1 (x&Hx). applys* F1. Qed.

Lemma haffine_hforall : forall A `{Inhab A} (J:A->hprop),
  haffine_post J ->
  haffine (hforall J).
Proof using.
  introv IA F1 Hx. lets N: hforall_inv Hx. applys* F1 (arbitrary (A:=A)).
Qed.

End HaffineQuantifiers.

(* ================================================================= *)
(** ** 由规则 GC-Pre 推导规则 GC-Post *)

Module FromPreToPostGC.
Import Rules ProofsSameSemantics.

(** 前面我们通过简单应用框架规则，证明了 [triple_hgc_pre] 可由 [triple_hgc_post]
    推导得出。我们也曾提到，反之规则 [triple_hgc_post] 亦可由 [triple_hgc_pre] 推导
    得出，只是证明略为复杂。下面给出这一证明。具体而言，假定 [triple_hgc_pre] 成立，
    我们来证明 [triple_hgc_post]。 *)

Parameter triple_hgc_pre : forall t H Q,
  triple t H Q ->
  triple t (H \* \GC) Q.

Parameter triple_hgc_post : forall t H Q,
  triple t H (Q \*+ \GC) ->
  triple t H Q.

(** 证明的核心思路在于，项 [t] 与 [let x = t in x] 具有相同的行为。回顾 [Rules]
    一章中确立 [t] 与 [let x = t in x] 等价性的引理 [eta_same_triples]。 *)

Parameter eta_same_triples : forall (t:trm) (x:var) H Q,
   triple t H Q <-> triple (trm_let x t x) H Q.

(** 若我们手头只有用于从前置条件丢弃谓词的规则，而需要从 [t] 的后置条件中丢弃谓词，
    则可以将 [t] 替换为 [let x = t in x]，并在求值 [t] 之后、返回变量 [x] 之前应用
    丢弃规则。 *)

Lemma triple_hgc_post_from_hgc_pre : forall t H Q,
  triple t H (Q \*+ \GC) ->
  triple t H Q.
Proof using.
  introv M. rewrite (eta_same_triples t "x"). applys triple_let.
  { applys M. }
  { intros v. simpl. applys triple_hgc_pre. applys triple_val. auto. }
Qed.

End FromPreToPostGC.

(* ================================================================= *)
(** ** 历史注记 *)

(** 分离逻辑的开创性工作关注的是针对带显式释放的编程语言的线性逻辑。较近期面向配备
    垃圾回收器的 ML 风格语言的分离逻辑研究则采用仿射逻辑。例如，Iris 框架的最初版本
    提供了一种仿射蕴含式，使得 [H ==> \[]] 恒为真。Iris 的后续工作则提供了编码机制，
    以支持线性资源，即不可随意丢弃的资源。

    本章给出了一种配备可自定义谓词 [haffine] 的分离逻辑表述，用于控制哪些资源应当
    按仿射方式处理、哪些应当按线性方式处理。这种直接控制线性性的方式是在 CFML 的
    语境下提出的，见 [Guéneau, Jourdan, Charguéraud, and Pottier 2019] (in Bib.v)。 *)

(* 2026-12-11 18:05 *)
