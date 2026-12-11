(** * Rules: 项构造的推理规则 *)

Set Implicit Arguments.

From SLF Require Export LibSepReference.
From SLF Require Basic.

Implicit Types n : int.
Implicit Types t : trm.
Implicit Types r v : val.
Implicit Types p : loc.
Implicit Types H : hprop.
Implicit Types Q : val->hprop.

(* ################################################################# *)
(** * 第一遍 *)

(** 本章确立【分离逻辑|Separation Logic】中剩余的推理规则：针对各类语言构造的推理规则，
    以及针对【原始操作|Primitive Operations】的推理规则。所有这些推理规则均使用谓词
    [triple] 表达，并基于上一章（[Triples]）中由谓词 [eval] 刻画的形式化语义
    加以证明。在阅读本章的过程中，请时刻牢记 [triple] 的定义：

    Definition triple (t:trm) (H:hprop) (Q:val->hprop) : Prop :=
      forall s, H s -> eval s t Q.

    确立推理规则之后，我们将展示一个具体程序的证明示例。与前两章使用高层的「x-策略」
    不同，本示例直接使用这些推理规则进行证明。该示例揭示了 x-策略背后所采用的证明模式，
    同时也说明了为何需要引入 x-策略来避免繁琐、重复的证明模式。 *)

(* ================================================================= *)
(** ** 项构造子的推理规则 *)

(* ----------------------------------------------------------------- *)
(** *** 序列 *)

(** 分离逻辑中关于序列 [t1;t2] 的推理规则与【霍尔逻辑|Hoare Logic】中的基本相同。
    在下面展示的规则中，下划线符号表明 [t1] 产生的输出值与语义无关，正如规则
    [eval_seq] 所刻画的那样。

      {H} t1 {fun _ => H1}     {H1} t2 {Q}
      ------------------------------------
              {H} (t1;t2) {Q}

    上述规则对应的 Rocq 陈述如下： *)

Lemma triple_seq : forall t1 t2 H Q H1,
  triple t1 H (fun _ => H1) ->
  triple t2 H1 Q ->
  triple (trm_seq t1 t2) H Q.

(** **** 练习： 2 stars，标准，特别有用 (triple_seq)

    通过展开 [triple] 并使用 [eval_seq] 来证明 [triple_seq]。 *)

Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ----------------------------------------------------------------- *)
(** *** Let-绑定 *)

(** 接下来，我们介绍 let-绑定的推理规则。这里同样没有分离逻辑特有的内容：
    该规则与霍尔逻辑中的完全一致。关于 [let]-绑定 [let x = t1 in t2] 的规则，
    非形式化地可以表述如下：

      {H} t1 {Q1}     (forall x, {Q1 x} t2 {Q})
      -----------------------------------------
            {H} (let x = t1 in t2) {Q}

   然而，这种表述混淆了 [let x = t1 in t2] 中表示程序变量的 [x] 与表示全称量化
   Rocq 值的 [x]。正确的陈述涉及将变量 [x] 替换为由 [forall (v:val)] 量化的值。

      {H} t1 {Q1}     (forall v, {Q1 v} (subst x v t2) {Q})
      -----------------------------------------------------
                {H} (let x = t1 in t2) {Q}

   因此，对应的 Rocq 陈述如下。 *)

Lemma triple_let : forall x t1 t2 Q1 H Q,
  triple t1 H Q1 ->
  (forall v1, triple (subst x v1 t2) (Q1 v1) Q) ->
  triple (trm_let x t1 t2) H Q.
Proof using. introv M1 M2 Hs. applys* eval_let. Qed.

(** 在实际进行证明时，应用规则 [triple_let] 会产生形如
    [forall v1, triple (subst "a" v1 rest_of_the_program) (post1 v1) post2]
    的第二个子目标，其中 "a" 表示原始源代码中由 let-绑定所绑定的程序变量名。
    此时，用户通常会输入 [intros a]，以源代码中相同的名称引入 Rocq 变量 [v1]。
    该操作会产生 [triple (subst "a" a rest_of_the_program) (post1 a) post2]。
    接着，用户可以调用 [simpl]，将所有出现的程序变量 ["a"] 实际替换为类型为 [val]
    的 Rocq 变量 [a]。这样便得到
    [triple rest_of_the_program_updated (post1 a) post2]，其中
    [rest_of_the_program_updated] 引用了 Rocq 变量 [a]。后文 [triple_incr]
    的证明将具体展示这一过程。 *)

(* ----------------------------------------------------------------- *)
(** *** 条件语句 *)

(** 条件语句的规则同样与霍尔逻辑中的完全相同。

      b = true -> {H} t1 {Q}     b = false -> {H} t2 {Q}
      --------------------------------------------------
               {H} (if b then t1 in t2) {Q}

  对应的 Rocq 陈述为： *)

Lemma triple_if_case : forall b t1 t2 H Q,
  (b = true -> triple t1 H Q) ->
  (b = false -> triple t2 H Q) ->
  triple (trm_if (val_bool b) t1 t2) H Q.

(** **** 练习： 2 stars，标准，特别有用 (triple_if_case)

    通过展开 [triple] 并使用 [eval_if] 来证明 [triple_if_case]。提示：使用策略
    [case_if] 进行分类讨论。 *)

Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 正如在 [eval_if] 中那样，可以使用 Rocq 的条件构造将 if-语句规则的两个前提
    合并为一个。 *)

Lemma triple_if : forall (b:bool) t1 t2 H Q,
  triple (if b then t1 else t2) H Q ->
  triple (trm_if b t1 t2) H Q.
Proof using. introv M Hs. applys* eval_if. Qed.

(* ----------------------------------------------------------------- *)
(** *** 值 *)

(** 规约值 [v] 行为的三元组可以写成一个空前置条件的三元组，其后置条件断言在空堆中
    结果值 [r] 等于 [v]。形式化地表述如下：

     ----------------------------
      {\[]} v {fun r => \[r = v]}

    但在实践中，使用结论形如 [{H} v {Q}]（针对任意前置条件 [H] 与后置条件 [Q]）的
    判断会更为方便。

      H ==> Q v
      ---------
      {H} v {Q}

    因此，关于值的规则其 Rocq 陈述如下。 *)

Lemma triple_val : forall v H Q,
  H ==> Q v ->
  triple (trm_val v) H Q.
Proof using. introv M Hs. applys* eval_val. Qed.

(** 乍看之下，[triple_val] 为何等价于「极简」规则 [{\[]} v {fun r => \[r = v]}]
    可能并不明显。让我们来证明这一等价性。 *)

(** **** 练习： 1 star，标准，特别有用 (triple_val_minimal)

    证明值的第一条规则可由 [triple_val] 导出。提示：使用策略 [xsimpl] 完成证明。 *)

Lemma triple_val_minimal : forall v,
  triple (trm_val v) \[] (fun r => \[r = v]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，特别有用 (triple_val')

    更有意思的是，证明 [triple_val] 可由 [triple_val_minimal] 导出。具体而言，
    你的目标是在不展开 [triple] 定义的前提下证明 [triple_val']。请使用
    [triple_conseq_frame]、[triple_val_minimal] 和 [xsimpl]。 *)

Lemma triple_val' : forall v H Q,
  H ==> Q v ->
  triple (trm_val v) H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 4 stars，高级，特别有用 (triple_let_val)

    考虑形如 [let x = v1 in t2] 的项，即 let-绑定的实参已经是一个值。请陈述并证明
    一条形如下式的推理规则：

      Lemma triple_let_val : forall x v1 t2 H Q,
        ... ->
        triple (trm_let x v1 t2) H Q.
*)

(* 在这里填写 *)

(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 函数定义 *)

(** 回顾上一章中 [val_fun x t1] 与 [trm_fun x t1] 的区别：前者表示一个闭值，后者则
    对应一个可能包含自由变量的项。当程序求值到达某个 [trm_fun] 时，其所有自由变量
    都应已被值替换。此时，规则 [eval_fun] 将 [trm_fun] 归约为 [val_fun]。

    我们需要在程序逻辑中建立一条规则来模拟从 [trm_fun] 到 [val_fun] 的这一转换。
    与陈述值推理规则的两种方式类似，我们也有两种方式来陈述该规则。第一种方式是考虑
    带空前置条件的规则：

     ------------------------------------------------------
      {\[]} (trm_fun x t1) {fun r => \[r = val_fun x t1]}

  第二种方式产生的规则更为实用，其结论形如 [{H} (trm_fun x t1) {Q}]，其中 [H] 和
  [Q] 不受限制。由此得到的规则 [triple_fun] 在结构上与 [triple_val] 相似。 *)

Lemma triple_fun : forall x t1 H Q,
  H ==> Q (val_fun x t1) ->
  triple (trm_fun x t1) H Q.
Proof using. introv M Hs. applys* eval_fun. Qed.

(** 这条关于函数的推理规则可推广至递归函数。描述递归函数的项写作 [trm_fix f x t1]，
    对应的值则写作 [val_fix f x t1]。 *)

Lemma triple_fix : forall f x t1 H Q,
  H ==> Q (val_fix f x t1) ->
  triple (trm_fix f x t1) H Q.
Proof using. introv M Hs. applys* eval_fix. Qed.

(* ----------------------------------------------------------------- *)
(** *** 函数调用 *)

(** 最后但同样重要的是，我们需要一条用于推理函数应用的规则。考虑应用 [trm_app v1 v2]，
    假定 [v1] 为函数，即形如 [val_fun x t1]。那么根据 beta 归约规则，
    [trm_app v1 v2] 的语义与 [subst x v2 t1] 相同。因此，推理规则如下：

     v1 = val_fun x t1     {H} (subst x v2 t1) {Q}
     ---------------------------------------------
      {H} (trm_app v1 v2) {Q}

   注意，该推理规则要求 [v1] 为已知值。具体而言，[v1] 不能是程序变量或未指定的程序值。
   更准确地说：

   - 若 [v1] 在原始源代码中是程序变量（即 [trm_var]），则当推理到达该函数调用时，
     该程序变量应当已被替换为 Rocq 值或类型为 [val] 的变量。否则，该变量将对应一个
     悬垂自由变量。
   - 若 [v1] 是类型为 [val] 的 Rocq 变量，但没有形如 [v1 = val_fun x t1] 的假设，
     那么我们很可能已经在之前的推理中为函数 [v1] 确立了规约引理。此时通常无法应用
     上述规则，而应当应用 [v1] 的规约引理；该引理的结论应形如
     [{..} (trm_app v1 ..) {..}]，恰好与当前的证明义务匹配。

   让我们回到关心为具体函数（其代码已知）确立三元组的情形。上述推理规则在 Rocq 中
   转译如下。 *)

Lemma triple_app_fun : forall x v1 v2 t1 H Q,
  v1 = val_fun x t1 ->
  triple (subst x v2 t1) H Q ->
  triple (trm_app v1 v2) H Q.
Proof using. introv E M Hs. applys* eval_app_fun. Qed.

(** 对应递归函数 beta 归约的推理规则涉及【两次】替换：先对函数的递归出现进行替换，
    再对调用传入的实参进行替换。 *)

Lemma triple_app_fix : forall v1 v2 f x t1 H Q,
  v1 = val_fix f x t1 ->
  triple (subst x v2 (subst f v1 t1)) H Q ->
  triple (trm_app v1 v2) H Q.
Proof using. introv E M Hs. applys* eval_app_fix. Qed.

(** 至此，项构造的推理规则介绍完毕。在着手验证实际程序之前，还需要给出原始操作的规约。
    我们先介绍算术操作，随后讨论操纵堆的操作。 *)

(* ================================================================= *)
(** ** 原始算术操作 *)

(* ----------------------------------------------------------------- *)
(** *** 加法 *)

(** 考虑形如 [val_add n1 n2] 的项；若展开隐式类型转换 [val_int]，它其实是
    [trm_app (trm_app (trm_val val_add) (val_int n1)) (val_int n2)] 的简写。

    加法操作可以在空状态中执行。它不修改状态，并返回值 [val_int (n1+n2)]。
    回顾以【全大步|Omni-Big-Step】风格表述的求值规则。 *)

Parameter eval_add : forall s n1 n2 Q,
  Q (val_int (n1 + n2)) s ->
  eval s (val_add (val_int n1) (val_int n2)) Q.

(** 在下面的规约中，前置条件写作 [\[]]，后置条件绑定类型为 [val] 的返回值 [r]，
    并规约其等于 [val_int (n1+n2)]。 *)

Lemma triple_add : forall n1 n2,
  triple (val_add n1 n2)
    \[]
    (fun r => \[r = val_int (n1 + n2)]).
Proof using.
  introv Hs. applys* eval_add. lets ->: hempty_inv Hs.
  applys hpure_intro. auto.
Qed.

(** 从技术上讲，对于加法这样的简单函数，我们可以像 [triple_val] 那样，使用形如
    [H ==> Q v] 的蕴含式来陈述规约，如下所示。 *)

Lemma triple_add' : forall H Q n1 n2,
  H ==> Q (val_int (n1 + n2)) ->
  triple (val_add n1 n2) H Q.
Proof using.
  introv M. applys triple_conseq_frame.
  { applys triple_add. }
  { xsimpl. }
  { xpull. intros ? ->. auto. }
Qed.

(** 然而，这种模式无法很好地推广到具有非空前置条件的复杂函数。因此，在规约函数时，
    我们按照惯例遵循「【极小足迹规约|Minimal Footprint Specification】」的模式，
    即函数的前置条件仅覆盖该函数需要访问的内存部分。例如：

    - [add] 操作不访问内存状态，因此其前置条件应规约为 [\[]]；
    - 对引用的 [get] 操作恰好访问一个内存单元，因此其前置条件应规约为 [p ~~> v]；
    - [mlist_length] 操作遍历一条可变链表，因此其前置条件应规约为 [MList p L]。

    在少数情况下，为避免复杂性，函数的前置条件可能是过度近似的。例如，一个返回位置
    [p] 处可变链表中值 [v] 首次出现索引的函数，其前置条件通常会规约为描述整条链表的
    [MList p L]，而非仅描述到达含值 [v] 单元的最小前缀。 *)

(* ----------------------------------------------------------------- *)
(** *** 除法 *)

(** 除法操作 [val_div n1 n2] 的规约与之类似，但额外要求实参 [n2] 非零。这一要求
    [n2 <> 0] 同时出现在求值规则和推理规则中。 *)

Parameter eval_div : forall s n1 n2 Q,
  n2 <> 0 ->
  Q (val_int (Z.quot n1 n2)) s ->
  eval s (val_div (val_int n1) (val_int n2)) Q.

Lemma triple_div : forall n1 n2,
  n2 <> 0 ->
  triple (val_div n1 n2)
    \[]
    (fun r => \[r = val_int (Z.quot n1 n2)]).
Proof using.
  introv Hn2 Hs. applys* eval_div. lets ->: hempty_inv Hs.
  applys hpure_intro. auto.
Qed.

(* ----------------------------------------------------------------- *)
(** *** 随机数生成 *)

(** [val_rand n] 的求值尤为有趣，因为它涉及【非确定性|Nondeterminism】。假定 [n > 0]，
    输出值可以是 [0 <= n1 < n] 范围内的任意整数 [n1]。陈述 [eval s (val_rand n) Q]
    应当刻画这一事实：对于任意可能的输出整数 [n1]，[Q s n1] 都成立。该条件由
    [forall n1, 0 <= n1 < n -> Q n1 s] 刻画。 *)

Parameter eval_rand : forall s n Q,
  n > 0 ->
  (forall n1, 0 <= n1 < n -> Q n1 s) ->
  eval s (val_rand (val_int n)) Q.

(** [val_rand n] 的三元组后置条件断言输出值 [r] 对应 [0 <= n1 < n] 范围内的某个
    整数 [n1]。 *)

(** **** 练习： 2 stars，标准，特别有用 (triple_rand)

    证明调用随机数生成器的推理规则。 *)

Lemma triple_rand : forall n,
  n > 0 ->
  triple (val_rand n)
    \[]
    (fun r => \[exists n1, r = val_int n1 /\ 0 <= n1 < n]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 原始堆操纵操作 *)

(** 为 [ref]、[get]、[set] 和 [free] 操作确立三元组需要针对若干原始堆谓词的定义
    进行推理。此类推理借助 [Hprop] 一章引入的引入引理与消去引理完成。例如，
    [hsingle_intro] 证明 [(p ~~> v) (Fmap.single p v)]。此外，确立
    [(\[P] \* H) h = (P /\ H h)] 的引理 [hstar_hpure_l] 也将被广泛使用。 *)

(* ----------------------------------------------------------------- *)
(** *** 分配 *)

(** 回顾 [val_ref v] 会分配一个内容为 [v] 的内存单元。调用 [val_ref v] 不依赖于
    状态的当前内容；该操作在某个新位置 [p] 处扩展状态，添加一个新分配的单元并将其内容
    设为 [v]。这个新单元由堆谓词 [p ~~> v] 描述。[val_ref v] 的求值产生值
    [val_loc p]。因此，若 [r] 表示结果值，则对某个 [p] 有 [r = val_loc p]。在下面的
    对应规约中，请注意位置 [p] 如何在后置条件中被存在量化。 *)

Lemma triple_ref : forall v,
  triple (val_ref v)
    \[]
    (fun r => \exists p, \[r = val_loc p] \* p ~~> v).
Proof using.
  intros. intros s1 K. applys eval_ref. intros p D.
  lets ->: hempty_inv K. rewrite Fmap.update_empty.
  applys hexists_intro p. rewrite hstar_hpure_l. split*.
  applys hsingle_intro.
Qed.

(** 将记法 [funloc p => H] 用作
    [fun (r:val) => \exists (p:loc), \[r = val_loc p] \* H] 的简写，[val_ref]
    的规约会更加简洁。 *)

Lemma triple_ref' : forall v,
  triple (val_ref v)
    \[]
    (funloc p => p ~~> v).
Proof using. apply triple_ref. Qed.

(* ----------------------------------------------------------------- *)
(** *** 释放 *)

(** 回顾 [val_free] 表示释放给定地址处内存单元的操作。形如 [val_free p] 的调用在由
    [p ~~> v] 描述的状态下可以安全执行。该操作留下一个空状态，并断言名为 [r] 的返回值
    等于单元值。 *)

(** **** 练习： 2 stars，标准，特别有用 (triple_free')

    证明释放单个内存单元的推理规则。提示：使用 [Fmap.indom_single] 和
    [Fmap.remove_single]。 *)

Lemma triple_free' : forall p v,
  triple (val_free (val_loc p))
    (p ~~> v)
    (fun r => \[r = val_unit]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 在实践中，信息 [r = val_unit] 通常没有用处。因此，我们用空后置条件来陈述
    [triple_free]。 *)

Lemma triple_free : forall p v,
  triple (val_free (val_loc p))
    (p ~~> v)
    (fun _ => \[]).
Proof using. intros. applys triple_conseq triple_free'; xsimpl*. Qed.

(* ----------------------------------------------------------------- *)
(** *** 读取 *)

(** 回顾 [val_get] 表示读取内存单元的操作。形如 [val_get v'] 的调用在如下条件下安全
    执行：其实参 [v'] 为某个位置 [p] 对应的 [val_loc p]，且状态在位置 [p] 处包含一个
    存储着内容 [v] 的内存单元。这样的状态记作 [p ~~> v]。读取操作返回满足 [r = v] 的
    值 [r]，且内存状态保持不变。因此，[val_get] 的规约表述如下。 *)

Lemma triple_get : forall v p,
  triple (val_get p)
    (p ~~> v)
    (fun r => \[r = v] \* (p ~~> v)).
Proof using.
  intros. intros s K. lets ->: hsingle_inv K. applys eval_get.
  { applys* Fmap.indom_single. }
  { rewrite hstar_hpure_l. split*. rewrite* Fmap.read_single. }
Qed.

(* ----------------------------------------------------------------- *)
(** *** 写入 *)

(** 回顾 [val_set] 表示写入内存单元的操作。若 [v'] 形如某个位置 [p] 对应的
    [val_loc p]，则形如 [val_set v' w] 的调用在状态 [p ~~> v] 中可以安全执行。
    写入操作将该状态更新为 [p ~~> w]，并返回可以忽略的单元值。因此，[val_set] 的规约
    如下。 *)

(** **** 练习： 2 stars，标准，特别有用 (triple_set)

    证明写入操作的推理规则。提示：使用 [Fmap.update_single]。 *)

Lemma triple_set : forall w p v,
  triple (val_set (val_loc p) v)
    (p ~~> w)
    (fun r => \[r = val_unit] \* (p ~~> v)).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 使用推理规则进行程序验证 *)

(** 至此，我们已经掌握了在分离逻辑中进行实际验证证明所需的全部规则。 *)

Module ExamplePrograms.
Export ProgramSyntax.

(* ----------------------------------------------------------------- *)
(** *** [incr] 的证明 *)

(** 首先，我们考虑自增函数的验证。该函数在 OCaml 语法中写作：

OCaml:

   let incr p =
      p := !p + 1

    在「【A-正规形式|A-Normal Form】」中写作：

OCaml:

   let incr p =
      let n = !p in
      let m = n+1 in
      p := m

    使用我们嵌入式编程语言中的构造，[incr] 的定义形式化如下。 *)

Definition incr : val :=
  val_fun "p" (
    trm_let "n" (trm_app val_get (trm_var "p")) (
    trm_let "m" (trm_app (trm_app val_add
                             (trm_var "n")) (val_int 1)) (
    trm_app (trm_app val_set (trm_var "p")) (trm_var "m")))).

(** 此外，借助记法和隐式类型转换，同一程序可以写得更加简洁。 *)

Definition incr' : val :=
  <{ fun 'p =>
       let 'n = ! 'p in
       let 'm = 'n + 1 in
       'p := 'm }>.

(** 让我们检查这两个定义确实相同。 *)

Lemma incr_eq_incr' :
  incr = incr'.
Proof using. reflexivity. Qed.

(** 回顾第一章中自增函数的规约：其前置条件要求形如 [p ~~> n] 的单元素状态，
    后置条件则描述形如 [p ~~> (n+1)] 的状态。 *)

Lemma triple_incr : forall (p:loc) (n:int),
  triple (trm_app incr p)
    (p ~~> n)
    (fun _ => p ~~> (n+1)).

(** 在 [Basic] 一章中，我们看到该引理的证明可以用简短的脚本
    [xwp. xapp. xapp. xapp. xsimpl.] 完成。下面详细证明的目的在于解释 x-策略如何
    运作。它展示了证明在底层如何利用：

    - 结构推理规则，
    - 项的推理规则，
    - 原始函数的规约，
    - 用于化简蕴含式的 [xsimpl] 策略。

    逐步执行该证明脚本时，中间证明义务中会出现 Rocq 【存在性变量|Existential Variable】
    （又称「evar」），其名称以问号为前缀，例如 "?x"。这些占位符通常由 [applys]
    （它会调用 [eapply]）引入，并在求解子目标时被实例化。 *)

Proof using.
(** 初始化证明 *)
  intros. applys triple_app_fun.
(** 提供 [incr] 的参数名与函数体。 *)
  { reflexivity. }
(** 计算从程序变量 ["p"] 到 Rocq 变量 [p] 的替换 *)
  simpl.
(** 对 [let n = ..] 进行推理。注意这里引入了存在性变量 [?Q1]，它表示 [!p] 的后置条件。 *)
  applys triple_let.
(** 在 let-绑定体中对 [!p] 进行推理。此处情况理想，无需应用后果规则或框架规则。 *)
  { apply triple_get. }
(** 观察 [?Q1] 如何被实例化为 [fun r => \[r = n] \* p ~~> n]。
    接下来我们为 [!p] 的结果引入名称 [n'] *)
  intros n'.
(** 再次计算程序变量的替换。 *)
  simpl.
(** 消去等式 [n' = n]。 *)
  apply triple_hpure. intros ->.
(** 对 [let m = ..] 进行推理。注意这里又引入了一个存在性变量 [?Q1]。 *)
  applys triple_let.
(** 应用框架规则将 [p ~~> n] 置于一旁。 *)
  { applys triple_conseq_frame.
(** 在空状态中对 [n+1] 进行推理。这会实例化 [?Q1]。 *)
    { applys triple_add. }
    { xsimpl. }
    { xsimpl. } }
(** 将 [n+1] 的结果命名为 [m']。 *)
  intros m'. simpl.
(** 我们可以提取等式 [m' = n + 1] 并将其替换消去。 *)
  apply triple_hpure. intros ->.
(** 最后，对 [p := m] 进行推理。 *)
  applys triple_conseq_frame.
    { applys triple_set. }
    { xsimpl. }
    { xsimpl. }
Qed.

(* ----------------------------------------------------------------- *)
(** *** [succ_using_incr] 的证明 *)

(** 回顾 [Basic] 中的函数 [succ_using_incr]。 *)

Definition succ_using_incr : val :=
  <{ fun 'n =>
       let 'r = val_ref 'n in
       incr 'r;
       let 'x = ! 'r in
       val_free 'r;
       'x }>.

(** 回顾 [succ_using_incr] 的规约。 *)

Lemma triple_succ_using_incr : forall (n:int),
  triple (trm_app succ_using_incr n)
    \[]
    (fun v => \[v = val_int (n+1)]).

(** **** 练习： 4 stars，标准，特别有用 (triple_succ_using_incr)

    验证函数 [triple_succ_using_incr]。提示：仿照 [triple_incr] 的模式。使用
    [applys triple_seq] 推理序列，使用 [applys triple_val] 推理最终返回值 [x]。 *)

Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End ExamplePrograms.

(** 后续章节的任务是引入更多技术来简化证明流程，具体包括：

    - 自动化框架规则的应用，以及
    - 在验证过程中消除手动操纵程序变量与替换的需要。 *)

(* ################################################################# *)
(** * 更多细节 *)

(** 本「更多细节」部分介绍若干额外的推理规则。 *)

(* ================================================================= *)
(** ** 语义相同项的三元组 *)

Module ProofsSameSemantics.

(** 一条通用原理是：若根据语义，项 [t1] 与 [t2] 具有相同的行为，则 [t1] 与 [t2]
    满足相同的三元组。该陈述也可改写为非对称形式：若 [t2] 的行为不多于 [t1]，则
    [t2] 满足 [t1] 所满足的所有三元组。本节说明如何形式化这一更通用、实践中也更
    有用的非对称陈述。

    判断 [eval_like t1 t2] 断言：若 [t1] 停机并产生满足 [Q] 的结果，则 [t2] 亦然。 *)

Definition eval_like (t1 t2:trm) : Prop :=
  forall s Q, eval s t1 Q -> eval s t2 Q.

(** **** 练习： 1 star，标准，特别有用 (eval_like_eta_expansion)

    证明当关系 [eval_like t1 t2] 成立时，[t2] 满足 [t1] 所满足的任意三元组。 *)

Lemma triple_eval_like : forall t1 t2 H Q,
  eval_like t1 t2 ->
  triple t1 H Q ->
  triple t2 H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 本节余下部分给出该推理原理的 4 个应用示例。首先，考虑项 [let x = t in x]，
    对于变量名 [x] 它表示为 [trm_let x t x]。该项归约为 [t]，因此关系
    [eval_like t (trm_let x t x)] 成立。 *)

Lemma eval_like_eta_reduction : forall (t:trm) (x:var),
  eval_like t (trm_let x t x).
Proof using.
  introv R. applys eval_let R.
  simpl. rewrite var_eq_spec. case_if.
  introv Hv. applys eval_val Hv.
Qed.

(** **** 练习： 4 stars，标准，可选 (eval_like_eta_expansion)

    证明对称关系 [eval_like (trm_let x t x) t] 也成立。 *)

Lemma eval_like_eta_expansion : forall (t:trm) (x:var),
  eval_like (trm_let x t x) t.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** **** 练习： 2 stars，标准，特别有用 (eta_same_triples)

    由此得出 [t] 与 [trm_let x t x] 满足完全相同的三元组集合。（这一结果将在
    [Affine] 一章中用于证明两个版本垃圾回收规则的等价性。） *)

Lemma eta_same_triples : forall (t:trm) (x:var) H Q,
   triple t H Q <-> triple (trm_let x t x) H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 推理规则 [triple_eval_like] 的另一个应用是重新审视 [triple_app_fun] 的证明：
    因为 [trm_app (val_fun x t1) v2] 归约为 [subst x v2 t1]，所以两者具有相同的行为。 *)

Lemma triple_app_fun : forall x v1 v2 t1 H Q,
  v1 = val_fun x t1 ->
  triple (subst x v2 t1) H Q ->
  triple (trm_app v1 v2) H Q.
Proof using.
  introv E M1. applys triple_eval_like M1.
  introv R. applys eval_app_fun E R.
Qed.

(** 一个更有趣的应用是允许修改序列的括号结构，将 [t1; (t2; t3)] 改为 [(t1;t2); t3]。
    改变序列的括号结构可能很有帮助，例如便于在 [t1;t2] 外围应用框架规则。 *)

(** **** 练习： 3 stars，标准，可选 (triple_trm_seq_assoc)

    证明项 [t1; (t2; t3)]（对应 [t1; t2; t3] 的自然语法分析结果）满足项
    [(t1;t2); t3] 所满足的任意三元组。 *)

Lemma triple_trm_seq_assoc : forall t1 t2 t3 H Q,
  triple (trm_seq (trm_seq t1 t2) t3) H Q ->
  triple (trm_seq t1 (trm_seq t2 t3)) H Q.
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End ProofsSameSemantics.

(* ================================================================= *)
(** ** 组合的 Let-框架规则 *)

Module LetFrame.

(** 回顾分离逻辑中的 let 规则。 *)

Parameter triple_let : forall x t1 t2 Q1 H Q,
  triple t1 H Q1 ->
  (forall v1, triple (subst x v1 t2) (Q1 v1) Q) ->
  triple (trm_let x t1 t2) H Q.

(** 乍看之下，要在由前置条件 [H] 描述的状态中对 [let x = t1 in t2] 进行推理，
    似乎必须先在同一个状态中对 [t1] 推理。但 [t1] 求值时可能只需要状态 [H] 的
    一部分。

    「let-框架」规则将 let-绑定规则与框架规则结合起来，更明确地体现前置条件 [H]
    可分解为 [H1 \* H2] 的形式，其中 [H1] 是 [t1] 所需的部分，[H2] 表示状态的
    其余部分。[H2] 所覆盖的这部分状态在 [t1] 求值期间保持不变，并作为 [t2] 前置
    条件的一部分出现。对应的陈述如下。 *)

Lemma triple_let_frame : forall x t1 t2 Q1 H H1 H2 Q,
  triple t1 H1 Q1 ->
  H ==> H1 \* H2 ->
  (forall v1, triple (subst x v1 t2) (Q1 v1 \* H2) Q) ->
  triple (trm_let x t1 t2) H Q.

(** **** 练习： 3 stars，标准，特别有用 (triple_let_frame)

    证明 let-框架规则。 *)

Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End LetFrame.

(* ################################################################# *)
(** * 可选内容 *)

(* ================================================================= *)
(** ** 纯前置条件的另一种规约风格 *)

Module DivSpec.

(** 回顾除法的规约。 *)

Parameter triple_div : forall n1 n2,
  n2 <> 0 ->
  triple (val_div n1 n2)
    \[]
    (fun r => \[r = val_int (Z.quot n1 n2)]).

(** 等价地，我们可以将要求 [n2 <> 0] 放入前置条件中： *)

Parameter triple_div' : forall n1 n2,
  triple (val_div n1 n2)
    \[n2 <> 0]
    (fun r => \[r = val_int (Z.quot n1 n2)]).

(** 这两种表述是等价的。首先，让我们使用 [triple_div] 来证明 [triple_div']。 *)

Lemma triple_div'_from_triple_div : forall n1 n2,
  triple (val_div n1 n2)
    \[n2 <> 0]
    (fun r => \[r = val_int (Z.quot n1 n2)]).
Proof using.
  intros. applys triple_hpure'. applys triple_div.
Qed.

(** **** 练习： 2 stars，标准，特别有用 (triple_div_from_triple_div')

    使用 [triple_div'] 证明 [triple_div]。 *)

Lemma triple_div_from_triple_div' : forall n1 n2,
  n2 <> 0 ->
  triple (val_div n1 n2)
    \[]
    (fun r => \[r = val_int (Z.quot n1 n2)]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

(** 将纯前置条件放在三元组外部，能使规约的使用稍微方便一些。因此，我们采用这样的
    风格：前置条件仅包含对堆分配数据结构的描述。 *)

End DivSpec.

(* ================================================================= *)
(** ** 结果值的另一种规约风格 *)

Module MatchStyle.

(** 回顾函数 [ref] 的规约。 *)

Parameter triple_ref : forall v,
  triple (val_ref v)
    \[]
    (fun r => \exists p, \[r = val_loc p] \* p ~~> v).

(** 它的后置条件也可以等价地使用模式匹配构造而非存在量词来陈述。 *)

Parameter triple_ref' : forall v,
  triple (val_ref v)
    \[]
    (fun r => match r with
              | val_loc p => (p ~~> v)
              | _ => \[False]
              end).

(** 然而，模式匹配的表述可读性较差，在实践中用起来也会相当繁琐。 *)

End MatchStyle.

(* ----------------------------------------------------------------- *)
(** *** [factorec] 的证明 *)

(** 本节展示一个递归函数的手动证明。 *)

Module ExamplePrograms2.
Export ProgramSyntax.
Import Basic.Facto.

(** 在本节中，上一章确立的推论 [triple_hpure'] 会很有用。 *)

Parameter triple_hpure' : forall t (P:Prop) Q,
  (P -> triple t \[] Q) ->
  triple t \[P] Q.

(** 回顾 [Basic] 一章中的函数 [repeat_incr]。

OCaml:

    let rec factorec n =
      if n <= 1 then 1 else n * factorec (n-1)
*)

Definition factorec : val :=
  <{ fix 'f 'n =>
       let 'b = ('n <= 1) in
       if 'b
         then 1
         else let 'x = 'n - 1 in
              let 'y = 'f 'x in
              'n * 'y }>.

(** **** 练习： 4 stars，标准，特别有用 (triple_factorec)

    验证函数 [factorec]。提示：利用 [triple_app_fix] 推理递归函数；使用
    [triple_hpure] 的推论 [triple_hpure']；利用 [triple_le]、[triple_sub] 和
    [triple_mul] 推理涉及的原始操作的行为；利用 [applys triple_if. case_if as C.]
    推理条件语句，或者若使用 [triple_if_case]，则需要用策略 [rew_bool_eq in *]
    来化简诸如 [isTrue (m <= 1)) = true] 之类的表达式。 *)

Lemma triple_factorec : forall n,
  n >= 0 ->
  triple (factorec n)
    \[]
    (fun r => \[r = facto n]).
Proof using. (* 在这里填写 *) Admitted.

(** [] *)

End ExamplePrograms2.

(* ================================================================= *)
(** ** 历史注记 *)

(** [Gordon 1989] (in Bib.v) 使用 HOL 工具，首次在证明辅助工具中实现了霍尔逻辑的
    【机械化|Mechanization】。Gordon 的开创性工作引发了针对各类编程语言的大量
    霍尔逻辑形式化研究。

    分离逻辑的最初表述（1999–2001）由一组写在纸上的规则构成，并未在证明辅助工具中
    形式化。不过，几年后便出现了分离逻辑的机械化表述。

    [Yu, Hamid, and Shao 2003] (in Bib.v) 提出了用于在 Rocq 中验证汇编级代码的 CAP 框架。
    该框架采用分离逻辑风格的规约，使用涉及分离合取算子的谓词来描述列表与列表段。

    与此同时，由 Nipkow 指导的 [Weber 2004] (in Bib.v) 使用 Isabelle/HOL 工具，首次为
    while 语言实现了分离逻辑规则的机械化。他的表述与最初的纸面表述相当接近。

    此后出现了大量分离逻辑的机械化实现，涵盖各类语言（汇编、C、核心 Java、ML 等）
    及多种工具（Isabelle/HOL、Coq/Rocq、PVS、HOL4、HOL）。详尽列表请参阅
    [Preface] 中所链接配套讲义的最后一章。 *)

(* 2026-12-11 18:05 *)
