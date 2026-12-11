(** * Perm: 比较与排列的基本技术 *)

(** 考虑以下算法与数据结构：
    - 对数列排序
    - 从数到（任意类型）数据的【有限映射|Finite Map】
    - 从任意有序类型到（任意类型）数据的有限映射
    - 【优先队列|Priority Queue】：查找或删除集合中最大的数

    为了证明这类程序的正确性，我们需要对比较运算进行推理，
    并判断两个集合是否包含相同的内容。本章将介绍用于推理以下内容的基本技术：

    - 自然数上的小于比较，以及
    - 【排列|Permutation】（列表元素的重新排布）。

    在后续章节中，我们将把这些证明技术应用于算法与数据结构的推理。 *)

(* ################################################################# *)
(** * Coq 标准库 *)

(** 在本卷中，我们将直接从 Rocq 的【标准库|Standard Library】导入所需的定义与定理，
    而非从第一卷的章节中导入。不过你不会感到太大差别，因为我们在第一卷中
    有意让自定义的定义和定理与标准库中的对应项保持同名。 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From Stdlib Require Import Strings.String.  (* 用于人工评分 *)
From Stdlib Require Export Bool.
From Stdlib Require Export Arith.Arith.
From Stdlib Require Export PeanoNat.
From Stdlib Require Export Arith.EqNat.
From Stdlib Require Export Lia.
From Stdlib Require Export List.
Export ListNotations.
From Stdlib Require Export Permutation.

(* ################################################################# *)
(** * 自然数上的小于序 *)

(** 在证明搜索与排序算法时，我们经常需要对自然数上的小于序进行推理。
    回顾一下，Coq 标准库为自然数同时提供了【命题式|Propositional】和布尔式的
    小于运算符。我们用 [x < y] 表示「[x] 小于 [y]」这一命题： *)

Locate "_ < _". (* "x < y" := lt x y *)
Check lt : nat -> nat -> Prop.

(** 我们用 [x <? y] 表示根据 [x] 是否小于 [y] 返回 [true] 或 [false]
    的计算： *)

Locate "_ <? _". (* x <? y  := Nat.ltb x y *)
Check Nat.ltb : nat -> nat -> bool.

(** 正如 [Logic] 与 [IndProp] 中所讨论的，运算 [<] 是
    [<?] 的【反射|Reflection】。[Nat] 模块中有一条定理刻画了它们之间的关系： *)

Check Nat.ltb_lt : forall n m : nat, (n <? m) = true <-> n < m.

(** [Nat] 模块包含 [lt] 的同义词。 *)

Print Nat.lt. (* Nat.lt = lt *)

(** 不知何故，[Nat] 并未定义 [>=?] 或 [>?]，因此我们在此自行定义： *)

Definition geb (n m : nat) := m <=? n.
Hint Unfold geb : core.
Infix ">=?" := geb (at level 70) : nat_scope.

Definition gtb (n m : nat) := m <? n.
Hint Unfold gtb : core.
Infix ">?" := gtb (at level 70) : nat_scope.

(* ================================================================= *)
(** ** Lia 策略 *)

(** 手动推理不等式可能颇为繁琐。幸运的是，Coq 提供了十分好用的 [lia] 策略。 *)

Theorem lia_example1:
 forall i j k,
    i < j ->
    ~ (k - 3 <= j) ->
   k > i.
Proof.
  intros.

(** 手动证明这一命题相当费力。 *)

  (* 尝试回想关于否定与 [<=] 的引理名 *)
  Search (~ _ <= _ -> _).
  apply not_le in H0.
  (* [>] 是基于 [<] 定义的。我们将所有不等式转为 [<]。 *)
  unfold gt in H0.
  unfold gt.
  (* 尝试回想关于 [>] 传递性的引理名 *)
  Search (_ < _ -> _ < _ -> _ < _).
  apply Nat.lt_trans with j.
  apply H.
  apply Nat.lt_trans with (k-3).
  apply H0.
  (* [k] 大于 [k-3] 吗？对整数而言当然成立，但此处处理的是自然数，
     自然数减法会在零处截断。 *)
Abort.

Theorem truncated_subtraction: ~ (forall k:nat, k > k - 3).
Proof.
  intros contra.
  (* [specialize] 将假设应用于指定实参 *)
  specialize (contra 0).
  simpl in contra.
  inversion contra.
Qed.

(** 既然减法会截断，[lia_example1] 究竟是否成立？
    确实成立。让我们再次尝试手动寻找证明。 *)

Theorem lia_example1:
 forall i j k,
    i < j ->
    ~ (k - 3 <= j) ->
   k > i.
Proof. (* 再试一次！ *)
  intros.
  apply not_le in H0.
  unfold gt in H0.
  unfold gt.
  (* 尝试回想引理名…… *)
  Search (_ < _ -> _ <= _ -> _ < _).
  apply Nat.lt_le_trans with j.
  apply H.
  apply Nat.le_trans with (k-3).
  Search (_ < _ -> _ <= _).
  apply Nat.lt_le_incl.
  auto.
  apply Nat.le_sub_l.
Qed.

(** 这实在太繁琐了。下面是一种简便得多的方法： *)

Theorem lia_example2:
 forall i j k,
    i < j ->
    ~ (k - 3 <= j) ->
   k > i.
Proof.
  intros.
  lia.
Qed.

(** Lia 是【整数线性算术|Integer Linear Arithmetic】的【判定过程|Decision Procedure】。
    我们在文件开头导入 [Lia] 后便可使用 [lia] 策略。该策略适用于 Coq 类型 [Z] 和
    [nat]，支持运算符 [<]、[=]、[>]、[<=]、[>=]、[+]、[-]、[~]，支持与小整数字面量
    （如 0、1、2、3……）的乘法，以及 [\/]、[/\] 和 [<->] 的部分用法。

    Lia 并不「理解」其他运算符，它会将 [f x y] 这类表达式视为普通变量。
    也就是说，它证明 [f x y > a * b -> f x y + 3 >= a * b] 的方式，
    与证明 [u > v -> u + 3 >= v] 完全相同。
*)

Theorem lia_example_3 : forall (f : nat -> nat -> nat) a b x y,
    f x y > a * b -> f x y + 3 >= a * b.
Proof.
  intros. lia.
Qed.



(* ################################################################# *)
(** * 交换 *)

(** 假设我们要对自然数列表进行排序。作为排序算法的一小部分，
    我们可能需要在列表前两个元素逆序时将它们交换。 *)

Definition maybe_swap (al: list nat) : list nat :=
  match al with
  | a :: b :: ar => if a >? b then b :: a :: ar else a :: b :: ar
  | _ => al
  end.

Example maybe_swap_123:
  maybe_swap [1; 2; 3] = [1; 2; 3].
Proof. reflexivity. Qed.

Example maybe_swap_321:
  maybe_swap [3; 2; 1] = [2; 3; 1].
Proof. reflexivity. Qed.

(** 连续应用两次 [maybe_swap] 应与应用一次得到相同的结果。
    也就是说，[maybe_swap] 是【幂等的|Idempotent】。 *)

Theorem maybe_swap_idempotent: forall al,
    maybe_swap (maybe_swap al) = maybe_swap al.
Proof.
  intros [ | a [ | b al]]; simpl; try reflexivity.
  destruct (a >? b) eqn:H1; simpl.
  - destruct (b >? a) eqn:H2; simpl.
    + (** 接下来怎么办？假设中存在矛盾：[a] 小于 [b] 与 [b] 小于 [a]
          不可能同时成立。遗憾的是，[lia] 无法直接为我们证出这一点，
          因为它推理的是 [Prop] 中的比较，而非 [bool] 中的比较。 *)
      Fail lia.
Abort.

(** 当然，我们可以直接对 [bool] 中的不等式进行推理以完成证明。
    但在学习排序的过程中，这种情形会反复出现。 *)

(** 让我们搭建一套机制，使 [lia] 能够处理布尔测试。 *)

(* ================================================================= *)
(** ** 反射 *)

(** 标准库中定义的 [reflect] 类型（已在 [IndProp] 中介绍）将命题与布尔值
    关联起来。也就是说，类型为 [reflect P b] 的值在 [b] 为 [true] 时包含 [P]
    的证明，在 [b] 为 [false] 时包含 [~ P] 的证明。 *)

Print reflect.

(*
Inductive reflect (P : Prop) : bool -> Set :=
  | ReflectT :   P -> reflect P true
  | ReflectF : ~ P -> reflect P false
 *)

(** 标准库证明了这样一条定理：若每当 [b = true] 可证时 [P] 也可证
    （反之亦然），则 [P] 【反映|Reflect】 [b]。 *)

Check iff_reflect : forall (P : Prop) (b : bool),
    P <-> b = true -> reflect P b.

(** 利用该定理，我们可以迅速证明命题式（不）等运算符是布尔运算符的反射。 *)

Lemma eqb_reflect : forall x y, reflect (x = y) (x =? y).
Proof.
  intros x y. apply iff_reflect. symmetry.
  apply Nat.eqb_eq.
Qed.

Lemma ltb_reflect : forall x y, reflect (x < y) (x <? y).
Proof.
  intros x y. apply iff_reflect. symmetry.
  apply Nat.ltb_lt.
Qed.

Lemma leb_reflect : forall x y, reflect (x <= y) (x <=? y).
Proof.
  intros x y. apply iff_reflect. symmetry.
  apply Nat.leb_le.
Qed.

Lemma gtb_reflect : forall x y, reflect (x > y) (x >? y).
Proof.
  intros x y. apply iff_reflect. symmetry.
  apply Nat.ltb_lt.
Qed.

Lemma geb_reflect : forall x y, reflect (x >= y) (x >=? y).
Proof.
  intros x y. apply iff_reflect. symmetry.
  apply Nat.leb_le.
Qed.

(** 下面举例说明如何使用这些引理。假设有这样一个简单程序
    [(if a <? 5 then a else 2)]，你想证明其求值结果小于 6。
    你可以「手动」使用 [ltb_reflect]： *)

Example reflect_example1: forall a,
    (if a <? 5 then a else 2) < 6.
Proof.
  intros a.
  (* 接下来两行并非严格必需，但有助于看清 [destruct] 的作用。 *)
  assert (R: reflect (a < 5) (a <? 5)) by apply ltb_reflect.
  remember (a <? 5) as guard.
  destruct R as [H|H] eqn:HR.
  * (* ReflectT *) lia.
  * (* ReflectF *) lia.
Qed.

(** 对于 [ReflectT] 构造子，守卫 [a <? 5] 必等于 [true]。
    目标中的 [if] 表达式已经利用这一事实完成了化简。同时，既然使用了 [ReflectT]，
    就必有 [a < 5] 成立的证据 [H]。至此，只需证明 [a < 5] 蕴含 [a < 6]。
    能够自动证明部分不等式定理的 [lia] 策略便能直接成功。

    对于 [ReflectF] 构造子，守卫 [a <? 5] 必等于 [false]，因此 [if] 表达式
    化简为 [2 < 6]，同样可由 [lia] 直接证出。 *)

(** 若不追求教学演示，上述证明可省去 [assert] 与 [remember]，直接跳至 [destruct]。 *)

Example reflect_example1': forall a,
    (if a <? 5 then a else 2) < 6.
Proof.
  intros a. destruct (ltb_reflect a 5); lia.
Qed.

(** 即便如此，这个证明仍略显美中不足：从传递给 [destruct] 的表达式
    [ltb_reflect a 5] 中，并不能一眼看出原始表达式 [a <? 5]。 *)

(** 若能直接写出类似 [destruct (a <? 5)] 的语句并「免费」获得反射，那就再好不过了。
    接下来我们就来构造这样的工具。 *)

(* ================================================================= *)
(** ** 布尔解构策略 *)

(** 接下来我们将构建一个你会经常【使用】的策略，
    但你无需自行理解如何【构建】它的细节。

    先将上述几个 [reflect] 引理放入一个【提示数据库|Hint Database】。
    我们将其命名为 [bdestruct]，因为稍后会在布尔解构策略中用到它： *)

Hint Resolve ltb_reflect leb_reflect gtb_reflect geb_reflect eqb_reflect : bdestruct.

(** 下面就是该策略，你无需理解其实现主体。对布尔表达式 [b] 调用
    [bdestruct] 会执行与上文相同的推理：反射并解构。此外，它还会尝试化简
    假设中涉及不等式的否定形式。 *)

Ltac bdestruct X :=
  let H := fresh in let e := fresh "e" in
   evar (e: Prop);
   assert (H: reflect e X); subst e;
    [ auto with bdestruct
    | destruct H as [H|H];
       [ | try first [apply not_lt in H | apply not_le in H]]].

(** 该策略能够轻松、清晰地解决我们一直沿用的示例。 *)

Example reflect_example2: forall a,
    (if a <? 5 then a else 2) < 6.
Proof.
  intros.
  bdestruct (a <? 5);  (* 取代：[destruct (ltb_reflect a 5)]。 *)
  lia.
Qed.

(* ================================================================= *)
(** ** 完成 [maybe_swap] 的证明 *)

(** 有了 [bdestruct]，我们就能完成 [maybe_swap] 幂等性的证明。 *)

Theorem maybe_swap_idempotent: forall al,
    maybe_swap (maybe_swap al) = maybe_swap al.
Proof.
  intros [ | a [ | b al]]; simpl; try reflexivity.
  bdestruct (a >? b); simpl.
  (** 请注意，此时假设中出现的是 [a > b]，而非 [a >? b = true]。 *)
  - bdestruct (b >? a); simpl.
    + (** [lia] 能够处理相互矛盾的命题式不等式。 *)
      lia.
    + reflexivity.
  - bdestruct (a >? b); simpl.
    + lia.
    + reflexivity.
Qed.

(** 在证明使用布尔比较的程序定理时，应先使用 [bdestruct] 再调用 [lia]，
    而非先 [destruct] 再逐一应用关于布尔运算符的定理。 *)

(* ################################################################# *)
(** * 排列 *)

(** 关于 [maybe_swap] 的另一个有用事实是，它不会向列表添加或删除元素，
    而只是重新排布它们。也就是说，输出列表是输入列表的一个排列。
    若列表 [al] 的元素经重新排布后可得到列表 [bl]，则称 [al] 是 [bl] 的一个
    【排列|Permutation】。注意，重新排布不允许增加或减少重复元素。 *)

(** Coq 的 [Permutation] 库给出了排列的归纳定义。 *)

Print Permutation.

(*
 Inductive Permutation {A : Type} : list A -> list A -> Prop :=
  | perm_nil : Permutation [] []
  | perm_skip : forall (x : A) (l l' : list A),
                Permutation l l' ->
                Permutation (x :: l) (x :: l')
  | perm_swap : forall (x y : A) (l : list A),
                Permutation (y :: x :: l) (x :: y :: l)
  | perm_trans : forall l l' l'' : list A,
                 Permutation l l' ->
                 Permutation l' l'' ->
                 Permutation l l''.
 *)

(** 你可能会疑惑：「这真的是正确的定义吗？」确实，拿到正确的定义至关重要，
    因为 [Permutation] 将用于我们为搜索和排序算法编写的【规约|Specification】中。
    若规约有误，则所有关于「正确性」的证明都将毫无意义。

    上述定义确实是排列的正确规约，但这点并不显而易见。（它确实是正确的，
    只是初看并不明显。）为了确信我们采用了正确的规约，下面用它来证明几条
    排列应当满足的性质。 *)

(** **** 练习： 2 stars，标准 (Permutation_properties)

    请思考 [Permutation] 关系应当具备的若干良好性质，并用中文（或 Coq 与中文
    混合）非形式化地写下来。以下四条可供参考：

     - 1. 若 [Permutation al bl]，则 [length al = length bl]。
     - 2. 若 [Permutation al bl]，则 [Permutation bl al]。
     - 3. [[1;1]] 【不是】 [[1;2]] 的排列。
     - 4. [[1;2;3;4]] 【是】 [[3;4;2;1]] 的排列。

   你的任务：再补充三条性质，写在此处： *)

(** 现在，我们来查看 Coq 标准库中所有关于排列的定理： *)

Search Permutation.  (* 浏览此查询的结果！ *)

(** 你在上面写下的性质中，有哪些已经由 Coq 标准库开发者证为定理？
    请在此作答：

*)
(* 不要修改下面这行： *)
Definition manual_grade_for_Permutation_properties : option (nat*string) := None.
(** [] *)

(** 下面我们运用库中的排列定理来证明以下定理。 *)

Example butterfly: forall b u t e r f l y : nat,
  Permutation ([b;u;t;t;e;r]++[f;l;y]) ([f;l;u;t;t;e;r]++[b;y]).
Proof.
  intros.
  (** 让我们在两边都将 [[u;t;t;e;r]] 归为一组。策略 [change t with u] 会将
      [t] 替换为 [u]。项 [t] 与 [u] 必须【可转换|Convertible】，在这里是指
      它们会求值为相同的项。 *)
  change [b;u;t;t;e;r] with ([b]++[u;t;t;e;r]).
  change [f;l;u;t;t;e;r] with ([f;l]++[u;t;t;e;r]).

  (** 我们其实无需关心 [[u;t;t;e;r]] 中的具体元素。让我们忘掉其内容，
      仅将其记为变量 [utter]。 *)
  remember [u;t;t;e;r] as utter. clear Hequtter.

  (** 同样地，将 [[f;l]] 归为一组并记为变量。 *)
  change [f;l;y] with ([f;l]++[y]).
  remember [f;l] as fl. clear Heqfl.

  (** 接下来，从两边消去 [fl]。为此，需要先把它移到两个列表的开头。
      对于右侧列表，利用 [++] 的结合律即可轻松完成。 *)
  replace ((fl ++ utter) ++ [b;y]) with (fl ++ utter ++ [b;y])
    by apply app_assoc.

  (** 但对于左侧列表，仅靠结合律还不够，我们需要进行排列推理并借助一些库定理。 *)
  apply perm_trans with (fl ++ [y] ++ ([b] ++ utter)).
  - replace (fl ++ [y] ++ [b] ++ utter) with ((fl ++ [y]) ++ [b] ++ utter).
    + apply Permutation_app_comm.
    + rewrite <- app_assoc. reflexivity.

  - (** 此时一条库定理就能帮我们消去 [fl]。 *)
    apply Permutation_app_head.

  (** 接着消去 [utter]。 *)
    apply perm_trans with (utter ++ [y] ++ [b]).
    + replace ([y] ++ [b] ++ utter) with (([y] ++ [b]) ++ utter).
      * apply Permutation_app_comm.
      * rewrite app_assoc. reflexivity.
    + apply Permutation_app_head.

      (** 最后只剩下 [y] 和 [b]。 *)
      apply perm_swap.
Qed.

(** 该示例展示了证明涉及列表构造 [::] 与追加 [++] 的排列的一般方法：

    - 找出两边共同出现的某一段。
    - 充分运用 [perm_trans]，配合 [Permutation_app_comm] 和 [perm_swap]
      等引理，将该段移到两边的最前面。
    - 使用 [Permutation_app_head] 消去追加在头部的子列表，也可使用
      [perm_skip] 消去单个元素。 *)

(** **** 练习： 3 stars，标准 (permut_example)

    使用库中的排列规则证明以下定理。下面的 [Check] 命令提示了一些有用的引理。
    你未必需要用到全部引理，根据证明思路的不同，其中某些引理会比其他引理更有用。
    你也可以按需使用 [Search] 查找其他引理。 *)

Check perm_skip.
Check perm_trans.
Check Permutation_refl.
Check Permutation_app_comm.
Check app_assoc.
Check app_nil_r.
Check app_comm_cons.

Example permut_example: forall (a b: list nat),
  Permutation (5 :: 6 :: a ++ b) ((5 :: b) ++ (6 :: a ++ [])).
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (not_a_permutation)

    证明 [[1;1]] 不是 [[1;2]] 的排列。下方以 [Check] 命令给出提示。 *)

Check Permutation_cons_inv.
Check Permutation_length_1_inv.

Example not_a_permutation:
  ~ Permutation [1;1] [1;2].
Proof.
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** [maybe_swap] 的正确性 *)

(** 现在我们可以证明 [maybe_swap] 构成一个排列：它仅重新排布元素，
    既不添加也不删除任何元素。 *)

Theorem maybe_swap_perm: forall al,
  Permutation al (maybe_swap al).
Proof.
  (* 已在课上完成 *)
  unfold maybe_swap.
  destruct al as [ | a [ | b al]].
  - apply perm_nil.
  - apply Permutation_refl.
  - bdestruct (a >? b).
    + apply perm_swap.
    + apply Permutation_refl.
Qed.

(** 此外，我们还可以证明 [maybe_swap] 排布元素后，第一个元素小于等于第二个元素。 *)

Definition first_le_second (al: list nat) : Prop :=
  match al with
  | a :: b :: _ => a <= b
  | _ => True
  end.

Theorem maybe_swap_correct: forall al,
    Permutation al (maybe_swap al)
    /\ first_le_second (maybe_swap al).
Proof.
  intros. split.
  - apply maybe_swap_perm.
  - (* 已在课上完成 *)
    unfold maybe_swap.
    destruct al as [ | a [ | b al]]; simpl; auto.
    bdestruct (a >? b); simpl; lia.
Qed.

(* ################################################################# *)
(** * 反演策略 *)

(** Coq 的 [inversion H] 策略非常擅长从假设 [H] 中提取信息，
    以至于 [H] 有时会变得完全冗余，不妨直接用 [clear] 将其从目标中清除。
    此外，由于 [inversion] 通常会产生若干等式事实，何不顺便调用 [subst]？
    策略 [inv] 正是为此而设。 *)

Ltac inv H := inversion H; clear H; subst.

(** **** 练习： 3 stars，标准 (Forall_perm) *)

(** [Forall] 是 Coq 标准库中与 [Logic] 所定义的 [All] 命题对应的版本，
    但它是作为归纳命题而非不动点定义的。请用归纳法证明以下引理。
    你需要决定对哪个对象进行归纳：[al]、[bl]、[Permutation al bl] 与
    [Forall f al] 都是可能的选择。 *)

Theorem Forall_perm: forall {A} (f: A -> Prop) al bl,
  Permutation al bl ->
  Forall f al -> Forall f bl.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 小结：比较与排列 *)

(** 为了证明排序与搜索算法的正确性，我们将借助本章建立的工具对比较和排列进行推理。
    程序 [maybe_swap] 是一个微型的排序程序示例。我们在后续几章中会将
    [maybe_swap_correct] 中的证明风格推广到更大规模的算法验证上。 *)

(* 2026-12-11 18:07 *)
