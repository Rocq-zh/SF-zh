(** * Decide: 使用判定过程编程 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From VFA Require Import Perm.

(* ################################################################# *)
(** * 使用 [reflect] 刻画判定过程 *)

(** 到目前为止，在【《已验证函数式算法》】中，我们一直在使用：
   - 命题（[Prop]），如 [a<b]（它是 [lt a b] 的记法）
   - 布尔值（[bool]），如 [a<?b]（它是 [ltb a b] 的记法）。 *)

Check Nat.lt.  (* : nat -> nat -> Prop *)
Check Nat.ltb.  (* : nat -> nat -> bool *)

(** [Perm] 一章定义了名为 [bdestruct] 的策略，它对 (x <? y)
    进行分类讨论，同时在横线上方为你给出形如 (x<y) 的假设。该策略基于
    [reflect] 类型与 [ltb_reflect] 定理构建。 *)

Print reflect.
(* Inductive reflect (P : Prop) : bool -> Set :=
    | ReflectT : P -> reflect P true
    | ReflectF : ~ P -> reflect P false  *)

Check ltb_reflect.  (* : forall x y, reflect (x<y) (x <? y) *)

(** 该类型之所以命名为 [reflect]，源于逻辑学中的一种技术：【计算反射|Computational
   Reflection】。具体而言，我们取一个逻辑公式、命题或谓词，并设计其语法嵌入，
   将该公式表示为逻辑中的「对象值」，亦即将该公式【反射】回逻辑之中。随后，
   便可在逻辑内部设计可表达的计算来操纵这些语法对象值。最后，再证明这些计算
   所做的变换等价于逻辑中的推导（或等价关系）。

   计算反射最早由哥德尔（Goedel）于 1931 年使用：他的语法嵌入将公式编码为自然数，
   即所谓「哥德尔配数」。反射的第二次与第三次应用分别由邱奇（Church）和图灵
   （Turing）于 1936 年完成：他们分别编码了 lambda 表达式与图灵机。

   在 Coq 中进行反射非常容易，因为【归纳构造演算|Calculus of Inductive
   Constructions】（CiC）拥有可以轻松编码语法树的归纳数据类型。例如，我们可以
   选取 [and]、[or] 等命题运算符，构造一个 [Inductive] 类型来对它们进行编码，
   进而构建用于布尔可满足性的计算式推理系统。

   不过，本章将展示一种简单得多的方法。在推理自然数的小于比较时，我们有一个优势：
   [nat] 本身已是归纳类型，在某种意义上属于「预先反射」好的类型。（[Z]、[list]、
   [bool] 等亦然。） *)

(** 现在，我们来看看 [reflect] 如何表达 [lt] 与 [ltb] 之间的一致性。假设我们有
  一个类型为 [reflect (3<7) (3<?7)] 的值 [v]。[v] 是什么？它要么是：
  - ReflectT [P] (3<?7)，其中 [P] 是 [3<7] 的证明，且 [3<?7] 为 [true]；要么是
  - ReflectF [Q] (3<?7)，其中 [Q] 是 [~(3<7)] 的证明，且 [3<?7] 为 [false]。
  对于 [3,7] 而言，我们最好使用 [ReflectT]，因为 (3<?7) 无法匹配 [ReflectF]
  所要求的 [false]。 *)

Goal (3<?7 = true). Proof. reflexivity. Qed.

(** 因此，对任何 [Q] 而言，[v] 都不可能是 [ReflectF Q (3<?7)]，因为那无法通过
   类型检查。接下来的问题是：类型为 [reflect (3<7) (3<?7)] 的值是否必然存在？
   答案是肯定的，这正是 [ltb_reflect] 定理的内容。上方 [Check ltb_reflect] 的
   结果表明，对任意 [x,y]，确实存在一个值 (ltb_reflect x y)，其类型恰好为
   [reflect (x<y)(x<?y)]。下面让我们观察这个值，即在「情况 1」和「情况 2」中
   查看 [H]、[P] 和 [Q] 分别等于什么： *)

Theorem three_less_seven_1: 3<7.
Proof.
assert (H := ltb_reflect 3 7).
remember (3<?7) as b.
destruct H as [P|Q] eqn:?.
* (* 情况 1：H = ReflectT (3<7) P *)
apply P.
* (* 情况 2：H = ReflectF (3<7) Q *)
compute in Heqb.
inversion Heqb.
Qed.

(** 下面是另一个使用 [inversion] 而非 [destruct] 的证明。由于 [3<?7] 与
   [false] 不匹配，[ReflectF] 情况会被 [inversion] 自动消去。 *)

Theorem three_less_seven_2: 3<7.
Proof.
assert (H := ltb_reflect 3 7).
inversion H as [P|Q].
apply P.
Qed.

(** 归纳数据类型 [reflect] 可将【判定过程|Decision Procedure】（从 X 到 [bool]
   的函数）与谓词（从 X 到 [Prop] 的函数）关联起来。在函数式程序验证中，
   [reflect] 的便利之处在于我们可以执行 [destruct (ltb_reflect a b)]，从而将
   程序中的 [a<?b] 与证明中的 [a<b] 联系在一起。这正是 [bdestruct] 策略的
   工作原理；你可以回到 [Perm.v] 中查看它在 [Ltac] 策略定义语言中的实现。 *)

(* ################################################################# *)
(** * 使用 [sumbool] 刻画判定过程 *)

Module ScratchPad.

(** 另一种在 Coq 中广泛用于刻画判定过程的方式是通过归纳类型 [sumbool]。

   假设 [Q] 是一个命题，即 [Q: Prop]。若存在算法可以计算出 [Q] 或 [~Q] 的证明，
   则称 [Q] 是【可判定|Decidable】的。更一般地，当 [P] 是一个谓词（从某个类型
   [T] 到 [Prop] 的函数）时，若满足 [forall x:T, decidable(P)]，则称 [P] 是
   可判定的。

   我们在 Coq 中用如下归纳数据类型来表示这一概念： *)

Inductive sumbool (A B : Prop) : Set :=
 | left : A -> sumbool A B
 | right : B -> sumbool A B.

(** 让我们考察 [sumbool] 应用于两个命题的情形： *)

Definition t1 := sumbool (3<7) (3>2).
Lemma less37: 3<7. Proof. lia. Qed.
Lemma greater23: 3>2. Proof. lia. Qed.

Definition v1a: t1 := left (3<7) (3>2) less37.
Definition v1b: t1 := right (3<7) (3>2) greater23.

(** 类型为 [sumbool (3<7) (3>2)] 的值必为以下两者之一：
  - 将 [left] 应用于 (3<7) 的证明，或
  - 将 [right] 应用于 (3>2) 的证明。 *)

(** 现在再来看： *)

Definition t2 := sumbool (3<7) (2>3).
Definition v2a: t2 := left (3<7) (2>3) less37.

(** 类型为 [sumbool (3<7) (2>3)] 的值必为以下两者之一：
  - 将 [left] 应用于 (3<7) 的证明，或
  - 将 [right] 应用于 (2>3) 的证明。
  但由于 2>3 不存在证明，只有 [left] 形式的值（如 [v2a]）存在。这完全没有问题。 *)

(** [sumbool] 位于 Coq 标准库中，并配有相应记法（[Notation]）：表达式
   [ {A}+{B} ] 即表示 [sumbool A B]。 *)

Notation "{ A } + { B }" := (sumbool A B) : type_scope.

(** [sumbool] 的一种非常常见的用法是将其应用于某个命题及其否定。例如： *)

Definition t4 := forall a b, {a<b}+{~(a<b)}.

(** 表达式 [forall a b, {a<b}+{~(a<b)}] 表明，对任意自然数 [a] 和 [b]，要么
 [a<b]，要么 [a>=b]。但它的含义【不止】于此！因为 [sumbool] 是具有两个构造子
 [left] 和 [right] 的归纳类型，给定 [{3<7}+{~(3<7)}]，你可以对其模式匹配，
 从而【构造性地】获知究竟哪一项成立。 *)

Definition v3: {3<7}+{~(3<7)} := left _ _ less37.

Definition is_3_less_7:  bool :=
 match v3 with
 | left _ _ _ => true
 | right _ _ _ => false
 end.

Eval compute in is_3_less_7. (* = true : bool *)

Print t4.  (* = forall a b : nat, {a < b} + {~ a < b} *)

(** 假设存在一个类型为 [t4] 的值 [lt_dec]，它便是自然数小于关系的【判定过程】。
  对任意自然数 [a] 和 [b]，你可以计算 [lt_dec a b]，其结果要么是 [left ...]
  （若 [a<b] 可证），要么是 [right ...]（若 [~(a<b)] 可证）。

  下面让我们来实现 [lt_dec]。我们可以基于函数 [ltb: nat -> nat -> bool] 来构造它，
  该函数以布尔值形式计算 [a] 是否小于 [b]。我们已经有一个定理将这个布尔函数与命题
  [a<b] 关联起来，即 [ltb_reflect]。 *)

Check ltb_reflect.  (* : forall x y, reflect (x<y) (x<?y) *)

(** 使用 [ltb_reflect] 来定义 [lt_dec] 并不困难： *)

Definition lt_dec (a: nat) (b: nat) : {a<b}+{~(a<b)} :=
match ltb_reflect a b with
| ReflectT _ P => left (a < b) (~ a < b) P
| ReflectF _ Q => right (a < b) (~ a < b) Q
end.

(** 另一种等价的定义 [lt_dec] 的方式是使用策略式定义： *)

Definition lt_dec' (a: nat) (b: nat) : {a<b}+{~(a<b)}.
  destruct (ltb_reflect a b) as [P|Q]. left. apply P.  right. apply Q.
Defined.

Print lt_dec.
Print lt_dec'.

Theorem lt_dec_equivalent: forall a b, lt_dec a b = lt_dec' a b.
Proof.
intros.
unfold lt_dec, lt_dec'.
reflexivity.
Qed.

(** 警告：这些 [lt_dec] 的定义不如 Coq 标准库中的定义好用，因为它们并非
  完全可计算的。详见下文的讨论。 *)

End ScratchPad.

(* ================================================================= *)
(** ** Coq 标准库中的 [sumbool] *)

Module ScratchPad2.
Locate sumbool. (* Coq.Init.Specif.sumbool *)
Print sumbool.

(** [Print sumbool] 的输出说明，[left] 和 [right] 的前两个参数是隐式的。
   我们按如下方式使用它们（注意 [left] 只有一个显式参数 [P]）： *)

Definition lt_dec (a: nat) (b: nat) : {a<b}+{~(a<b)} :=
match ltb_reflect a b with
| ReflectT _ P => left P
| ReflectF _ Q => right Q
end.

Definition le_dec (a: nat) (b: nat) : {a<=b}+{~(a<=b)} :=
match leb_reflect a b with
| ReflectT _ P => left P
| ReflectF _ Q => right Q
end.

(** 现在，让我们在插入排序的实现中直接使用 [le_dec]，而完全不提及 [ltb]。 *)

Fixpoint insert (x:nat) (l: list nat) :=
  match l with
  | nil => x::nil
  | h::t => if le_dec x h then x::h::t else h :: insert x t
 end.

Fixpoint sort (l: list nat) : list nat :=
  match l with
  | nil => nil
  | h::t => insert h (sort t)
end.

Inductive sorted: list nat -> Prop :=
| sorted_nil:
    sorted nil
| sorted_1: forall x,
    sorted (x::nil)
| sorted_cons: forall x y l,
   x <= y -> sorted (y::l) -> sorted (x::y::l).

(** **** 练习： 2 stars，标准 (insert_sorted_le_dec) *)
Lemma insert_sorted:
  forall a l, sorted l -> sorted (insert a l).
Proof.
  intros a l H.
  induction H.
  - constructor.
  - unfold insert.
    destruct (le_dec a x) as [ Hle | Hgt].

   (** 观察此时的证明状态。在第一个子目标中，横线上方有 [Hle: a <= x]；
      在第二个子目标中，有 [Hgt: ~ (a < x)]。这些都是由 [destruct (le_dec a x)]
      自动放入的。现在，其余证明可以像 [Sort.v] 中那样进行，只需用
      [destruct (le_dec _ _)] 代替 [bdestruct (_ <=? _)]。 *)

(* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 可判定性与可计算性 *)

(** 在学习本章其余内容之前，若你尚未学过【《软件基础》第一卷】的
   [ProofObjects] 一章，建议先阅读该章。

   若存在可计算函数 [f: T->bool]，使得对任意 [x:T] 均有
   [f x = true <-> P x]，则称谓词 [P: T->Prop] 是【可判定】的。
   【不可判定|Undecidable】谓词的第二个也是最著名的例子是【停机问题|Halting
   Problem】（图灵，1936 年）：[T] 为图灵机描述的类型，而 [P(x)] 表示图灵机
   [x] 停机。第一个不那么著名的例子由邱奇于 1936 年（早六个月）提出：判定一个
   lambda 表达式是否具有正规形式。1936 至 1937 年间，图灵在读博第一年、尚未
   开始撰写博士论文时，便证明了这两个问题等价。

   经典逻辑包含公理 [forall P, P \/ ~P]。这在核心 Coq（即裸归纳构造演算）中
   不可证，但其否定同样不可证。你可以将此公理添加到 Coq 中，系统仍将保持
   一致（即无法证明 [False]）。

   但 [P \/ ~P] 是比 [ {P}+{~P} ]（即 [sumbool P (~P)]）更弱的陈述。借助
   [ {P}+{~P} ]，你可以真正地【计算】或 [compute] 出 [left (x:P)] 或
   [right(y: ~P)]；而从 [P \/ ~P] 出发，你无法 [compute] 出 [P] 是否为真。
   诚然，你可以在证明中对其使用 [destruct]，却无法在计算中这样做。

   在大多数情形下，没有必要向 Coq 添加公理 [P \/ ~P]，因为对于具体的谓词，
   总有具体的方法将 [P \/ ~P] 作为定理来证明。例如，自然数上的小于关系是
   可判定的，[ltb_reflect] 或 [lt_dec] 的存在（作为定理而非公理）正说明了这一点。

   此外，在这本「书」中，我们关注的是【算法】。公理 [P \/ ~P] 并不能为我们提供
   计算 P 是否为真的算法。正如你在上文 [insert] 的定义中所见，我们不仅可以把
   [lt_dec] 当作「[3<7] 或 [~(3<7)]」的定理来使用，还可以将其作为函数来计算
   [3<7] 是否成立。在 Coq 中，你无法用公理进行计算！让我们来试试看： *)

Axiom lt_dec_axiom_1:  forall i j: nat, i<j \/ ~(i<j).

(** 现在，我们能用这条公理进行计算吗？ *)

(* 取消注释并试试看：
Definition max (i j: nat) : nat :=
   if lt_dec_axiom_1 i j then j else i.
*)

(** 这行不通，因为 [if] 语句要求一个恰好有两个构造子的 [Inductive] 数据类型；
  但 [lt_dec_axiom_1 i j] 的类型是 [i<j \/ ~(i<j)]，并非归纳类型。
  让我们换一条公理试试： *)

Axiom lt_dec_axiom_2:  forall i j: nat, {i<j} + {~(i<j)}.

Definition max_with_axiom (i j: nat) : nat :=
   if lt_dec_axiom_2 i j then j else i.

(** 这能通过类型检查，因为 [lt_dec_axiom_2 i j] 属于类型
     [sumbool (i<j) (~(i<j))]（也写作 [ {i<j} + {~(i<j)} ]），它确实有
     两个构造子。

     现在，我们来使用这个函数： *)

Eval compute in max_with_axiom 3 7.
  (*  = if lt_dec_axiom_2 3 7 then 7 else 3
     : nat *)

(** 这次 [compute] 并没有算出多少东西！让我们试着用 [unfold] 来求值： *)

Lemma prove_with_max_axiom:   max_with_axiom 3 7 = 7.
Proof.
unfold max_with_axiom.
try reflexivity.  (* 毫无效果，reflexivity 会失败 *)
(* 取消这一行的注释并试试看：
   unfold lt_dec_axiom_2.
*)
destruct (lt_dec_axiom_2 3 7).
reflexivity.
contradiction n. lia.
Qed.

(** 向 Coq 添加公理是很危险的：若添加了不一致的公理，便会导致能够证明
   [False]。虽然这看起来像是轻松证明大量命题的捷径，但它并不可靠，所得的
   证明也毫无用处。

   上面的两条公理 [lt_dec_axiom_1] 和 [lt_dec_axiom_2] 足够安全，因为它们是
   一致的。但它们无助于计算。公理在这里派不上用场。 *)

End ScratchPad2.

(* ################################################################# *)
(** * [Qed] 的不透明性 *)

(** 引理 [prove_with_max_axiom] 虽然【可证】，但无法通过【计算】完成证明。
    作为对比，让我们使用不依赖任何公理构造的 [lt_dec]： *)

Lemma compute_with_lt_dec:  (if ScratchPad2.lt_dec 3 7 then 7 else 3) = 7.
Proof.
compute.
(* 取消这一行的注释并试试看：
   unfold ltb_reflect.
*)
Abort.

(** 遗憾的是，尽管 [ltb_reflect] 的证明没有用到任何公理，它却是一个
    【不透明定理|Opaque Theorem】（以 [Qed] 而非 [Defined] 结束证明），而我们
    无法使用不透明定理进行计算。不仅如此，它的证明还依赖于 [iff_sym] 和
    [Nat.ltb_lt] 等其他不透明定理。若想用基于 [ltb_reflect] 构建的 [lt_dec]
    实现来进行计算，我们就必须重构 [ltb_reflect]，全程不使用 [Qed]，而只使用
    [Defined]。

    相反，让我们直接使用 Coq 标准库中的 [lt_dec] 版本，它【确实】经过精心构造，
    不含任何不透明（[Qed]）定理。
*)

Lemma compute_with_StdLib_lt_dec:  (if lt_dec 3 7 then 7 else 3) = 7.
Proof.
compute.
reflexivity.
Qed.

(** Coq 标准库中包含许多可判定性定理。你可以通过下面的 [Search] 命令来查看它们。
   这里列出的结果仅涵盖当前已导入（通过上方的 [Import] 命令）的那部分标准库；
   标准库中还有更多此类定理。 *)

Search ({_}+{~_}).
(*
reflect_dec: forall (P : Prop) (b : bool), reflect P b -> {P} + {~ P}
lt_dec: forall n m : nat, {n < m} + {~ n < m}
list_eq_dec:
  forall A : Type,
  (forall x y : A, {x = y} + {x <> y}) ->
  forall l l' : list A, {l = l'} + {l <> l'}
le_dec: forall n m : nat, {n <= m} + {~ n <= m}
in_dec:
  forall A : Type,
  (forall x y : A, {x = y} + {x <> y}) ->
  forall (a : A) (l : list A), {In a l} + {~ In a l}
gt_dec: forall n m : nat, {n > m} + {~ n > m}
ge_dec: forall n m : nat, {n >= m} + {~ n >= m}
eq_nat_decide: forall n m : nat, {eq_nat n m} + {~ eq_nat n m}
eq_nat_dec: forall n m : nat, {n = m} + {n <> m}
bool_dec: forall b1 b2 : bool, {b1 = b2} + {b1 <> b2}
Zodd_dec: forall n : Z, {Zodd n} + {~ Zodd n}
Zeven_dec: forall n : Z, {Zeven n} + {~ Zeven n}
Z_zerop: forall x : Z, {x = 0%Z} + {x <> 0%Z}
Z_lt_dec: forall x y : Z, {(x < y)%Z} + {~ (x < y)%Z}
Z_le_dec: forall x y : Z, {(x <= y)%Z} + {~ (x <= y)%Z}
Z_gt_dec: forall x y : Z, {(x > y)%Z} + {~ (x > y)%Z}
Z_ge_dec: forall x y : Z, {(x >= y)%Z} + {~ (x >= y)%Z}
*)

(** [list_eq_dec] 的类型值得一看。它表明，若元素类型 [A] 具有可判定相等性，
    则 [list_eq_dec] 就能为你计算出类型 [list A] 的可判定相等性。
    不妨一试： *)

Definition list_nat_eq_dec:
    (forall al bl : list nat, {al=bl}+{al<>bl}) :=
  list_eq_dec eq_nat_dec.

Eval compute in if list_nat_eq_dec [1;3;4] [1;4;3] then true else false.
 (* = false : bool *)

Eval compute in if list_nat_eq_dec [1;3;4] [1;3;4] then true else false.
 (* = true : bool *)

(** **** 练习： 2 stars，标准 (list_nat_in)

    使用 [in_dec] 构造此函数。 *)

Definition list_nat_in: forall (i: nat) (al: list nat), {In i al}+{~ In i al}
 (* 将本行替换成 ":= 【你的定义】 ." *). Admitted.

Example in_4_pi:  (if list_nat_in 4  [3;1;4;1;5;9;2;6] then true else false) = true.
Proof.
simpl.
(* reflexivity. *)
(* 在这里填写 *) Admitted.
(** [] *)

(** 一般而言，除了 [list_eq_dec] 和 [in_dec]，我们还可以利用 Coq「程序即证明」的
     语言特性，构造出一整套可编程的可判定性演算。但这真的是个好主意吗？请继续阅读！ *)

(* ################################################################# *)
(** * [reflect] 与 [sumbool] 的优缺点比较 *)

(** 我已经展示了在 Coq 中编写判定过程的两种方法：一种使用 [reflect]，
    另一种使用 [{_}+{~_}]（即 [sumbool]）。

   - 使用 [sumbool] 时，你需要定义【两】样东西：[Prop] 中的运算符（如
      [lt: nat -> nat -> Prop]）以及 [sumbool] 中的可判定性「定理」（如
      [lt_dec: forall i j, {lt i j}+{~ lt i j}]）。我之所以给「定理」加上引号，
      是因为它【不仅仅】是一个定理，同时也是一个（透明的）可计算函数。

   - 使用 [reflect] 时，你需要定义【三】样东西：[Prop] 中的运算符、[bool] 中的
      运算符（如 [ltb: nat -> nat -> bool]），以及将二者联系起来的定理
      （如 [ltb_reflect]）。

   定义三样东西看起来比定义两样工作量更大，但实际上可能更轻松且更高效。
   在 [bool] 中编程时，你对函数的实现方式有更强的控制力，遇到的棘手依值类型
   用法更少，而且更少碰到不透明定理带来的麻烦。

   不过，在 Coq 程序员中，[sumbool] 似乎应用得更为广泛，在 Coq 标准库中
   也获得了更好的支持。因此你很可能会遇到它，值得了解其工作原理。这两种方法
   都是带证明编程的合理途径。 *)

(* 2026-12-11 18:07 *)
