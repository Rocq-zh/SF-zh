(** * TImp: 案例研究：类型化指令式语言 *)

Set Warnings "-notation-overridden,-parsing".
Set Warnings "-extraction-opaque-accessed,-extraction".
Set Warnings "-deprecated-dirpath-Coq".
Set Warnings "-notation-incompatible-prefix".
Set Warnings "-non-recursive".

From Stdlib Require Import Bool Arith EqNat List. Import ListNotations.

From QuickChick Require Import QuickChick Tactics.
Import QcNotation QcDefaultNotation. Open Scope qc_scope.

Set Bullet Behavior "Strict Subproofs".

From QC Require Import QC.

(** 在上一章介绍了 QuickChick 的基础知识后，我们现在准备深入一个更贴近现实的
    案例研究：Imp 的类型化变体。Imp 是在【《逻辑基础》】中引入的简单指令式语言。

    原版 Imp 在语法上强制区分了布尔表达式和算术表达式：[bexp] 仅表示布尔表达式，
    而 [aexp] 仅表示算术表达式。此外，变量只允许出现在 [aexp] 中，因此只能取数值。
    相比之下，在【类型化 Imp|Typed Imp】（TImp）中，我们合并了表达式语法，允许变量
    同时取值于数值和布尔值。在统一语法的基础上，我们引入了【良型|Well-Typed】Imp
    表达式和程序的概念（其中每个变量在整个程序中都只取单一类型的值）。随后，我们以
    （偏）求值函数的形式为 TImp 给出操作语义。该函数之所以是偏函数，是因为在统一语法下
    我们可以写出诸如 [0 + True] 这样无意义的表达式。

    函数式编程中有一句常见格言：「良型程序不会出错」，TImp 也不例外。TImp 的
    【可靠性|Soundness】性质指出，对良型表达式和程序求值总是会成功。

    从测试的角度来看，可靠性之所以有趣，是因为它是一条【条件|Conditional】性质。
    正如上一章所见，要高效地测试这类性质，需要自定义【生成器|Generator】。本章将展示
    如何把 [QC] 中介绍的生成器编写技术推广到更贴近现实的场景，为良型表达式和程序
    编写生成器。此外，我们还将讨论保持不变式的自定义【缩减器|Shrinker】的必要性，这是
    与自定义生成器对偶的问题。 *)

(** 致谢：衷心感谢 Nicolas Koh 对本章早期版本作出的重要贡献。 *)

(* ################################################################# *)
(** * 标识符、类型与语境 *)

(* ================================================================= *)
(** ** 标识符 *)

(** 对于 TImp 的标识符类型，我们将使用普通自然数的包装类型。 *)

Inductive id :=
|  Id : nat -> id.

(** 我们需要一个专用于标识符的操作 [fresh]：给定任意有限的标识符集合，它能生成
    一个与集合中所有标识符都不同的新标识符。

    要在给定 [id] 列表时计算一个新的 [id]，只需生成比最大元素大 1 的自然数： *)

Fixpoint max_elt (al:list id) : nat :=
  match al with
  | nil => 0
  | (Id n')::al' => max n' (max_elt al')
  end.

Definition fresh (al:list id) : id :=
  Id (S (max_elt al)).

(** 我们还需要一种测试相等性的方法，可以用标准的 [dec_eq] 策略来推导。 *)
#[export] Instance eq_id_dec (x1 x2 : id) : Dec (x1 = x2).
Proof. dec_eq. Defined.

(** 使用自然数作为标识符的一个好处在于，我们可以借用 [nat] 的 [Show] 实例来打印它们。 *)

#[export] Instance show_id : Show id :=
  { show x := let '(Id n) := x in show n }.

(** 为 TImp 生成标识符时，我们不会只生成任意自然数。大多数情况下，我们需要生成一组
    标识符，或者从这样的集合中挑选一个标识符。若用列表表示集合，则可以用一个递归函数从
    空列表出发生成 [n] 个全新的 [nat] 来实现前者；对于后者，我们可以使用 QuickChick 的
    [elems_] 组合子。 *)

Fixpoint get_fresh_ids n l :=
  match n with
  | 0 => l
  | S n' => get_fresh_ids n' ((fresh l) :: l)
  end.

(** **** 练习： 2 stars，标准 (genId)

    使用 [elems_] 组合子和 [get_fresh_ids] 为 [id] 编写一个 [Gen] 实例。 *)

(* 在这里填写

    [] *)

(** 还有一个问题是如何对 [id] 进行 [shrink]。我们将在本章后面用到 [id] 时再回答
    这个问题。目前，我们先把 [Shrink] 实例留作空操作。
 *)
#[export] Instance shrinkId : Shrink id :=
  { shrink x := [] }.

(* ================================================================= *)
(** ** 类型 *)

(** 以下是 TImp 类型的定义： *)

Inductive ty := TBool | TNat.

(** 也就是说，TImp 有两种值：布尔值和自然数。 *)

(** 为了在测试中使用 [ty]，我们需要 [Arbitrary]、[Show] 和 [Dec] 实例。 *)

(** 在 QC.v 中，我们见识了如何手动编写这类生成器。不过我们也看到，对于简单的
    归纳类型（如 [ty]、[nat]、[list]、[tree] 等），这一过程在很大程度上可以自动化。
    QuickChick 提供了一个顶层命令来自动派生这些实例。 *)

QCDerive (Arbitrary, Show) for ty.
(* ==>
    GenSizedty is defined
    Shrinkty is defined
    Showty is defined
*)

Check GenSizedty.
(* ==> GenSizedty : GenSized ty *)
Check Shrinkty.
(* ==> Shrinkty  : Shrink ty   *)
Check Showty.
(* ==> Showty : Show ty     *)

(** QuickChick 目前尚不能完全自动地派生可判定相等性实例，但需要编写的样板代码非常
    直接。正如前几章所见，[Dec] 是围绕 ssreflect 的 [decidable] 构建的
    【类型类|Typeclass】包装，我们可以使用 [dec_eq] 策略来自动化这一过程。 *)

#[export] Instance eq_dec_ty (x y : ty) : Dec (x = y).
Proof. dec_eq. Defined.

(* ================================================================= *)
(** ** 基于列表的映射 *)

(** 为了编码类型环境（以及稍后的状态），我们需要从标识符到值的映射。然而，
    【《软件基础》】版本 Imp 中基于函数的表示方式并不适合测试：我们需要访问映射的
    定义域、对映射进行折叠，以及测试映射是否相等；这些操作对 Rocq 函数而言都很难定义。
    因此，我们引入一种简单的、基于列表的映射表示，以 [id] 作为键。

    我们需要的操作有：
       - [empty]：创建空映射。
       - [get]：查找元素的绑定（若存在）。
       - [set]：更新元素的绑定。
       - [dom]：获取映射中所有键组成的列表。 *)



(** 映射的实现就是一个简单的关联列表。若列表中包含多个具有相同键的二元组，则该键在
    映射中的绑定取列表中首次出现的那一个；也就是说，后出现的绑定会被遮蔽。 *)

Definition Map A := list (id * A).

(** [empty] 映射即为空列表。 *)

Definition map_empty {A} : Map A := [].

(** 要 [get] 标识符 [x] 的绑定，只需遍历列表，找到第一个键等于 [x] 的 [cons] 单元
    （若存在）。 *)

Fixpoint map_get {A} (m : Map A) x : option A :=
  match m with
  | [] => None
  | (k, v) :: m' => if x = k ? then Some v else map_get m' x
  end.

(** 要 [set] 标识符的绑定，只需将其 [cons] 到列表头部。 *)

Definition map_set {A} (m:Map A) (x:id) (v:A) : Map A := (x, v) :: m.

(** 最后，映射的定义域就是其所有键组成的集合。 *)
Fixpoint map_dom {A} (m:Map A) : list id :=
  match m with
  | [] => []
  | (k', v) :: m' => k' :: map_dom m'
  end.

(** 接下来我们引入一个简单的归纳关系 [bound_to m x a]，它当且仅当标识符 [x] 在 [m]
    中的绑定等于 [a] 时成立。 *)

Inductive bound_to {A} : Map A -> id -> A -> Prop :=
  | Bind : forall x m a, map_get m x = Some a -> bound_to m x a.

(* ================================================================= *)
(** ** 判定 [bound_to]（可选） *)

(** 现在我们可以判定对于给定的 [m]、[x] 和 [a]，[bound_to m x a] 是否成立。
    初次阅读时，你可以跳过接下来的几段（直到「语境」小节开头），它们主要介绍如何对
    这类实例的证明进行部分自动化。 *)

#[export] Instance dec_bound_to {A : Type} Gamma x (T : A)
         `{D : forall (x y : A), Dec (x = y)}
          : Dec (bound_to Gamma x T).
Proof.
  constructor. unfold ssrbool.decidable.
  destruct (map_get Gamma x) eqn:Get.

(** 展开 [decidable] 并解构 [map_get Gamma x] 后，我们剩下两个子目标。在第一个子目标中，
    我们已知 [map_get Gamma x = Some a]，实际上需要判定 [map_get Gamma x = Some T]
    是否成立，也就是说需要判定 [a = T] 是否成立。幸好，我们可以利用假设 [D] 来判定这一点。 *)

  - destruct (D a T) as [[Eq | NEq]]; subst.

(** 此时，第一个子目标可以用构造子立即给出肯定判定。 *)

    + left. constructor. auto.

(** 在第二个子目标中，我们可以证明 [bound_to] 不成立。 *)

    + right; intro Contra; inversion Contra; subst; clear Contra.
      congruence.

(** 这两种策略模式在非平凡的 [Dec] 实例中都非常常见，值得用 Ltac 稍作自动化。 *)

Abort.

(** 很多时候，我们可以通过应用构造子立即对性质给出肯定判定，这由 [solve_left] 封装。 *)

Ltac solve_left  := try solve [left; econstructor; eauto].

(** 同样，很多时候我们可以通过假定性质成立、执行反演并使用 [congruence]，立即判定某条
    性质【不】成立。 *)

Ltac solve_right :=
  let Contra := fresh "Contra" in
  try solve [right; intro Contra; inversion Contra; subst;
             clear Contra; eauto; congruence].

(** 我们将两者合二为一；得益于 [try solve]，该策略在无法解出目标时不会产生任何影响。 *)

Ltac solve_sum := solve_left; solve_right.

(** 现在我们可以非常简洁地证明这个 [Dec] 实例了。 *)

#[export] Instance dec_bound_to {A : Type} Gamma x (T : A)
         `{D : forall (x y : A), Dec (x = y)}
  : Dec (bound_to Gamma x T).
Proof.
  constructor. unfold ssrbool.decidable.
  destruct (map_get Gamma x) eqn:Get; solve_sum.
  destruct (D a T) as [[Eq | NEq]]; subst; solve_sum.
Defined.

(* ================================================================= *)
(** ** 语境 *)

(** TImp 中的定型语境就是从标识符到类型的映射。 *)

Definition context := Map ty.

(** 给定语境 [Gamma] 和类型 [T]，我们可以尝试随机生成一个在 [Gamma] 中绑定为 [T]
    的标识符。

    我们用 [List.filter] 提取 [Gamma] 中所有类型为 [T] 的元素，然后对每个留下的
    [(a,T')] 返回名称 [a]，再用 [oneOf_] 组合子从该列表中随机挑选一个生成器。

    由于过滤后的列表可能为空，我们返回一个 [option]，并将 [ret None] 作为 [oneOf_]
    的默认元素。
 *)

Definition gen_typed_id_from_context (Gamma : context) (T : ty)
            : G (option id) :=
  oneOf_ (ret None)
         (List.map (fun '(x,T') => ret (Some x))
                   (List.filter (fun '(x,T') => T = T'?) Gamma)).

(** 我们还需要生成定型语境。 *)

(** 给定自然数 [n] 作为语境的大小，我们首先创建其定义域，即 [n] 个新标识符；
    接着利用前面派生的 [ty] 的 [Gen] 实例，用 [vectorOf] 生成 [n] 个任意类型；最后用
    [List.combine] 将定义域与值域配对，构成（基于列表的）映射。
*)

Definition gen_context (n : nat) : G context :=
  let domain := get_fresh_ids n [] in
  range <- vectorOf n arbitrary ;;
  ret (List.combine domain range).

(* ################################################################# *)
(** * 表达式 *)

(** 现在我们准备引入 TImp 中表达式的语法。原版 Imp 有两种不同的表达式类型，即算术表达式
    和布尔表达式，且变量只能取值于自然数。在 TImp 中，我们将变量扩展为也可取值于布尔值，
    并将表达式合并为单一类型 [exp]。 *)

Inductive exp : Type :=
  | EVar : id -> exp
  | ENum : nat -> exp
  | EPlus : exp -> exp -> exp
  | EMinus : exp -> exp -> exp
  | EMult : exp -> exp -> exp
  | ETrue : exp
  | EFalse : exp
  | EEq : exp -> exp -> exp
  | ELe : exp -> exp -> exp
  | ENot : exp -> exp
  | EAnd : exp -> exp -> exp.

(** 为了打印表达式，我们派生一个 [Show] 实例。 *)

QCDerive Show for exp.

(* ================================================================= *)
(** ** 带类型表达式 *)

(** 以下归纳关系刻画了具有特定类型的良型表达式。它非常直接，在变量情形下使用
    [bound_to] 来访问定型语境。 *)

Reserved Notation "Gamma '||-' e '\IN' T" (at level 40).

Inductive has_type : context -> exp -> ty -> Prop :=
| Ty_Var : forall x T Gamma,
    bound_to Gamma x T -> Gamma ||- EVar x \IN T
| Ty_Num : forall Gamma n,
    Gamma ||- ENum n \IN TNat
| Ty_Plus : forall Gamma e1 e2,
    Gamma ||- e1 \IN TNat -> Gamma ||- e2 \IN TNat ->
    Gamma ||- EPlus e1 e2 \IN TNat
| Ty_Minus : forall Gamma e1 e2,
    Gamma ||- e1 \IN TNat -> Gamma ||- e2 \IN TNat ->
    Gamma ||- EMinus e1 e2 \IN TNat
| Ty_Mult : forall Gamma e1 e2,
    Gamma ||- e1 \IN TNat -> Gamma ||- e2 \IN TNat ->
    Gamma ||- EMult e1 e2 \IN TNat
| Ty_True : forall Gamma, Gamma ||- ETrue \IN TBool
| Ty_False : forall Gamma, Gamma ||- EFalse \IN TBool
| Ty_Eq : forall Gamma e1 e2,
    Gamma ||- e1 \IN TNat -> Gamma ||- e2 \IN TNat ->
    Gamma ||- EEq e1 e2 \IN TBool
| Ty_Le : forall Gamma e1 e2,
    Gamma ||- e1 \IN TNat -> Gamma ||- e2 \IN TNat ->
    Gamma ||- ELe e1 e2 \IN TBool
| Ty_Not : forall Gamma e,
    Gamma ||- e \IN TBool ->  Gamma ||- ENot e \IN TBool
| Ty_And : forall Gamma e1 e2,
    Gamma ||- e1 \IN TBool -> Gamma ||- e2 \IN TBool ->
    Gamma ||- EAnd e1 e2 \IN TBool

where "Gamma '||-' e '\IN' T" := (has_type Gamma e T).

(** 尽管这套定型关系几乎完全是标准的，但关于 [Ty_Eq] 规则仍有一个设计选择。上面的
    [Ty_Eq] 构造子要求相等性检查的两个参数都是算术表达式（正如原版 Imp 中那样），这
    简化了本章余下部分的一些讨论。我们本也可以允许对布尔值进行相等性检查，这将作为
    本章末尾的一道习题。 *)

(** 同样地，我们需要为 TImp 的定型关系编写可判定实例。若你对具体证明细节不感兴趣，
    可以跳过直接看下一道习题，或者阅读本章后面关于如何自动派生这类实例的内容！ *)

(** 这个证明还需要一点额外的自动化。我们会遇到很多形如下式的假设：

   IH : forall (T : ty) (Gamma : context),
          ssrbool.decidable (Gamma ||- e1 \IN T)

    我们采用暴力方法，用 [TNat] 和 [TBool] 分别实例化这样的 [IH]，将它们解构，
    然后调用 [solve_sum]。

    [pose proof] 策略会在语境中引入一条新假设，而 [clear IH] 则将其移除，以免我们
    反复尝试相同的实例化。
*)

Ltac solve_inductives Gamma :=
  repeat (match goal with
      [ IH : forall _ _, _ |- _ ] =>
      let H1 := fresh "H1" in
      pose proof (IH TNat Gamma) as H1;
      let H2 := fresh "H2" in
      pose proof (IH TBool Gamma) as H2;
      clear IH;
      destruct H1; destruct H2; solve_sum
    end).

(** TImp 中的定型是可判定的：给定表达式 [e]、语境 [Gamma] 和类型 [T]，我们可以判定
    [has_type Gamma e T] 是否成立。 *)

#[export] Instance dec_has_type (e : exp) (Gamma : context) (T : ty)
  : Dec (Gamma ||- e \IN T).
Proof with solve_sum.
  constructor.
  generalize dependent Gamma.
  generalize dependent T.
  induction e; intros T Gamma; unfold ssrbool.decidable;
    try solve [destruct T; solve_sum];
    try solve [destruct T; solve_inductives Gamma].
  (* bound_to 的情况：*)
  destruct (dec_bound_to Gamma i T); destruct dec; solve_sum.
Defined.

(** **** 练习： 3 stars，标准 (arbitraryExp)

    为表达式派生 [Arbitrary]。为了观察它在生成【良型】表达式方面的表现，编写一条
    （平凡地）恒为真的条件性质 [cond_prop]，其前置条件为某个表达式是良型的。尝试用
    如下方式检查该性质：

    QuickChickWith (updMaxSize stdArgs 3) cond_prop.

    这一习语将所有生成器的最大大小参数设为 [3]，而非默认值（默认是更大的数，比如 10）。
    生成测试样例时，QuickChick 会从大小 0 开始，逐步增大直到达到最大大小，然后再重新
    开始。当你改变大小上限时会发生什么？ *)

(* 在这里填写

    [] *)

(* ================================================================= *)
(** ** 生成带类型表达式 *)

(** 与其先生成表达式再用 [has_type] 过滤，不如更聪明一些，直接为给定语境生成【良型】
    表达式。

    条件生成器通常返回 [option]，以便在内部做出错误选择时允许失败。例如，若我们想
    生成一个类型为 [TNat] 的表达式，并选择尝试通过生成变量来实现，则可能无法完成
    （比如语境为空或只绑定了布尔变量）。 *)

(** 要将两个形如 [G (option ...)] 的生成器串联起来，我们需要先执行第一个生成器，对其
    结果进行模式匹配，并在结果为 [Some] 时应用第二个生成器。 *)

Definition bindGenOpt {A B : Type}
             (gma : G (option A)) (k : A -> G (option B))
           : G (option B) :=
  ma <- gma ;;
  match ma with
  | Some a => k a
  | None => ret None
  end.

(** 这种模式非常常见，因此 QuickChick 为此引入了使用双箭头的显式单子式记法，需要
    显式导入才能使用。 *)

Import BindOptNotation.

(** 这就引出了我们的第一个有趣生成器：带类型表达式生成器。我们假定 [Gamma] 和 [T] 是
    生成过程的输入，同时使用 [size] 形参控制所生成表达式的深度（也就是说，我们将定义
    一个【带大小生成器|Sized Generator】）。 *)

(** 我们先从一个小得多的关系 [has_type_1]（只包含 [has_type] 的第一个构造子）入手，
    以演示如何从较小的部件逐步构建出复杂的带类型表达式生成器。 *)

Module TypePlayground1.

Inductive has_type : context -> exp -> ty -> Prop :=
  | Ty_Var : forall x T Gamma,
      bound_to Gamma x T -> has_type Gamma (EVar x) T.

End TypePlayground1.

(** 要生成满足 [has_type Gamma e T] 的 [e]，我们需要挑选它的一个构造子（这里只有一种
    选择），然后尝试通过生成更多内容来满足其前置条件。要满足 [Ty_Var]（给定 [Gamma]
    和 [T]），我们需要生成满足 [bound_to Gamma x T] 的 [x]。但我们已经有了这样的生成器！
    只需将结果包装在 [EVar] 中即可。 *)

Definition gen_typed_evar (Gamma : context) (T : ty) : G (option exp) :=
  x <-- gen_typed_id_from_context Gamma T;;
  ret (Some (EVar x)).

(** （注意，这里的 [ret] 是 [GOpt] 【单子|Monad】的 [ret]。） *)

(** 现在我们考虑一个扩展的定型关系，它在前一个关系的基础上加入了 [has_type] 中所有
    不递归要求 [has_type] 作为附加条件的构造子。这些构造子将构成最终生成器的
    【基本情况|Base Case】。 *)

Module TypePlayground2.

Inductive has_type : context -> exp -> ty -> Prop :=
| Ty_Var : forall x T Gamma,
    bound_to Gamma x T -> has_type Gamma (EVar x) T
| Ty_Num : forall Gamma n,
    has_type Gamma  (ENum n) TNat
| Ty_True : forall Gamma, has_type Gamma ETrue TBool
| Ty_False : forall Gamma, has_type Gamma EFalse TBool.

End TypePlayground2.

(** 我们已经可以用 [gen_typed_evar] 生成满足 [Ty_Var] 的值。至于其余规则，我们需要对
    输入 [T] 进行模式匹配，因为 [Ty_Num] 仅在 [T = TNat] 时可用，而 [Ty_True] 和
    [Ty_False] 仅在 [T = TBool] 时可用。 *)

Definition base' Gamma T : list (G (option exp)) :=
      gen_typed_evar Gamma T ::
      match T with
      | TNat  => [ n <- arbitrary;; ret (Some (ENum n))]
      | TBool => [ ret (Some ETrue) ; ret (Some EFalse) ]
      end.

(** 现在我们需要将一个（可选）生成器列表合并为单个生成器。我们可以用 [oneOf] 组合子
    （均匀选择），也可以用 [freq] 组合子（加上权重）。

    不过，这里我们引入一个名为 [backtrack] 的新组合子：

       backtrack : list (nat * GOpt ?A) -> GOpt ?A
*)

(** 与 [freq] 一样，[backtrack] 根据输入权重挑选一个生成器。但与 [freq] 不同的是，
    若选中的生成器失败（即产生 [None]），[backtrack] 会将其丢弃并另选一个，持续
    【回溯|Backtracking】直到某个生成器成功或耗尽所有可能。这样一来，我们的基本情况
    生成器就可以写成如下形式： *)

Definition base Gamma T :=
      (2, gen_typed_evar Gamma T) ::
      match T with
      | TNat  => [ (2, n <- arbitrary;; ret (Some (ENum n)))]
      | TBool => [ (1, ret (Some ETrue))
                 ; (1, ret (Some EFalse)) ]
      end.

Definition gen_has_type_2 Gamma T := backtrack (base Gamma T).

(** 为了演示如何处理递归规则，我们来看第三个子关系 [has_type_3]，它只包含变量和加法： *)

Module TypePlayground3.

Inductive has_type : context -> exp -> ty -> Prop :=
 | Ty_Var : forall x T Gamma,
     bound_to Gamma x T -> has_type Gamma (EVar x) T
 | Ty_Plus : forall Gamma e1 e2,
    has_type Gamma e1 TNat -> has_type Gamma e2 TNat ->
    has_type Gamma (EPlus e1 e2) TNat.

End TypePlayground3.

(** 涉及 [EPlus] 节点的定型导出式是二叉树，因此我们需要添加 [size] 参数以保证终止。
    基本情况（[Ty_Var3]）仍像之前一样用 [gen_typed_evar] 处理。非基本情况则可以在尝试
    生成 [Ty_Var3] 和尝试生成 [Ty_Plus3] 之间进行选择。对于后者，输入类型 [T] 必须是
    [TNat]，否则该规则不适用。这再一次引出了对 [T] 的模式匹配： *)

Fixpoint gen_has_type_3 size Gamma T : G (option exp) :=
  match size with
  | O => gen_typed_evar Gamma T
  | S size' =>
    backtrack
      ([ (1, gen_typed_evar Gamma T) ]
      ++ match T with
         | TNat =>
           [ (size, e1 <-- gen_has_type_3 size' Gamma TNat;;
                    e2 <-- gen_has_type_3 size' Gamma TNat;;
                    ret (Some (EPlus e1 e2))) ]
         | _ => []
         end)
  end.

(** 将以上各部分组合起来，我们就得到了完整的良型表达式生成器。 *)

Fixpoint gen_exp_typed_sized
            (size : nat) (Gamma : context) (T : ty)
       : G (option exp) :=
  let base := base Gamma T in
  let recs size' :=
    match T with
    | TNat =>
      [ (size, e1 <-- gen_exp_typed_sized size' Gamma TNat ;;
            e2 <-- gen_exp_typed_sized size' Gamma TNat ;;
            ret (Some (EPlus e1 e2)) )
      ; (size, e1 <-- gen_exp_typed_sized size' Gamma TNat ;;
            e2 <-- gen_exp_typed_sized size' Gamma TNat ;;
            ret (Some (EMinus e1 e2)) )
      ; (size, e1 <-- gen_exp_typed_sized size' Gamma TNat ;;
            e2 <-- gen_exp_typed_sized size' Gamma TNat ;;
            ret (Some (EMult e1 e2)))]
    | TBool =>
    [ (size, e1 <-- gen_exp_typed_sized size' Gamma TNat ;;
             e2 <-- gen_exp_typed_sized size' Gamma TNat ;;
             ret (Some (EEq e1 e2)) )
       ; (size, e1 <-- gen_exp_typed_sized size' Gamma TNat ;;
             e2 <-- gen_exp_typed_sized size' Gamma TNat ;;
             ret (Some (ELe e1 e2)) )
       ; (size, e1 <-- gen_exp_typed_sized size' Gamma TBool ;;
             ret (Some (ENot e1)))
       ; (size, e1 <-- gen_exp_typed_sized size' Gamma TBool ;;
             e2 <-- gen_exp_typed_sized size' Gamma TBool ;;
             ret (Some (EAnd e1 e2))) ]
    end in
  match size with
  | O =>
    backtrack base
  | S size' =>
    backtrack (base ++ recs size')
  end.

(** 编写这类复杂生成器时，最好配上一些测试，以验证生成器确实在产生我们期望的数据。
    例如，这里我们期望 [gen_exp_typed_sized] 总是返回良型表达式。

    我们可以用 [forAll] 来编码这一性质。 *)

Definition gen_typed_has_type :=
  let num_vars := 4 in
  let top_level_size := 3 in
  forAll (gen_context num_vars) (fun Gamma =>
  forAll arbitrary (fun T =>
  forAll (gen_exp_typed_sized top_level_size Gamma T) (fun me =>
  match me with
  | Some e => (has_type Gamma e T)?
  | None => false
  end))).

(* QuickChick gen_typed_has_type. *)

(* ################################################################# *)
(** * 值与状态 *)

(* ================================================================= *)
(** ** 值 *)

(** 在【《逻辑基础》】的原版 Imp 语言中，变量取值于自然数，因此状态只是从标识符到 [nat]
    的映射。既然现在我们希望扩展到也包含布尔值，就需要定义一个同时涵盖两者的 [value]
    类型。 *)

Inductive value := VNat : nat -> value | VBool : bool -> value.

QCDerive Show for value.

(** 我们还可以迅速为值定义定型关系、对应的 Dec 实例，以及针对给定类型的值生成器。 *)

Inductive has_type_value : value -> ty -> Prop :=
  | TyVNat  : forall n, has_type_value (VNat  n) TNat
  | TyVBool : forall b, has_type_value (VBool b) TBool.

#[export] Instance dec_has_type_value v T : Dec (has_type_value v T).
Proof. constructor; unfold ssrbool.decidable.
destruct v; destruct T; solve_sum.
Defined.

Definition gen_typed_value (T : ty) : G value :=
  match T with
  | TNat  => n <- arbitrary;; ret (VNat n)
  | TBool => b <- arbitrary;; ret (VBool b)
  end.

(* ================================================================= *)
(** ** 状态 *)

(** TImp 中的【状态|State】就是从标识符到值的映射。 *)

Definition state := Map value.

(** 我们引入一个归纳关系来刻画状态在语境下何时是良型的（即所有变量都映射到了类型恰当
    的值）。

    我们以逐元素的方式将其编码为归纳关系：空状态仅相对于空语境才是良型的，而非空状态
    必须将其表头标识符映射到类型恰当的值，且其表尾也必须同样是良型的。 *)

Inductive well_typed_state : context -> state -> Prop :=
| TS_Empty : well_typed_state map_empty map_empty
| TS_Elem  : forall x v T st Gamma,
    has_type_value v T -> well_typed_state Gamma st ->
    well_typed_state ((x,T)::Gamma) ((x,v)::st).

#[export] Instance dec_well_typed_state Gamma st : Dec (well_typed_state Gamma st).
Proof.
constructor; unfold ssrbool.decidable.
generalize dependent Gamma.
induction st; intros; destruct Gamma; solve_sum.
destruct a as [a v]; destruct p as [a' T].
destruct (@dec (a = a') _ ); solve_sum.
subst; specialize (IHst Gamma); destruct IHst; solve_sum.
destruct (dec_has_type_value v T); destruct dec; solve_sum.
Defined.

(** 要在给定语境 [Gamma] 下编写良型状态的生成器，我们使用 QuickChick 的组合子
    [sequenceGen : list (G A) -> G (list A)]，它接受一个生成器列表，并产生一个列表
    生成器。

    我们只需遍历（[map]）语境，为每个二元组 [(x,T)] 生成一个相应类型的任意值。随后，
    [sequenceGen] 组合子会将这些生成器依次串联起来，得到一个良型状态的生成器。 *)

Definition gen_well_typed_state (Gamma : context) : G state :=
  sequenceGen (List.map (fun '(x, T) =>
                           v <- gen_typed_value T;;
                           ret (x, v)) Gamma).

(* ################################################################# *)
(** * 求值 *)

(** 求值函数接受一个状态和一个表达式，返回一个可选值；若表达式在求值时遇到
    【动态类型错误|Dynamic Type Error】（例如试图对布尔值做加法），则结果可能为 [None]。 *)

Fixpoint eval (st : state) (e : exp) : option value :=
  match e with
  | EVar x => map_get st x
  | ENum n => Some (VNat n)
  | EPlus e1 e2 =>
    match eval st e1, eval st e2 with
    | Some (VNat n1), Some (VNat n2) => Some (VNat (n1 + n2))
    | _, _ => None
    end
  | EMinus e1 e2 =>
    match eval st e1, eval st e2 with
    | Some (VNat n1), Some (VNat n2) => Some (VNat (n1 - n2))
    | _, _ => None
    end
  | EMult e1 e2 =>
    match eval st e1, eval st e2 with
    | Some (VNat n1), Some (VNat n2) => Some (VNat (n1 * n2))
    | _, _ => None
    end
  | ETrue       => Some (VBool true  )
  | EFalse      => Some (VBool false )
  | EEq e1 e2 =>
    match eval st e1, eval st e2 with
    | Some (VNat n1), Some (VNat n2) => Some (VBool (n1 =? n2))
    | _, _ => None
    end
  | ELe e1 e2 =>
    match eval st e1, eval st e2 with
    | Some (VNat n1), Some (VNat n2) => Some (VBool (n1 <? n2))
    | _, _ => None
    end
  | ENot e =>
    match eval st e with
    | Some (VBool b) => Some (VBool (negb b))
    | _ => None
    end
  | EAnd e1 e2  =>
    match eval st e1, eval st e2 with
(* 我们在这里故意引入一个愚蠢的错误！ *)
    | Some (VBool b), Some (VNat n2) => Some (VBool (negb b))
(*  | Some (VBool b1), Some (VBool b2) => Some (VBool (andb b1 b2)) *)
    | _, _ => None
    end
  end.

(** 在后面的章节（[QuickChickTool]）中，我们将看到如何利用 QuickChick 引入这类
    【变异|Mutation】并自动进行检查。 *)

(** 【类型可靠性|Type Soundness】指出：若有一个类型为 [T] 的表达式 [e] 和一个良型状态
    [st]，则在 [st] 中对 [e] 求值绝不会失败。 *)

Definition isNone {A : Type} (m : option A) :=
  match m with
  | None => true
  | Some _ => false
  end.

Conjecture expression_soundness : forall Gamma st e T,
    well_typed_state Gamma st ->  Gamma ||- e \IN T ->
    isNone (eval st e) = false.

(** 为了测试这一性质，我们构造一个合适的【检查器|Checker】： *)

Definition expression_soundness_exec :=
  let num_vars := 4 in
  let top_level_size := 3 in
  forAll (gen_context num_vars)  (fun Gamma =>
  forAll (gen_well_typed_state Gamma) (fun st =>
  forAll arbitrary (fun T =>
  forAll (gen_exp_typed_sized 3 Gamma T) (fun me =>
  match me with
  | Some e => negb (isNone (eval st e))
  | _ => true
  end)))).

(* QuickChick expression_soundness_exec.

     ===>
       QuickChecking expression_soundness_exec
       [(1,TNat), (2,TNat), (3,TBool), (4,TNat)]
       [(1,VNat 0), (2,VNat 0), (3,VBool true), (4,VNat 0)]
       TBool
       Some EAnd (EAnd (EEq (EVar 4) (EVar 1)) (EEq (ENum 0) (EVar 4))) EFalse
       *** Failed after 8 tests and 0 shrinks. (0 discards)
*)
(** 错在哪里呢？看来我们需要做一点【缩减|Shrinking】！ *)

(* ================================================================= *)
(** ** 表达式的缩减 *)

(** 我们来看看若草率地使用表达式的默认缩减器会发生什么。 *)

QCDerive Shrink for exp.

Definition expression_soundness_exec_firstshrink :=
  let num_vars := 4 in
  let top_level_size := 3 in
  forAll (gen_context num_vars)  (fun Gamma =>
  forAll (gen_well_typed_state Gamma) (fun st =>
  forAll arbitrary (fun T =>
  forAllShrink (gen_exp_typed_sized 3 Gamma T) shrink (fun me =>
  match me with
  | Some e => negb (isNone (eval st e))
  | _ => true
  end)))).

(* QuickChick expression_soundness_exec_firstshrink.

     ===>
       QuickChecking expression_soundness_exec_firsttry
       [(1,TBool), (2,TNat), (3,TBool), (4,TBool)]
       [(1,VBool false), (2,VNat 0), (3,VBool true), (4,VBool false)]
       TBool
       Some EAnd (ENum 0) ETrue
       *** Failed after 28 tests and 7 shrinks. (0 discards)
*)

(** 表达式被缩减成了一个非良型表达式！由于它同样会导致检查器失败，QuickChick 会将其
    视为一次成功的缩减，尽管我们的生成器实际上不可能产生它，且它并不满足前置条件！一种
    解决办法是在检查器中检查前置条件，以过滤掉不合格的缩减结果，但这样做效率很低。 *)

(** 我们不仅要缩减表达式，还要在缩减的同时保持其类型不变！为此，直观上需要沿与编写
    生成器相反的思路行事：观察一个定型导出式，看看我们可以把其中哪些部分缩减成保持类型
    不变的更小部分，从而保持整个表达式的类型不变。

    和 [gen_exp_typed] 一样，我们将分步构建完整的缩减器。首先从缩减常量开始：

    - 若 [e = ENum x]（对某个 [x]），我们唯一能做的就是尝试缩减 [x]。
    - 若 [e = ETrue] 或 [e = EFalse]，我们可以把其中一个缩减为另一个。但请记住，我们
      不能两者都做，否则缩减会陷入死循环！这里我们选择将 [EFalse] 缩减为 [ETrue]。 *)

Definition shrink_base (e : exp) : list exp :=
  match e with
  | ENum n => map ENum (shrink n)
  | ETrue => []
  | EFalse => [ETrue]
  | _ => []
  end.

(** 下一种情况 [EVar] 必须考虑需要保持的类型 [T]。要缩减 [EVar]，我们固然可以尝试
    缩减其中的标识符，但通过缩减其自然数表示来缩减标识符意义不大。更好的做法是尝试将
    [EVar] 缩减为相应类型的常量。 *)

Definition shrink_evar (T : ty) (e : exp) : list exp :=
  match e with
  | EVar x =>
    match T with
    | TNat => [ENum 0]
    | TBool => [ETrue ; EFalse]
    end
  | _ => []
  end.

(** 最后，我们需要能够缩减递归情况。考虑 [EPlus e1 e2]：
      - 我们可以尝试（递归地）缩减 [e1] 或 [e2]，同时保持它们的 [TNat] 类型。
      - 我们可以尝试直接缩减为 [e1] 或 [e2]，因为它们的类型与 [EPlus e1 e2] 相同。 *)

(** 另一方面，考虑 [EEq e1 e2]：
      - 同样，我们可以递归地缩减 [e1] 或 [e2]。
      - 但我们不能直接缩减【为】[e1] 或 [e2]，因为它们的类型不同。
      - 为了加快缩减，我们还可以尝试将这类表达式直接缩减为布尔常量。 *)

Fixpoint shrink_rec (T : ty) (e : exp) : list exp :=
  match e with
  | EPlus e1 e2 =>
    e1 :: e2
       :: (List.map (fun e1' => EPlus e1' e2) (shrink_rec T e1))
       ++ (List.map (fun e2' => EPlus e1 e2') (shrink_rec T e2))
  | EEq e1 e2 =>
    ETrue :: EFalse
       :: (List.map (fun e1' => EEq e1' e2) (shrink_rec TNat e1))
       ++ (List.map (fun e2' => EEq e1 e2') (shrink_rec TNat e2))
  | _ => []
  end.

(** 将以上全部组合起来，就得到了如下的智能缩减器： *)

Fixpoint shrink_exp_typed (T : ty) (e : exp) : list exp :=
  match e with
  | EVar _ =>
    match T with
    | TNat => [ENum 0]
    | TBool => [ETrue ; EFalse]
    end
  | ENum _ => []
  | ETrue => []
  | EFalse => [ETrue]
  | EPlus e1 e2 =>
    e1 :: e2
       :: (List.map (fun e1' => EPlus e1' e2) (shrink_exp_typed T e1))
       ++ (List.map (fun e2' => EPlus e1 e2') (shrink_exp_typed T e2))
  | EMinus e1 e2 =>
    e1 :: e2 :: (EPlus e1 e2)
       :: (List.map (fun e1' => EMinus e1' e2) (shrink_exp_typed T e1))
       ++ (List.map (fun e2' => EMinus e1 e2') (shrink_exp_typed T e2))
  | EMult e1 e2 =>
    e1 :: e2 :: (EPlus e1 e2)
       :: (List.map (fun e1' => EMult e1' e2) (shrink_exp_typed T e1))
       ++ (List.map (fun e2' => EMult e1 e2') (shrink_exp_typed T e2))
  | EEq e1 e2 =>
    ETrue :: EFalse
       :: (List.map (fun e1' => EEq e1' e2) (shrink_exp_typed TNat e1))
       ++ (List.map (fun e2' => EEq e1 e2') (shrink_exp_typed TNat e2))
  | ELe e1 e2 =>
    ETrue :: EFalse :: (EEq e1 e2)
       :: (List.map (fun e1' => ELe e1' e2) (shrink_exp_typed TNat e1))
       ++ (List.map (fun e2' => ELe e1 e2') (shrink_exp_typed TNat e2))
  | ENot e =>
    ETrue :: EFalse :: e :: (List.map ENot (shrink_exp_typed T e))
  | EAnd e1 e2 =>
    ETrue :: EFalse :: e1 :: e2
       :: (List.map (fun e1' => EAnd e1' e2) (shrink_exp_typed TBool e1))
       ++ (List.map (fun e2' => EAnd e1 e2') (shrink_exp_typed TBool e2))
  end.

(** 正如我们对生成器所做的那样，我们也可以对缩减器进行合理性检查。在这里，当缩减器
    应用于给定类型的表达式时，其所有结果都应该具有相同的类型。 *)

Definition shrink_typed_has_type :=
  let num_vars := 4 in
  let top_level_size := 3 in
  forAll (gen_context num_vars) (fun Gamma =>
  forAll arbitrary (fun T =>
  forAll (gen_exp_typed_sized top_level_size Gamma T) (fun me =>
  match me with
  | Some e =>
    List.forallb (fun e' => (has_type Gamma e' T)?) (shrink_exp_typed T e)
  | _ => false
  end))).

(* QuickChick shrink_typed_has_type. *)

(* ================================================================= *)
(** ** 回到可靠性

    为了将缩减器提升到可选表达式上，QuickChick 提供了如下函数。 *)

Definition lift_shrink {A}
              (shr : A -> list A) (m : option A)
           : list (option A) :=
  match m with
  | Some x => List.map Some (shr x)
  | _ => []
  end.

(** 有了缩减器的助力，我们就能精准定位求值器 [EAnd] 分支中的错误。 *)

Definition expression_soundness_exec' :=
  let num_vars := 4 in
  let top_level_size := 3 in
  forAll (gen_context num_vars)  (fun Gamma =>
  forAll (gen_well_typed_state Gamma) (fun st =>
  forAll arbitrary (fun T =>
  forAllShrink (gen_exp_typed_sized 3 Gamma T)
               (lift_shrink (shrink_exp_typed T))
               (fun me =>
  match me with
  | Some e => negb (isNone (eval st e))
  | _ => true
  end)))).

(* QuickChick expression_soundness_exec'.

     ===>
        QuickChecking expression_soundness_exec'
        [(1,TNat), (2,TNat), (3,TNat), (4,TBool)]
        [(1,VNat 0), (2,VNat 0), (3,VNat 0), (4,VBool false)]
        TBool
        Some EAnd ETrue ETrue
        *** Failed after 8 tests and 1 shrinks. (0 discards)
*)

(* ################################################################# *)
(** * 良型程序 *)

(** 现在我们准备引入 TImp 的命令，它们与 Imp 中的命令完全相同。 *)

Inductive com : Type :=
  | CSkip  : com
  | CAsgn   : id  -> exp -> com
  | CSeq   : com -> com -> com
  | CIf    : exp -> com -> com -> com
  | CWhile : exp -> com -> com.

Notation "'SKIP'" :=
  CSkip.
Notation "x '::=' a" :=
  (CAsgn x a) (at level 60).
Notation "c1 ;;; c2" :=
  (CSeq c1 c2) (at level 80, right associativity).
Notation "'WHILE' b 'DO' c 'END'" :=
  (CWhile b c) (at level 80, right associativity).
Notation "'TEST' c1 'THEN' c2 'ELSE' c3 'FI'" :=
  (CIf c1 c2 c3) (at level 80, right associativity).

QCDerive Show for com.

(** （当然，自动派生的 [Show] 实例并不会使用这些记法！） *)

(** 现在我们可以定义命令在给定语境下何谓良型。有趣的情况是 [TAsgn] 和
    [TIf]/[TWhile]。前者确保被赋值变量的类型与表达式的类型相同；后者则要求条件表达式
    确实是布尔表达式。
 *)

Inductive well_typed_com : context -> com -> Prop :=
  | TSkip : forall Gamma, well_typed_com Gamma CSkip
  | TAsgn  : forall Gamma x e T,
      bound_to Gamma x T ->
      Gamma ||- e \IN T ->
      well_typed_com Gamma (CAsgn x e)
  | TSeq  : forall Gamma c1 c2,
      well_typed_com Gamma c1 -> well_typed_com Gamma c2 ->
      well_typed_com Gamma (CSeq c1 c2)
  | TIf : forall Gamma b c1 c2,
      Gamma ||- b \IN TBool ->
      well_typed_com Gamma c1 -> well_typed_com Gamma c2 ->
      well_typed_com Gamma (CIf b c1 c2)
  | TWhile : forall Gamma b c,
      Gamma ||- b \IN TBool -> well_typed_com Gamma c ->
      well_typed_com Gamma (CWhile b c).

(* ================================================================= *)
(** ** 良型命令的可判定实例 *)

(** 下面几个引理和一个自定义策略将有助于可判定性证明…… *)

Lemma bind_deterministic Gamma x (T1 T2 : ty) :
  bound_to Gamma x T1 -> bound_to Gamma x T2 ->
  T1 = T2.
Proof.
  destruct T1; destruct T2; intros H1 H2; eauto;
    inversion H1; inversion H2; congruence.
Qed.

Lemma has_type_deterministic Gamma e (T1 T2 : ty) :
  has_type e Gamma T1 -> has_type e Gamma T2 ->
  T1 = T2.
Proof.
  destruct T1; destruct T2; intros H1 H2; eauto;
    inversion H1; inversion H2; subst; eauto; try congruence;
  inversion H7; subst;
    eapply bind_deterministic; eauto.
Qed.

Ltac solve_det :=
  match goal with
  | [ H1 : bound_to _ _ ?T1 ,
      H2 : bound_to _ _ ?T2 |- _ ] =>
    assert (T1 = T2) by (eapply bind_deterministic; eauto)
  | [ H1 : has_type _ _ ?T1 ,
      H2 : has_type _ _ ?T2 |- _ ] =>
    assert (T1 = T2) by (eapply bind_deterministic; eauto)
  end.

(** 下面给出该定型关系的暴力判定过程（它相当于一个简单的类型检查器）。 *)

#[export] Instance dec_well_typed_com (Gamma : context) (c : com)
  : Dec (well_typed_com Gamma c).
Proof with eauto.
  constructor. unfold ssrbool.decidable.
  induction c; solve_sum.
  - destruct (dec_bound_to Gamma i TNat); destruct dec;
    destruct (dec_has_type e Gamma TNat); destruct dec;
    destruct (dec_bound_to Gamma i TBool); destruct dec;
    destruct (dec_has_type e Gamma TBool); destruct dec; solve_sum;
    try solve_det; try congruence;
    right; intro Contra; inversion Contra; subst; clear Contra;
    try solve_det; try congruence;
    destruct T; eauto.
  - destruct IHc1; destruct IHc2; subst; eauto; solve_sum.
  - destruct IHc1; destruct IHc2; subst; eauto; solve_sum.
    destruct (dec_has_type e Gamma TBool); destruct dec; solve_sum.
  - destruct IHc;
    destruct (dec_has_type e Gamma TBool); destruct dec; solve_sum.
Qed.

(** **** 练习： 4 stars，标准 (arbitrary_well_typed_com)

    为给定语境 [Gamma] 下的良型程序编写一个生成器和一个缩减器。编写一些恰当的合理性
    检查，并确保它们给出预期结果。 *)

(* 在这里填写

    [] *)

(** 为了完成 TImp 的测试之旅，下面给出一个在给定状态下对命令求值的（有错的？？）求值
    函数。为了确保终止，我们加入了一个【燃料|Fuel】参数：若它降为零，则返回
    [OutOfGas]，表示我们无法确定若继续求值下去，求值会成功、失败还是发散。 *)

Inductive result :=
| Success : state -> result
| Fail : result
| OutOfGas : result.

Fixpoint ceval (fuel : nat) (st : state) (c : com) : result :=
  match fuel with
  | O => OutOfGas
  | S fuel' =>
    match c with
    | SKIP =>
        Success st
    | x ::= e =>
        match eval st e with
        | Some v => Success (map_set st x v)
        | _ => Fail
        end
    | c1 ;;; c2 =>
        match ceval fuel' st c1 with
        | Success st' =>  ceval fuel' st' c2
        | _ => Fail
        end
    | TEST b THEN c1 ELSE c2 FI =>
      match eval st b with
      | Some (VBool b) =>
        ceval fuel' st (if b then c1 else c2)
      | _ => Fail
      end
    | WHILE b DO c END =>
      match eval st b with
      | Some (VBool b') =>
        if b'
          then ceval fuel' st (c ;;; WHILE b DO c END)
          else Success st
      | _ => Fail
      end
    end
  end.

Definition isFail r :=
  match r with
  | Fail => true
  | _ => false
  end.

(** 【类型可靠性】：良型命令绝不会失败。 *)

Conjecture well_typed_state_never_stuck :
  forall Gamma st, well_typed_state Gamma st ->
  forall c, well_typed_com Gamma c ->
  forall fuel, isFail (ceval fuel st c) = false.

(** **** 练习： 4 stars，标准 (well_typed_state_never_stuck)

    为上述性质编写一个检查器，找出其中的错误并加以修复。 *)

(* 在这里填写 *)

(** **** 练习： 4 stars，标准 (ty_eq_polymorphic)

    在 [has_type] 关系中，我们只允许对算术表达式进行相等性检查。请引入一条额外的
    定型规则，允许对布尔值也进行相等性检查：

    | Ty_Eq : forall Gamma e1 e2,
        Gamma ||- e1 \IN TBool -> Gamma ||- e2 \IN TBool ->
        Gamma ||- EEq e1 e2 \IN TBool

    请确保同时更新求值关系以比较布尔值，并相应更新生成器和缩减器，以便为上述有错的
    性质找到反例。

    提示：在更新缩减器时，你需要确定参与相等比较的两个表达式的类型。[has_type] 的
    [Dec] 实例将会派上用场。
*)

(* ################################################################# *)
(** * 再论自动化 *)

(** QuickChick 正处于非常活跃的开发阶段。我们的愿景是让它自动化测试中绝大多数繁琐的
    部分，同时保留完全的可定制性。

    在本案例研究的最后，我们简要演示它目前已经能够做到的一些事情。 *)

(** 回顾 [has_type_value] 性质及其对应的生成器：

  Inductive has_type_value : value -> ty -> Prop :=
    | TyVNat  : forall n, has_type_value (VNat  n) TNat
    | TyVBool : forall b, has_type_value (VBool b) TBool.

  Definition gen_typed_value (T : ty) : G value :=
    match T with
    | TNat  => n <- arbitrary;; ret (VNat n)
    | TBool => b <- arbitrary;; ret (VBool b)
    end.

    QuickChick 包含一种派生机制，能够【自动】生成这类生成器，即用于生成满足归纳定义
    性质的数据结构的生成器！ *)

QCDerive ArbitrarySizedSuchThat for (fun v => has_type_value v T).
(** ===>
  GenSizedSuchThathas_type_value is defined. *)

(** 让我们仔细看看它生成了什么（经过了适当重命名与重新排版）。 *)

Print GenSizedSuchThathas_type_value.
(**
     ===>
       GenSizedSuchThathas_type_value = fun T : ty =>
       {| arbitrarySizeST :=
          let fix aux_arb (size0 : nat) (T : ty) {struct size0}
                : G (option value) :=
            match size0 with
            | 0 => backtrack [(1, match T with
                                  | TBool => ret None
                                  | TNat => n <- arbitrary;;
                                            ret (Some (VNat n))
                                  end)
                             ;(1, match T with
                                  | TBool => b <- arbitrary;;
                                             ret (Some (VBool b)))
                                  | TNat => ret None
                                  end)]
            | S _ => backtrack [(1, match T with
                                    | TBool => ret None
                                    | TNat => n <- arbitrary;;
                                              ret (Some (VNat n))
                                    end)
                               ;(1, match T with
                                    | TBool => b <- arbitrary;;
                                               ret (Some (VBool b)))
                                    | TNat => ret None
                                    end)]
            end in
            fun size0 : nat => aux_arb size0 T |}

       : forall T : ty,
           GenSizedSuchThat value
               (fun v => has_type_value v T)
*)

(** 这相当于 [gen_typed_value] 生成器的一个略显冗长的版本，但最终结果实际上具有完全
    相同的分布！ *)

(** 此外，QuickChick 还能自动派生 DecOpt 实例以及正确性证明！ *)

QCDerive DecOpt for (has_type_value v T).

Print DecOpthas_type_value.

(* 关于这是如何实现的更多信息，请参阅 PLDI '22 论文
   [Computing Correctly with Inductive Relations]。 *)

(* ================================================================= *)
(** ** 用于生成的（更多）类型类 *)

(** QuickChick 提供了一些类型类，用于自动化生成满足谓词的数据。 *)

Module GenSTPlayground.

(** 一个接受大小参数的变体，…… *)

Class GenSizedSuchThat (A : Type) (P : A -> Prop) :=
  { arbitrarySizeST : nat -> G (option A) }.

(** ……一个不带大小参数的变体，…… *)

Class GenSuchThat (A : Type) (P : A -> Prop) :=
  { arbitraryST : G (option A) }.

(** ……便捷的记法，…… *)

(*
Notation "'genST' x" := (@arbitraryST _ x _) (at level 70).
 *)

(** ……以及两者之间的强制转换： *)

#[export] Instance GenSuchThatOfBounded (A : Type) (P : A -> Prop)
         (H : GenSizedSuchThat A P)
  : GenSuchThat A P :=
  { arbitraryST := sized arbitrarySizeST }.

End GenSTPlayground.

(* ================================================================= *)
(** ** 使用「SuchThat」类型类 *)

(** QuickChick 现在可以（巧妙地）利用【类型类解析|Typeclass Resolution】机制施展一点
    黑魔法： *)

Conjecture conditional_prop_example :
  forall (x y : nat), x = y -> x = y.

(* QuickChick conditional_prop_example.

  ==>
    QuickChecking conditional_prop_example
    +++ Passed 10000 tests (0 discards)
*)

(** 注意这里的「0 discards」：这意味着 QuickChick 正在使用生成满足 [x = y] 的 [x]
    与 [y] 的生成器！ *)

(* ################################################################# *)
(** * 致谢 *)

(** 本章内容的第一版是与 Nicolas Koh 合作开发的。 *)

(* 2026-12-11 18:12 *)
