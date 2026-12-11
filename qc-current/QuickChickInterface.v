(** * QuickChickInterface: QuickChick 参考手册 *)

From QuickChick Require Import QuickChick.
From Stdlib Require Import ZArith Strings.Ascii Strings.String.

From ExtLib.Structures Require Import Functor Applicative.

(** QuickChick 提供了大量【组合子|Combinator】与【记法|Notation】，用于编写
    【基于性质的测试|Property-Based Testing】中的随机测试。本文件记录了
    QuickChick 完整的公共接口（即模块类型 [QuickChickSig]）。 *)

Module Type QuickChickSig.

(* ################################################################# *)
(** * [Show] 类型类 *)

(** [Show] 【类型类|Typeclass】允许将测试用例打印为字符串。

    Class Show (A : Type) : Type :=
      {
        show : A -> string
      }.
*)

(** 以下为部分基本类型的 [Show] 实例： *)
#[export] Declare Instance showNat    : Show nat.
#[export] Declare Instance showBool   : Show bool.
#[export] Declare Instance showZ      : Show Z.
#[export] Declare Instance showString : Show string.

#[export] Declare Instance showList :
  forall {A : Type} `{Show A}, Show (list A).
#[export] Declare Instance showPair :
  forall {A B : Type} `{Show A} `{Show B}, Show (A * B).
#[export] Declare Instance showOpt :
  forall {A : Type} `{Show A}, Show (option A).
#[export] Declare Instance showEx :
  forall {A} `{Show A} P, Show ({x : A | P x}).

(** 为自定义数据类型定义 [Show] 实例时，有时需要换行以获得更清晰的打印效果。
    [nl] 即为换行符的简写。 *)
Definition nl : string := String (ascii_of_nat 10) EmptyString.

(* ################################################################# *)
(** * 生成器 *)

(* ================================================================= *)
(** ** 基本类型 *)

(** [RandomSeed] 表示伪随机序列中的某个特定起点。 *)
Parameter RandomSeed : Type.

(** [G A] 是类型为 [A] 的随机【生成器|Generator】的类型。 *)
Parameter G : Type -> Type.

(** 使用大小参数（表示所生成 [A] 的最大深度的自然数）和随机种子运行生成器。 *)
Parameter run  : forall {A : Type}, G A -> nat -> RandomSeed -> A.

(** 生成器的语义是其所有可能结果的集合。 *)
Parameter semGen : forall {A : Type} (g : G A), set A.
Parameter semGenSize : forall {A : Type} (g : G A) (size : nat), set A.


(* ================================================================= *)
(** ** 结构组合子 *)

(** 生成器同时也是多个通用类型类的实例。在 [coq-ext-lib] 的
    [ExtLib.Structures] 库中，[Monad]、[Functor]、[Applicative]、
    [Foldable] 与 [Traversable] 模块提供了许多实用的生成器组合子。 *)

#[export] Declare Instance Monad_G : Monad G.
#[export] Declare Instance Functor_G : Functor G.
#[export] Declare Instance Applicative_G : Applicative G.

(** [(G (option --))] 【单子|Monad】的绑定操作变体，适用于串联可能失败或
    【回溯|Backtracking】的生成器。 *)
Parameter bindGenOpt : forall {A B : Type},
    G (option A) -> (A -> G (option B)) -> G (option B).

(* ================================================================= *)
(** ** 基本生成器组合子 *)

(** 给定类型 [A] 的生成器 [g]，[listOf] 与 [vectorOf] 组合子可构造 [list A]
    的生成器：[listOf g] 生成任意长度的列表（可能为空），而 [vectorOf n g]
    生成固定长度 [n] 的列表。 *)
Parameter listOf : forall {A : Type}, G A -> G (list A).
Parameter vectorOf : forall {A : Type}, nat -> G A -> G (list A).

(** [elems_ a l] 根据列表 [l] 和默认元素 [a] 构造生成器。若 [l] 非空，则
    生成器从 [l] 中均匀随机选取一个元素；否则始终产生 [a]。 *)
Parameter elems_ : forall {A : Type}, A -> list A -> G A.

(** 与 [elems_] 类似，[oneOf_ g l] 并非从 [A] 的列表中选取，而是在 [l] 为空
    时返回 [g]；否则从 [l] 中均匀随机选取一个 [A] 的生成器。 *)
Parameter oneOf_ : forall {A : Type}, G A -> list (G A) -> G A.

(** 我们也可以按非均匀分布选取生成器。若 [l] 为空，则 [freq_ g l] 返回 [g]；
    否则从 [l] 中选取生成器，其中二元组的第一个字段表示选中第二个字段的权重。
    例如，[freq_ z [(2, x); (3, y)]] 选中 [x] 的概率为 40%%，选中 [y] 的概率
    为 60%%。 *)
Parameter freq_ :
  forall {A : Type}, G A -> list (nat * G A) -> G A.

(** 依次尝试所有生成器，直到某个生成器返回 [Some] 值，或所有生成器都已失败一次
    并返回 [None]。生成器按权重随机选取（与 [frequency] 类似），且每个生成器
    至多运行一次。 *)
Parameter backtrack :
  forall {A : Type}, list (nat * G (option A)) -> G (option A).

(** 在内部，[G] 单子隐藏了一个可供生成器访问的 [size] 参数。[sized] 组合子
    提供对该参数的访问，而 [resize] 组合子用于设置它。 *)
Parameter sized : forall {A: Type}, (nat -> G A) -> G A.
Parameter resize : forall {A: Type}, nat -> G A -> G A.

(** 采用生成并测试的方式生成满足前置条件的数据。 *)
Parameter suchThatMaybe :
  forall {A : Type}, G A -> (A -> bool) -> G (option A).
Parameter suchThatMaybeOpt :
  forall {A : Type}, G (option A) -> (A -> bool) -> G (option A).

(** [elems_]、[oneOf_] 与 [freq_] 组合子均接收默认值，仅在列表参数为空时
    使用（正常情况下不应发生）。[QcDefaultNotation] 子模块公开了不带下划线
    的记法以隐藏这一默认值。
*)

Module QcDefaultNotation.

  (** [elems] 是不带默认参数的 [elems_] 简写。 *)
  Notation " 'elems' [ x ] " :=
    (elems_ x (cons x nil)) : qc_scope.
  Notation " 'elems' [ x ; y ] " :=
    (elems_ x (cons x (cons y nil))) : qc_scope.
  Notation " 'elems' [ x ; y ; .. ; z ] " :=
    (elems_ x (cons x (cons y .. (cons z nil) ..))) : qc_scope.

  (** [oneOf] 是不带默认参数的 [oneOf_] 简写。 *)
  Notation " 'oneOf' [ x ] " :=
    (oneOf_ x (cons x nil)) : qc_scope.
  Notation " 'oneOf' [ x ; y ] " :=
    (oneOf_ x (cons x (cons y nil))) : qc_scope.
  Notation " 'oneOf' [ x ; y ; .. ; z ] " :=
    (oneOf_ x (cons x (cons y .. (cons z nil) ..))) : qc_scope.

  (** [freq] 是不带默认参数的 [freq_] 简写。 *)
  Notation " 'freq' [ x ] " :=
    (freq_ x (cons x nil)) : qc_scope.
  Notation " 'freq' [ ( n , x ) ; y ] " :=
    (freq_ x (cons (n, x) (cons y nil))) : qc_scope.
  Notation " 'freq' [ ( n , x ) ; y ; .. ; z ] " :=
    (freq_ x (cons (n, x) (cons y .. (cons z nil) ..))) : qc_scope.

End QcDefaultNotation.

(** QuickChick 早期版本使用 [elements]、[oneof] 与 [frequency] 作为对应
    组合子的带默认参数版本。为采用更一致的命名方案，这些名称现已弃用。
*)

(* ================================================================= *)
(** ** 从区间中选取 *)

(** 上述组合子支持通过枚举和提升生成元素。然而，对于数值数据类型，我们有时希望
    直接从区间中选取，而无需列出所有可能的值。

    同时，我们也期望随机函数能够选出给定区间内的每一个元素。这一性质编码在
    [ChoosableFromInterval] 类型类中。 *)

(** QuickChick 为若干可从区间选取的有序数据类型提供了实例，包括 [nat] 与
    [Z]，并使用标准库中的序关系。 *)
#[export] Declare Instance ChooseNat : ChoosableFromInterval nat Nat.le.
#[export] Declare Instance ChooseZ : ChoosableFromInterval Z Z.le.

(** [choose l r] 生成介于 [l] 与 [r] 之间的值（包含两端点）。若 [r < l]，则
    会触发运行时错误。 *)
Parameter choose :
  forall {A : Type} {le} `{ChoosableFromInterval A le}, (A * A) -> G A.

(* ================================================================= *)
(** ** [Gen] 与 [GenSized] 类型类 *)

(** [GenSized] 与 [Gen] 是其实例可被随机生成的类型类。更具体地说，[GenSized]
    依赖于一个接受自然数（指示输出大小）并返回生成器的函数。

    Class GenSized (A : Type) := { arbitrarySized : nat -> G A }.
    Class Gen (A : Type) := { arbitrary : G A }.
*)

(** 给定 [GenSized] 的实例，可借助 [sized] 函数自动将其转换为 [Gen] 实例。 *)
#[export] Declare Instance GenOfGenSized {A} `{GenSized A} : Gen A.

(** 以下为生成器的若干基本实例： *)
#[export] Declare Instance genBoolSized : GenSized bool.
#[export] Declare Instance genNatSized  : GenSized nat.
#[export] Declare Instance genZSized    : GenSized Z.

#[export] Declare Instance genListSized :
  forall {A : Type} `{GenSized A}, GenSized (list A).
#[export] Declare Instance genList :
  forall {A : Type} `{Gen A}, Gen (list A).
#[export] Declare Instance genOption :
  forall {A : Type} `{Gen A}, Gen (option A).
#[export] Declare Instance genPairSized :
  forall {A B : Type} `{GenSized A} `{GenSized B}, GenSized (A*B).
#[export] Declare Instance genPair :
  forall {A B : Type} `{Gen A} `{Gen B}, Gen (A * B).

(* ================================================================= *)
(** ** 满足归纳谓词的数据生成器 *)

(** 正如 QuickChick 为类型 [A] 的生成器提供 [GenSized] 与 [Gen] 类型类一样，
    它也为满足谓词 [P : A -> Prop] 的受限生成器提供了对应变体，确保所有生成
    的值均满足 [P]。由于无法保证一定存在这样的 [A]，这类生成器是偏的。

     Class GenSizedSuchThat (A : Type) (P : A -> Prop) :=
       {
         arbitrarySizeST : nat -> G (option A)
       }.

     Class GenSuchThat (A : Type) (P : A -> Prop) :=
       {
         arbitraryST : G (option A)
       }.
*)

(** 例如，若某语言具有定型关系 [has_type : exp -> type -> Prop]，则给定类型
    [T] 作为输入，你可以编写（或如后文所述自动推导）一个
    [GenSizedSuchThat (fun e => has_type e T)] 实例，用于生成类型为 [T] 的
    表达式。

    通过此类实例调用 [arbitraryST] 时，需按如下方式显式应用 [@arbitraryST]：

    @arbitraryST _ (fun e => has_type e T) _

    其中第一个占位符是表达式类型 [exp]，第二个占位符是待推导的实际实例。

    为避免繁琐写法，QuickChick 还提供了便捷记法，调用时只需给出约束生成的谓词
    [P]，类型类约束将自动推导。 *)

(*
Notation "'genST' x" := (@arbitraryST _ x _) (at level 70).
 *)

(* ################################################################# *)
(** * 缩减 *)

(* ================================================================= *)
(** ** [Shrink] 类型类 *)

(** [Shrink] 是一个提供将较大元素【缩减|Shrinking】为较小元素操作的类型类，
    使 QuickChick 在发现错误时能够搜索极小【反例|Counterexample】。

    Class Shrink (A : Type) :=
      {
        shrink : A -> list A
      }.
*)

(** 部分基本数据类型的默认【缩减器|Shrinker】： *)
#[export] Declare Instance shrinkBool : Shrink bool.
#[export] Declare Instance shrinkNat : Shrink nat.
#[export] Declare Instance shrinkZ : Shrink Z.

#[export] Declare Instance shrinkList {A : Type} `{Shrink A} : Shrink (list A).
#[export] Declare Instance shrinkPair {A B} `{Shrink A} `{Shrink B} : Shrink (A * B).
#[export] Declare Instance shrinkOption {A : Type} `{Shrink A} : Shrink (option A).

(* ================================================================= *)
(** ** [Arbitrary] 类型类 *)

(** [Arbitrary] 类型类将生成与缩减合二为一。

    Class Arbitrary (A : Type) `{Gen A} `{Shrink A}.
*)

(* ================================================================= *)
(** ** 生成器类型类层次结构 *)

(**
                            GenSized
                               |
                               |
                              Gen   Shrink
                                \    /
                                 \  /
                               Arbitrary
*)

(** 若某类型同时具有 [Gen] 与 [Shrink] 实例，则它会自动获得一个 [Arbitrary]
    实例。 *)
#[export] Declare Instance ArbitraryOfGenShrink :
  forall {A} `{Gen A} `{Shrink A}, Arbitrary A.

(* ################################################################# *)
(** * 检查器 *)

(* ================================================================= *)
(** ** 基本定义 *)

(** [Checker] 是 QuickChick 性质的不透明类型。 *)
Parameter Checker : Type.

(** [Checkable] 类型类表示我们可以检查类型 [A]。

    Class Checkable (A : Type) : Type :=
      {
        checker : A -> Checker
      }.
*)

(** 布尔【检查器|Checker】总是通过或总是失败。 *)
#[export] Declare Instance testBool : Checkable bool.

(** 单元检查器总是被丢弃（即它表示一次无效测试）。例如，它用于实现「蕴含检查器」
    组合子 [==>]。 *)
#[export] Declare Instance testUnit : Checkable unit.

(** 给定可打印类型 [A] 的生成器，构造一个 [Checker]。 *)
Parameter forAll :
  forall {A prop : Type} `{Checkable prop} `{Show A}
         (gen : G A)  (pf : A -> prop), Checker.

(** [forAll] 的变体，提供所生成值属于该生成器语义集合的证据。（此类证据在构造
    依值类型数据时很有用，例如有界整数。） *)
Parameter forAllProof :
  forall {A prop : Type} `{Checkable prop} `{Show A}
         (gen : G A)  (pf : forall (x : A), semGen gen x -> prop), Checker.

(** 给定可打印类型 [A] 的生成器与缩减器，构造一个 [Checker]。 *)
Parameter forAllShrink :
  forall {A prop : Type} `{Checkable prop} `{Show A}
         (gen : G A) (shrinker : A -> list A) (pf : A -> prop), Checker.

(** 将 [A] 的（[Show]、[Gen]、[Shrink]）实例提升为函数 [A -> prop] 的
    [Checker]。正是它使我们可以直接编写（例如对示例性质 [foo := fun x => x >? 0]）
    [QuickChick foo]，而非 [QuickChick (forAllShrink arbitrary shrink foo)]。 *)
#[export] Declare Instance testFun :
  forall {A prop : Type} `{Show A} `{Arbitrary A} `{Checkable prop},
    Checkable (A -> prop).

(** 类似地提升积类型。 *)
#[export] Declare Instance testProd :
  forall {A : Type} {prop : A -> Type} `{Show A} `{Arbitrary A}
         `{forall x : A, Checkable (prop x)},
    Checkable (forall (x : A), prop x).

(** 通过实例化为 [nat] 来提升多态函数。:-) *)
#[export] Declare Instance testPolyFun :
  forall {prop : Type -> Type} `{Checkable (prop nat)},
    Checkable (forall T, prop T).

(* ================================================================= *)
(** ** 检查器组合子 *)

(** 若性质失败，则打印指定的字符串。 *)
Parameter whenFail :
  forall {prop : Type} `{Checkable prop} (str : string), prop -> Checker.

(** 记录对某性质应当失败的预期，即若所有测试均成功，则该性质视为失败。 *)
Parameter expectFailure :
  forall {prop: Type} `{Checkable prop} (p: prop), Checker.

(** 收集所有测试中的统计信息。 *)
Parameter collect :
  forall {A prop : Type} `{Show A} `{Checkable prop} (x : A),
    prop -> Checker.

(** 设置失败原因。只有保留该标签的缩减才被视为有效。 *)
Parameter tag :
  forall {prop : Type} `{Checkable prop} (t : string), prop -> Checker.

(** 构造检查器列表的合取或析取。 *)
Parameter conjoin : forall (l : list Checker), Checker.
Parameter disjoin : forall (l : list Checker), Checker.

(** 为条件性质定义检查器。无效的生成输入（即前件失败的输入）将被丢弃。 *)
Parameter implication :
  forall {prop : Type} `{Checkable prop} (b : bool) (p : prop), Checker.

(** 蕴含的记法。由于它与其他库中的许多记法冲突，因此单独置于独立模块中。注意，
    该模块也包含了上述生成器组合子的记法，以避免用户需要导入两个模块。
 *)
Module QcNotation.
  Export QcDefaultNotation.

  Notation "x ==> y" :=
    (implication x y) (at level 55, right associativity)
    : Checker_scope.
End QcNotation.

(* ################################################################# *)
(** * 可判定性 *)

(* ================================================================= *)
(** ** [Dec] 类型类

    基于 ssreflect 的 [decidable] 定义的【可判定性|Decidability】类型类。

     Class Dec (P : Prop) : Type := { dec : decidable P }.
*)

(** 【可判定|Decidable】性质是可检查的（[Checkable]）。 *)
#[export] Declare Instance testDec {P} `{H : Dec P} : Checkable P.

(** 逻辑组合子实例。 *)
#[export] Declare Instance Dec_neg {P} {H : Dec P} : Dec (~ P).
#[export] Declare Instance Dec_conj {P Q} {H : Dec P} {I : Dec Q} : Dec (P /\ Q).
#[export] Declare Instance Dec_disj {P Q} {H : Dec P} {I : Dec Q} : Dec (P \/ Q).

(** 将可判定命题强制转换为 [bool] 的便捷记法。 *)
Notation "P '?'" := (match (@dec P _) with
                     | left _ => true
                     | right _ => false
                     end) (at level 100).

(* ================================================================= *)
(** ** [Dec_Eq] 类型类 *)

(**
     Class Dec_Eq (A : Type) :=
       {
         dec_eq : forall (x y : A), decidable (x = y)
       }.
*)

(** [Dec] 的自动化与转换。 *)
#[export] Declare Instance Eq__Dec {A} `{H : Dec_Eq A} (x y : A) : Dec (x = y).

(** 由于判定相等性是测试中非常常见的需求，QuickChick 提供了一个可用于定义形如
    [Dec (x = y)] 实例的【策略|Tactic】。
*)
(**
     Ltac dec_eq.
*)

(** QuickChick 还将常见的可判定实例提升至 [Dec] 类型类。 *)
#[export] Declare Instance Dec_eq_bool (x y : bool) : Dec (x = y).
#[export] Declare Instance Dec_eq_nat (m n : nat) : Dec (m = n).
#[export] Declare Instance Dec_eq_opt (A : Type) (m n : option A)
`{_ : forall (x y : A), Dec (x = y)} : Dec (m = n).
#[export] Declare Instance Dec_eq_prod (A B : Type) (m n : A * B)
`{_ : forall (x y : A), Dec (x = y)}
`{_ : forall (x y : B), Dec (x = y)}
: Dec (m = n).
#[export] Declare Instance Dec_eq_list (A : Type) (m n : list A)
`{_ : forall (x y : A), Dec (x = y)} : Dec (m = n).

#[export] Declare Instance Dec_ascii (m n : Ascii.ascii) : Dec (m = n).
#[export] Declare Instance Dec_string (m n : string) : Dec (m = n).

(* ################################################################# *)
(** * 自动实例推导 *)

(** QuickChick 支持为简单类型自动推导【类型类实例|Typeclass Instance】：

       Derive <class> for T.

    其中 [<class>] 必须是 [GenSized]、[Shrink]、[Arbitrary] 或 [Show] 之一，
    且 [T] 必须是归纳定义的数据类型（可类比 Haskell/OCaml）。

    若要一次推导多个类型类，可写作：

       Derive (<class>,...,<class>) for T.
*)

(** QuickChick 还支持自动推导满足归纳关系形式前置条件的生成器：

     Derive ArbitrarySizedSuchThat for (fun x => P x1 ... x .... xn).

    <P> 必须是归纳定义的关系。
    <x> 是待生成的项。
    <x1...xn> 是（隐式全称量化的）变量名。
*)

(** QuickChick 甚至支持自动推导所生成之生成器的正确性证明！更多内容可参阅：

    - 关于为一大类归纳关系推导 QuickChick 生成器的论文：
      {https://lemonidas.github.io/pdf/GeneratingGoodGenerators.pdf}

    - Leo 的博士学位论文：
      {https://lemonidas.github.io/pdf/Leo-PhD-Thesis.pdf}

    - examples/DependentTest.v

*)

(* ################################################################# *)
(** * 顶层命令与设置 *)

(** QuickChick 提供了一系列顶层命令，用于对生成器采样、测试性质以及推导实用的
    类型类实例。 *)

(** [Sample] 命令用于对生成器采样。实参 [g] 的类型需为 [G A]，其中 [A] 为可打印
    类型。

    Sample g.
*)

(** 主测试命令 [QuickChick] 用于运行测试。实参 [prop] 必须属于某个 [Checkable]
    实例的类型。

     QuickChick prop.
*)

(** QuickChick 使用参数记录来定制执行行为。 *)
Record Args :=
  MkArgs
    {
      (* 重新执行一次测试。 *)
      (* 默认值：None *)
      replay     : option (RandomSeed * nat);
      (* 要运行的最大成功测试次数。 *)
      (* 默认值：10000 *)
      maxSuccess : nat;
      (* 允许的最大丢弃次数。 *)
      (* 默认值：20000 *)
      maxDiscard : nat;
      (* 终止前最多执行的缩减次数。 *)
      (* 默认值：1000 *)
      maxShrinks : nat;
      (* 待生成项的最大大小（深度）。 *)
      (* 默认值：7 *)
      maxSize    : nat;
      (* 详细输出开关。注：目前作用不大…… *)
      (* 默认值：true。 *)
      chatty     : bool
    }.

(** 建议覆写提取常量，而非直接更新记录体。

   Extract Constant defNumTests    => "10000".
   Extract Constant defNumDiscards => "(2 * defNumTests)".
   Extract Constant defNumShrinks  => "1000".
   Extract Constant defSize        => "7".
*)

(* ################################################################# *)
(** * [quickChick] 命令行工具 *)

(** QuickChick 附带一个命令行工具，支持以下功能：
      - 测试的批量处理、编译与执行
      - 【变异测试|Mutation Testing】
      - 测试与【变异体|Mutant】的分节组织

    以感叹号开头的注释对 QuickChick 命令行工具解析器具有特殊含义，用于标识测试、
    节或变异体。 *)

(* ================================================================= *)
(** ** 测试注解 *)

(** 测试注解就是包裹在带感叹号注释中的 [QuickChick] 命令：

    (*! QuickChick prop. *)

   只有按此方式注解的测试才会被处理，且仅允许使用性质名称。 *)

(* ================================================================= *)
(** ** 变异体注解 *)

(** 变异体注解由 4 个部分组成。首先是标识变异体起始的注解 [(*! *)]，紧随其后的
    是实际代码。接着可以包含一个可选注解（位于双感叹号注释中），用于指定变异体
    名称。最后，在普通注解注释中添加一系列变异。每个变异体都应能在语法上替换原
    代码。

    (*! *)
    Normal code
    (*!! mutant-name *)
    (*! mutant 1 *)
    (*! mutant 2 *)
    ... etc ...
*)

(* ================================================================= *)
(** ** 分节注解 *)

(** 为更好地组织大型开发项目，我们可以将不同的测试与变异体按节分组。分节注解是
    单条定义节起始位置的注解（该节持续至下一节或文件末尾）：

      (*! Section section-name *)

    也可以可选地附带 extends 子句：

      (*! Section section-name *)(*! extends other-section-name *)

   这表示当前定义的节同时包含 [other-section-name] 中的所有测试与变异体。
*)

(* ================================================================= *)
(** ** 命令行工具选项 *)

(** 可向 QuickChick 命令行工具传递以下选项：
    - [-s <section>]：指定要测试哪一节的性质与变异体
    - [-v]：用于调试的详细模式
    - [-failfast]：一旦检测到问题立即停止
    - [-color]：在兼容 ANSI 的终端上启用彩色输出
    - [-cmd <command>]：当编译当前目录的命令并非 [make] 时，指定所用的编译命令
    - [-top <name>]：指定顶层逻辑模块的名称，应与 [_CoqProject] 中的 [-Q] 或
      [-R] 指令一致，默认为 [Top]
    - [-ocamlbuild <args>]：编译提取代码时需传递给 ocamlbuild 的任意参数（例如
      需链接的库）
    - [-nobase]：传入此选项以跳过基础变异体的测试
    - [-m <number>]：传入此选项以仅测试具有指定编号的变异体
    - [-tag <name>]：传入此选项以仅测试具有指定标签的变异体
    - [-include <name>]：指定编译时需包含的文件
    - [-exclude <names>]：指定编译时需排除的文件，必须作为最后一个参数传入
*)

End QuickChickSig.

(* 2026-12-11 18:12 *)
