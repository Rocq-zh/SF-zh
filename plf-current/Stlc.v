(** * Stlc: 简单类型 Lambda-演算 *)

(** 【简单类型 Lambda-演算|Simply Typed Lambda-Calculus】（STLC）
     是一个微型核心演算，体现了【函数抽象|Functional Abstraction】
     这一关键概念。该概念几乎在每种实际编程语言中都以某种形式
     （函数、过程、方法等）出现。

     我们将完全沿用上一章的模式，形式化该演算的语法、小步语义与
     定型规则，以及其主要性质（可进性与保型性）。
     新的技术挑战来自【变量绑定|Variable Binding】与
     【替换|Substitution】机制，处理它们需要费些功夫。 *)

(** STLC 位于著名的【Lambda 立方|Lambda Cube】
     （又称【Barendregt 立方|Barendregt Cube】）的左下前角。
     该立方直观展示了可添加到这一简单核心上的三组特性：

                               Calculus of Constructions
      type operators +--------+
                     /|       /|
                    / |      / |
     polymorphism +--------+  |
                  |  |     |  |
                  |  +-----|--+
                  | /      | /
                  |/       |/
                  +--------+ dependent types
                STLC

     在立方中自下而上移动对应于添加【多态类型|Polymorphic Types】，
     如 [forall X, X -> X]。【仅】添加多态即可得到
     著名的 Girard-Reynolds 演算 System F。

     自前向后移动对应于添加【类型算子|Type Operators】，
     如 [list]。

     自左向右移动对应于添加【依值类型|Dependent Types】，
     如 [forall n, array-of-size n]。

     背面右上角结合了全部三种特性，称为【构造演算|Calculus of Constructions】。
     它最早由 Coquand 与 Huet 研究，
     构成了 Rocq 逻辑的基础。 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From Stdlib Require Import Strings.String.
From PLF Require Import Maps.
From PLF Require Import Smallstep.
Set Default Goal Selector "!".

(* ################################################################# *)
(** * 概览 *)

(** STLC 建立在某组【基本类型|Base Types】之上：
     布尔值、数字、字符串等。基本类型的确切选择并不重要。
     无论我们怎么选，语言的定义及其理论性质都是一样的。
     所以为简洁起见，我们暂且只用 [Bool]。
     下一章我们将看到如何添加更多基本类型。
     后续章节则会用二元组、记录体、子类型和可变状态等
     其他有用构造来丰富纯 STLC。

     从布尔常量与条件语句出发，我们添加三种成分：
         - 变量
         - 函数抽象
         - 应用

     由此得到下列抽象语法构造子
     （先用非形式化 BNF 记号写出，下文再将其形式化）。

       t ::= x                         (variable)
           | \x:T,t                    (abstraction)
           | t1 t2                     (application)
           | true                      (constant true)
           | false                     (constant false)
           | if t1 then t2 else t3     (conditional)
*)
(** 函数抽象 [\x:T,t] 中的 [\] 符号通常写作希腊字母
     「lambda」（演算由此得名）。变量 [x] 称为函数的
     【参数|Parameter】；项 [t] 是它的【函数体|Body】。
     注解 [:T] 指明该函数可接受的实参类型。 *)

(** 若你在别处见过 lambda-演算记号，可能会疑惑
     为何此处将抽象写作 [\x:T,t] 而非通常的「[\x:T.t]」。
     原因是某些与 Rocq 交互的用户界面用句点将文件分隔成
     「句子」，再分别传给 Rocq 顶层。 *)

(** 一些示例：

      - [\x:Bool, x]

        布尔值的恒等函数。

      - [(\x:Bool, x) true]

        布尔值的恒等函数，应用于布尔值 [true]。

      - [\x:Bool, if x then false else true]

        布尔值的「否定」函数。

      - [\x:Bool, true]

        将任意（布尔值）参数都映射为 [true] 的常量函数。 *)

(**
      - [\x:Bool, \y:Bool, x]

        接受两个布尔值并返回第一个的双参数函数。 *)

(** （与 Rocq 一样，lambda-演算中的双参数函数
     其实是一个单参数函数，其函数体也是单参数函数。） *)

(**   - [(\x:Bool, \y:Bool, x) false true]

        接受两个布尔值并返回第一个的双参数函数，
        应用于布尔值 [false] 与 [true]。 *)

(** （与 Rocq 一样，应用是左结合的；也即，
     这个表达式被解析为 [((\x:Bool, \y:Bool, x) false) true]。） *)

(**
      - [\f:Bool->Bool, f (f true)]

        一个高阶函数，接受一个从布尔值到布尔值的
        【函数】 [f] 作为参数，先将 [f] 应用于 [true]，
        再将 [f] 应用于所得结果。

      - [(\f:Bool->Bool, f (f true)) (\x:Bool, false)]

        同一个高阶函数，应用于恒为 [false] 的函数。 *)

(** 正如最后几个示例所示，STLC 是一门支持【高阶|Higher-Order】
     函数的语言：我们可以写出接受其他函数作为参数的函数、
     返回其他函数作为结果的函数，或者两者兼有。

     STLC 不提供任何用于定义【有名】函数的原始语法，
     也即所有函数都是「匿名的」。我们将在
     [MoreStlc] 一章中看到，添加有名函数很容易；
     实际上，底层的命名与绑定机制完全相同。

     STLC 的【类型|Type】包括 [Bool]（涵盖布尔常量 [true]、
     [false] 以及产生布尔值的复杂计算）和【箭头类型|Arrow Types】
     （涵盖函数）。

      T ::= Bool
          | T -> T
*)
(**
    例如：

      - [\x:Bool, false] 有类型 [Bool->Bool]

      - [\x:Bool, x] 有类型 [Bool->Bool]

      - [(\x:Bool, x) true] 有类型 [Bool]

      - [\x:Bool, \y:Bool, x] 有类型 [Bool->Bool->Bool]
                              （即 [Bool -> (Bool->Bool)]）

      - [(\x:Bool, \y:Bool, x) false] 有类型 [Bool->Bool]

      - [(\x:Bool, \y:Bool, x) false true] 有类型 [Bool] *)

(* ################################################################# *)
(** * 语法 *)

(** 我们接下来形式化 STLC 的语法。 *)

Module STLC.

(* ================================================================= *)
(** ** 类型 *)

Inductive ty : Type :=
  | Ty_Bool  : ty
  | Ty_Arrow : ty -> ty -> ty.

(* ================================================================= *)
(** ** 项 *)

Inductive tm : Type :=
  | tm_var   : string -> tm
  | tm_app   : tm -> tm -> tm
  | tm_abs   : string -> ty -> tm -> tm
  | tm_true  : tm
  | tm_false : tm
  | tm_if    : tm -> tm -> tm -> tm.

(** 我们需要一些记号魔法来建立具体语法，
    正如在 [Imp] 一章中所做的那样…… *)

Declare Scope stlc_scope.
Delimit Scope stlc_scope with stlc.
Open Scope stlc_scope.

Declare Custom Entry stlc_ty.
Declare Custom Entry stlc_tm.

Notation "x" := x (in custom stlc_ty at level 0, x global) : stlc_scope.

Notation "<{{ x }}>" := x (x custom stlc_ty).

Notation "( t )" := t (in custom stlc_ty at level 0, t custom stlc_ty) : stlc_scope.
Notation "S -> T" := (Ty_Arrow S T) (in custom stlc_ty at level 99, right associativity) : stlc_scope.

Notation "$( t )" := t (in custom stlc_ty at level 0, t constr) : stlc_scope.

Notation "'Bool'" := Ty_Bool (in custom stlc_ty at level 0) : stlc_scope.
Notation "'if' x 'then' y 'else' z" :=
  (tm_if x y z) (in custom stlc_tm at level 200,
                    x custom stlc_tm,
                    y custom stlc_tm,
                    z custom stlc_tm at level 200,
                    left associativity).
Notation "'true'"  := true (at level 1).
Notation "'true'"  := tm_true (in custom stlc_tm at level 0).
Notation "'false'"  := false (at level 1).
Notation "'false'"  := tm_false (in custom stlc_tm at level 0).

(** 我们将类型写在 [<{{ ... }}>] 括号中： *)

Check <{{ Bool }}>.
Check <{{ Bool -> Bool }}>.
Check <{{ (Bool -> Bool) -> Bool }}>.

Notation "$( x )" := x (in custom stlc_tm at level 0, x constr, only parsing) : stlc_scope.
Notation "x" := x (in custom stlc_tm at level 0, x constr at level 0) : stlc_scope.
Notation "<{ e }>" := e (e custom stlc_tm at level 200) : stlc_scope.
Notation "( x )" := x (in custom stlc_tm at level 0, x custom stlc_tm) : stlc_scope.

Notation "x y" := (tm_app x y) (in custom stlc_tm at level 10, left associativity) : stlc_scope.
Notation "\ x : t , y" :=
  (tm_abs x t y) (in custom stlc_tm at level 200, x global,
                     t custom stlc_ty,
                     y custom stlc_tm at level 200,
                     left associativity).
Coercion tm_var : string >-> tm.
Arguments tm_var _%_string.

Definition x : string := "x".
Definition y : string := "y".
Definition z : string := "z".
Hint Unfold x : core.
Hint Unfold y : core.
Hint Unfold z : core.

(** 这些记号定义的要点在于，我们可以将 STLC 项
     写在 [<{ .. }>] 括号中（与 Imp 命令的写法类似），
     将 STLC 类型写在 [<{{ .. }}>] 括号中。

     和以前一样，我们可以用 [$(..)] 「转义」到任意 Rocq 记号。
 *)

(** 项则写在 [<{ .. }>] 括号中： *)

(** 示例…… *)

Notation idB :=
  <{ \x:Bool, x }>.

Notation idBB :=
  <{ \x:Bool->Bool, x }>.

Notation idBBBB :=
  <{ \x: (Bool->Bool)->(Bool->Bool), x}>.

Notation k := <{ \x:Bool, \y:Bool, x }>.

Notation notB := <{ \x:Bool, if x then false else true }>.

(** 注意，抽象 [\x:T,t]（形式化地是 [tm_abs x T t]）
     总是带有其参数类型 [T] 的注解。
     这与 Rocq（以及 ML、Haskell 等其他函数式语言）不同，
     后者通过【类型推导|Type Inference】补全缺失的注解。
     我们这里完全不考虑类型推导。 *)

(** （我们把这些写成 [Notation] 而非 [Definition]，
     是为了让 [auto] 更容易处理。） *)

(* ################################################################# *)
(** * 操作语义 *)

(** 为了定义 STLC 项的小步语义，我们像往常一样
     先定义值的集合。接着，我们定义【自由变量】与【替换】
     这两个关键概念，它们用于应用表达式的归约规则。
     最后，我们给出小步关系本身。 *)

(* ================================================================= *)
(** ** 值 *)

(** 要定义 STLC 的值，我们有几种情形要考虑。

    首先，对语言的布尔部分而言情况很清楚：
    [true] 与 [false] 是仅有的值。
    [if] 表达式永远不是值。 *)

(** 其次，应用不是值：它表示一个函数正被应用于某个参数，
    显然还有工作要做。 *)

(** 第三，对抽象而言我们有两种选择：

      - 我们可以规定 [\x:T, t] 仅当 [t] 是值时才是值；
        也即，在尚不知会传入何种实参的前提下，
        函数体已尽可能完成归约。

      - 或者我们可以规定 [\x:T, t] 总是值，无论 [t] 是否为值；
        换句话说，归约止于抽象。

    Gallina 中常见的表达式求值方式采用第一种方案；
    例如，

         Compute (fun x:bool => 3 + 4)

    产生：

         fun x:bool => 7

    但 Gallina 在这方面相当不寻常。多数函数式编程语言
    采用第二种方案：仅当函数实际应用于实参时，
    才开始归约其函数体。

    这里我们也采用第二种方案。 *)

Inductive value : tm -> Prop :=
  | v_abs : forall x T2 t1,
      value <{\x:T2, t1}>
  | v_true :
      value <{true}>
  | v_false :
      value <{false}>.

Hint Constructors value : core.

(** 最后，我们必须考虑何谓【完整】的程序。

    直观地说，「完整的程序」不能引用任何未定义的变量。
    我们很快会看到如何定义 STLC 项中的【自由】变量。
    因此，完整的程序是【闭合】的；也即，它不含自由变量。

    （反过来，可能含自由变量的项常被称作【开项】。） *)

(** 既然我们选择不在抽象下归约，就不必担心变量是否为值。
    我们总是「由外向内」地归约程序，
    所以 [step] 关系总是处理闭合项。 *)

(* ================================================================= *)
(** ** 替换 *)

(** 现在我们来到 STLC 的核心：用一个项替换另一个项中
    某变量的操作。下文将用它来定义函数应用的操作语义，
    其中需要将实参项替换到函数体中对应的形参位置。
    例如，我们将

       (\x:Bool, if x then true else x) false

    归约到

       if false then true else false

    做法是在函数体中将形参 [x] 替换为 [false]。

    一般而言，我们需要将给定项 [s] 替换到另一项 [t]
    中变量 [x] 的出现处。非形式化地，这写作 [ [x:=s]t ]，
    读作「在 [t] 中把 [x] 替换为 [s]」。 *)

(** 一些示例：

      - [[x:=true] (if x then true else false)]
           产生 [if true then true else false]

      - [[x:=true] x] 产生 [true]

      - [[x:=true] (if x then x else y)] 产生 [if true then true else y]

      - [[x:=true] y] 产生 [y]

      - [[x:=true] false] 产生 [false]（空替换）

      - [[x:=true] (\y:Bool, if y then x else false)]
           产生 [\y:Bool, if y then true else false]

      - [[x:=true] (\y:Bool, x)] 产生 [\y:Bool, true]

      - [[x:=true] (\y:Bool, y)] 产生 [\y:Bool, y]

      - [[x:=true] (\x:Bool, x)] 产生 [\x:Bool, x]

    最后一个示例很关键：在 [\x:Bool, x] 中把 [x] 替换为
    [true] 【不会】 产生 [\x:Bool, true]！
    原因是 [\x:Bool, x] 函数体中的 [x] 被该抽象【绑定】了：
    它是一个全新的局部名称，只是恰好与某个全局名称 [x] 同名。 *)

(** 非形式化的定义如下……

       [x:=s]x               = s
       [x:=s]y               = y                     if x <> y
       [x:=s](\x:T, t)       = \x:T, t
       [x:=s](\y:T, t)       = \y:T, [x:=s]t         if x <> y
       [x:=s](t1 t2)         = ([x:=s]t1) ([x:=s]t2)
       [x:=s]true            = true
       [x:=s]false           = false
       [x:=s](if t1 then t2 else t3) =
                       if [x:=s]t1 then [x:=s]t2 else [x:=s]t3
*)

(** ……以及形式化的： *)

Reserved Notation "'[' x ':=' s ']' t" (in custom stlc_tm at level 5, x global, s custom stlc_tm,
      t custom stlc_tm at next level, right associativity).

Fixpoint subst (x : string) (s : tm) (t : tm) : tm :=
  match t with
  | tm_var y =>
      if String.eqb x y then s else t
  | <{\y:T, t1}> =>
      if String.eqb x y then t else <{\y:T, [x:=s] t1}>
  | <{t1 t2}> =>
      <{[x:=s] t1 [x:=s] t2}>
  | <{true}> =>
      <{true}>
  | <{false}> =>
      <{false}>
  | <{if t1 then t2 else t3}> =>
      <{if [x:=s] t1 then [x:=s] t2 else [x:=s] t3}>
  end

where "'[' x ':=' s ']' t" := (subst x s t) (in custom stlc_tm).

(** 【技术注记】：若用于替换另一项中变量的项 [s] 本身
    也可能含自由变量，则替换的定义会更加棘手。 *)

(** 这里有一个示例，说明若替换【开】项，事情会如何变得更棘手。
    用上面简单的替换定义，把开项

      s = \x:Bool, r

    替换到项

      t = \r:Bool, z

    中的自由变量 [z]。这里 [s] 中的 [r] 是对某个全局资源的
    【自由】引用，而 [t] 开头的 [r] 是绑定变量。
    我们会得到

      \r:Bool, \x:Bool, r

    其中 [s] 里对 [r] 的自由引用被 [t] 开头的绑定子
    「捕获」了。 *)

(** 为何这很糟糕？因为它违背了「绑定变量的命名无关紧要」
    这一原则。例如，若我们将 [t] 中的绑定变量改名，比如令

      t' = \w:Bool, z

    则 [[z:=s]t'] 为

      \w:Bool, \x:Bool, r

    它的行为与在原项 [t] 中替换所得的结果

      [z:=s]t = \r:Bool, \x:Bool, r

    并不相同。也就是说，在 [t] 中给绑定变量改名
    会改变 [t] 在上述简单替换下的行为。
    因此在那种设定下替换会更复杂，
    但幸运的是我们的 STLC 变体没有这个问题。 *)

(** 关于这一问题的更多讨论，
     参见例如 [Aydemir 2008] (in Bib.v)。 *)

(** 幸运的是，我们这里只关心在【闭合】项上定义 [step] 关系。
    闭合项是指像 [\x:Bool, x] 这样、对其出现的每个变量
    都包含绑定子的项。由此便可绕开这一额外复杂性；
    但在形式化更丰富的语言时必须处理它。 *)
(** **** 练习： 3 stars，标准 (substi_correct)

    我们上面给出的定义使用 Rocq 的 [Fixpoint] 功能
    将替换定义为一个【函数】。反过来，假设我们想将替换
    定义为归纳【关系】 [substi]。
    我们已给出 [Inductive] 声明头和其中一个构造子作为开始。
    你的任务是补全其余构造子，并证明你定义的关系
    与上面给出的函数一致。 *)

Inductive substi (s : tm) (x : string) : tm -> tm -> Prop :=
  | s_var1 :
      substi s x (tm_var x) s
  (* 在这里填写 *)
.

Hint Constructors substi : core.

Theorem substi_correct : forall s x t t',
  <{ [x:=s]t }> = t' <-> substi s x t t'.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 归约 *)

(** STLC 的小步归约关系沿用此前见过的模式。
    直观地说，要归约一个函数应用，我们先归约其左侧（函数），
    直至成为抽象；再归约其右侧（实参），直至成为值；
    最后在抽象的函数体中，将该实参替换到绑定变量位置。
    这最后一条规则非形式化地写作

      (\x:T,t12) v2 --> [x:=v2] t12

    传统上称作【beta 归约|Beta-Reduction】。 *)

(**
                              value v
                       -----------------------                      (ST_AppAbs)
                       (\x:T,t) v --> [x:=v]t

                              t1 --> t1'
                           ----------------                           (ST_App1)
                           t1 t2 --> t1' t2

                              value v1
                              t2 --> t2'
                           ----------------                           (ST_App2)
                           v1 t2 --> v1 t2'
*)
(** ……还有条件语句的通常规则：

                    --------------------------------               (ST_IfTrue)
                    (if true then t1 else t2) --> t1

                    ---------------------------------              (ST_IfFalse)
                    (if false then t1 else t2) --> t2

                             t1 --> t1'
      --------------------------------------------------------     (ST_If)
      (if t1 then t2 else t3) --> (if t1' then t2 else t3)
*)

(** 这是【传值调用|Call-by-Value】归约：要归约应用
    [(t1 t2)]，我们
      - 先把 [t1] 归约到值：一个函数 [\x:T,t]
      - 再把参数 [t2] 归约到值 [v]
      - 最后通过在函数体 [t] 中把绑定变量 [x]
        替换为 [v] 来归约应用本身。 *)

(** 形式化地： *)

Reserved Notation "t '-->' t'" (at level 40).

Inductive step : tm -> tm -> Prop :=
  | ST_AppAbs : forall x T t v,
         value v ->
         <{(\x:T, t) v}> --> <{ [x:=v]t }>
  | ST_App1 : forall t1 t1' t2,
         t1 --> t1' ->
         <{t1 t2}> --> <{t1' t2}>
  | ST_App2 : forall v1 t2 t2',
         value v1 ->
         t2 --> t2' ->
         <{v1 t2}> --> <{v1  t2'}>
  | ST_IfTrue : forall t1 t2,
      <{if true then t1 else t2}> --> t1
  | ST_IfFalse : forall t1 t2,
      <{if false then t1 else t2}> --> t2
  | ST_If : forall t1 t1' t2 t3,
      t1 --> t1' ->
      <{if t1 then t2 else t3}> --> <{if t1' then t2 else t3}>

where "t '-->' t'" := (step t t').

Hint Constructors step : core.

Notation multistep := (multi step).
Notation "t1 '-->*' t2" := (multistep t1 t2) (at level 40).

(* ================================================================= *)
(** ** 示例 *)

(** 示例：

      (\x:Bool->Bool, x) (\x:Bool, x) -->* \x:Bool, x

    即

      idBB idB -->* idB
*)

Lemma step_example1 :
  <{idBB idB}> -->* idB.
Proof.
  eapply multi_step.
  - apply ST_AppAbs.
    apply v_abs.
  - simpl.
    apply multi_refl.  Qed.

(** 示例：

      (\x:Bool->Bool, x) ((\x:Bool->Bool, x) (\x:Bool, x))
            -->* \x:Bool, x

    即

      (idBB (idBB idB)) -->* idB.
*)

Lemma step_example2 :
  <{idBB (idBB idB)}> -->* idB.
Proof.
  eapply multi_step.
  - apply ST_App2.
    + auto.
    + apply ST_AppAbs. auto.
  - eapply multi_step.
    + apply ST_AppAbs. simpl. auto.
    + simpl. apply multi_refl.  Qed.

(** 示例：

      (\x:Bool->Bool, x)
         (\x:Bool, if x then false else true)
         true
            -->* false

    即

       (idBB notB) true -->* false.
*)

Lemma step_example3 :
  <{idBB notB true}> -->* <{false}>.
Proof.
  eapply multi_step.
  - apply ST_App1. apply ST_AppAbs. auto.
  - simpl. eapply multi_step.
    + apply ST_AppAbs. auto.
    + simpl. eapply multi_step.
      * apply ST_IfTrue.
      * apply multi_refl.  Qed.

(** 示例：

      (\x:Bool -> Bool, x)
         ((\x:Bool, if x then false else true) true)
            -->* false

    即

      idBB (notB true) -->* false.

    （注意这个项实际上不能通过类型检查；即便如此，
    我们仍可以问它如何归约。）
*)

Lemma step_example4 :
  <{idBB (notB true)}> -->* <{false}>.
Proof.
  eapply multi_step.
  - apply ST_App2; auto.
  - eapply multi_step.
    + apply ST_App2; auto.
      apply ST_IfTrue.
    + eapply multi_step.
      * apply ST_AppAbs. auto.
      * simpl. apply multi_refl.  Qed.

(** 我们可以使用 [Smallstep] 一章中定义的
    [normalize] 策略来简化这些证明。 *)

Lemma step_example1' :
  <{idBB idB}> -->* idB.
Proof. normalize.  Qed.

Lemma step_example2' :
  <{idBB (idBB idB)}> -->* idB.
Proof. normalize. Qed.

Lemma step_example3' :
  <{idBB notB true}> -->* <{false}>.
Proof. normalize.  Qed.

Lemma step_example4' :
  <{idBB (notB true)}> -->* <{false}>.
Proof. normalize.  Qed.

(** **** 练习： 2 stars，标准 (step_example5)

    试着在使用与不使用 [normalize] 两种情况下都做一遍。 *)

Lemma step_example5 :
       <{idBBBB idBB idB}>
  -->* idB.
Proof.
  (* 在这里填写 *) Admitted.

Lemma step_example5_with_normalize :
       <{idBBBB idBB idB}>
  -->* idB.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * 定型 *)

(** 接下来我们考虑 STLC 的定型关系，
    它旨在防止归约卡住。 *)

(** 例如，下列两个 STLC 项都是卡住的：
    [if \x:Bool,x then true else false]
    （我们把函数当作布尔值来分支）
    以及 [true false]（我们把布尔值当作函数来应用）。 *)

(* ================================================================= *)
(** ** 语境 *)

(** 虽然我们主要关心将闭合项 [t] 与其类型 [T]
    关联的二元关系 [|-- t \in T]，但仍需略作泛化，
    才能让定义顺利成立。

    考虑检查 [\x:T11,t12] 是否具有类型 [T11->T12]。
    直观地说，我们需要检查 [t12] 是否具有类型 [T12]。
    然而，我们已经移除了绑定子 [\x]，所以 [x] 可能在
    [t12] 中自由出现（也即 [t12] 可能是【开】的）。
    在检查 [t12] 是否具有类型 [T12] 的同时，
    我们必须记住 [x] 具有类型 [T11]，以便处理 [x]
    的这些自由出现。类似地，[t12] 本身也可能包含抽象。
    对它们的函数体做类型检查时，
    可能需要查找更多自由变量的声明类型。

    为追踪这些信息，我们向关系中添加第三个成分：
    一个【定型语境|Typing Context】[Gamma]。
    它记录项中可能自由出现的变量的类型。
    也即，Gamma 是从变量到类型的偏映射。

    新的【定型判断|Typing Judgment】写作 [Gamma |-- t \in T]，
    非形式化地读作「在 [t] 中自由变量的类型
    由 [Gamma] 指定的前提下，项 [t] 具有类型 [T]」。

    仿照 [Maps] 一章的记号，我们还用 [x |-> T ; Gamma]
    表示「更新偏映射 [Gamma]，使其将 [x] 映射到 [T]」。

    有了这些细化，我们就可以给出定型关系的
    非形式化与形式化规约了。
*)

Definition context := partial_map ty.

(* ================================================================= *)
(** ** 定型关系 *)

(**
                            Gamma x = T1
                          ------------------                             (T_Var)
                          Gamma |-- x \in T1

                      x |-> T2 ; Gamma |-- t1 \in T1
                      ------------------------------                     (T_Abs)
                       Gamma |-- \x:T2,t1 \in T2->T1

                        Gamma |-- t1 \in T2->T1
                          Gamma |-- t2 \in T2
                         ----------------------                          (T_App)
                         Gamma |-- t1 t2 \in T1

                         -----------------------                         (T_True)
                         Gamma |-- true \in Bool

                         ------------------------                       (T_False)
                         Gamma |-- false \in Bool

    Gamma |-- t1 \in Bool    Gamma |-- t2 \in T    Gamma |-- t3 \in T
    -----------------------------------------------------------------    (T_If)
                  Gamma |-- if t1 then t2 else t3 \in T

    我们可以把三元关系 [Gamma |-- t \in T] 读作：
    「在 Gamma 中的假设下，项 [t] 具有类型 [T]。」 *)

(** 在形式化构建中，我们将这一判断写在 [<{ .. }>] 括号中，
     由下列记号约定引入。 *)



Notation "x '|->' v ';' m " := (update m x v)
  (in custom stlc_tm at level 0, x constr at level 0, v  custom stlc_ty, right associativity) : stlc_scope.

Notation "x '|->' v " := (update empty x v)
  (in custom stlc_tm at level 0, x constr at level 0, v custom stlc_ty) : stlc_scope.

Notation "'empty'" := empty (in custom stlc_tm) : stlc_scope.

Reserved Notation "<{ Gamma '|--' t '\in' T }>"
            (at level 0, Gamma custom stlc_tm at level 200, t custom stlc_tm, T custom stlc_ty).

Inductive has_type : context -> tm -> ty -> Prop :=
  | T_Var : forall Gamma x T1,
      Gamma x = Some T1 ->
      <{ Gamma |-- x \in T1 }>
  | T_Abs : forall Gamma x T1 T2 t1,
      <{ x |-> T2 ; Gamma |-- t1 \in T1 }> ->
      <{ Gamma |-- \x:T2, t1 \in T2 -> T1 }>
  | T_App : forall T1 T2 Gamma t1 t2,
      <{ Gamma |-- t1 \in T2 -> T1 }> ->
      <{ Gamma |-- t2 \in T2 }> ->
      <{ Gamma |-- t1 t2 \in T1 }>
  | T_True : forall Gamma,
      <{ Gamma |-- true \in Bool }>
  | T_False : forall Gamma,
      <{ Gamma |-- false \in Bool }>
  | T_If : forall t1 t2 t3 T1 Gamma,
       <{ Gamma |-- t1 \in Bool }> ->
       <{ Gamma |-- t2 \in T1 }> ->
       <{ Gamma |-- t3 \in T1 }> ->
       <{ Gamma |-- if t1 then t2 else t3 \in T1 }>

where "<{ Gamma '|--' t '\in' T }>" := (has_type Gamma t T) : stlc_scope.

Hint Constructors has_type : core.

(* ================================================================= *)
(** ** 示例 *)

Example typing_example_1 :
  <{ empty |-- \x:Bool, x \in Bool -> Bool }>.
Proof. eauto. Qed.

(** 注意，由于我们已将 [has_type] 的构造子加入提示数据库，
    [eauto] 可立即完成此证明。 *)

(** 值得一提的是，这种情况下 [auto] 也能胜任，
    因为该项不含应用节点： *)
Example typing_example_1' :
  <{ empty |-- \x:Bool, x \in Bool -> Bool }>.
Proof. auto.  Qed.

(** 更多示例：

       empty |-- \x:Bool, \y:Bool->Bool, y (y x)
             \in Bool -> (Bool->Bool) -> Bool.
*)

Example typing_example_2 :
  <{ empty |--
    \x:Bool,
       \y:Bool->Bool,
          (y (y x)) \in
    Bool -> (Bool -> Bool) -> Bool }>.
Proof. eauto 20. Qed.

(** **** 练习： 2 stars，标准，可选 (typing_example_2_full)

    不使用 [auto]、[eauto] 或 [eapply]（或 [...]）
    证明同一结果。 *)

Example typing_example_2_full :
 <{ empty |--
    \x:Bool,
       \y:Bool->Bool,
          (y (y x)) \in
    Bool -> (Bool -> Bool) -> Bool }>.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (typing_example_3)

    形式化地证明下列定型导出式成立：

    exists T,
       empty |-- \x:Bool->Bool, \y:Bool->Bool, \z:Bool,
                   y (x z)
             \in T.
*)

Example typing_example_3 :
  exists T,
   <{ empty |--
      \x:Bool->Bool,
         \y:Bool->Bool,
            \z:Bool,
               (y (x z)) \in
      T }>.
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

(** 我们也可以表明某些项【不可】定型。例如，
    我们可以验证不存在为项 [\x:Bool, \y:Bool, x y]
    指派类型的定型导出式，也即

    ~ exists T,
        empty |-- \x:Bool, \y:Bool, x y \in T.
*)

Example typing_nonexample_1 :
  ~ exists T,
    <{  empty |--
        \x:Bool,
            \y:Bool,
               (x y) \in
        T }>.
Proof.
  intros Hc. destruct Hc as [T Hc].
  (* 此处 [clear] 策略有助于清理不再需要的语境内容。 *)
  inversion Hc; subst; clear Hc.
  inversion H4; subst; clear H4.
  inversion H5; subst; clear H5 H4.
  inversion H2; subst; clear H2.
  discriminate H1.
Qed.

(** **** 练习： 3 stars，标准，可选 (typing_nonexample_3)

    另一个反例：

    ~ (exists S T,
          empty |-- \x:S, x x \in T).
*)

Example typing_nonexample_3 :
  ~ (exists S T,
      <{ empty |--
          \x:S, x x \in T }>).
Proof.
  (* 在这里填写 *) Admitted.
(** [] *)

End STLC.

(* 2026-12-06 05:44 *)
