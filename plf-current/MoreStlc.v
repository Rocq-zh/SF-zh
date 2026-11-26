(** * MoreStlc: 扩展简单类型 Lambda-演算 *)

Set Warnings "-notation-overridden,-parsing".
From PLF Require Import Maps.
From PLF Require Import Types.
From PLF Require Import Smallstep.
From PLF Require Import Stlc.

(* ################################################################# *)
(** * STLC 的简单扩展 *)

(** 【简单类型 Lambda-演算|Simply Typed Lambda-Calculus】有足够丰富的结构，
    使其理论性质颇为有趣，但它还算不上一种真正的编程语言！

    本章中，我们开始缩小它与真实世界语言的距离。
    我们引入若干常见特性，这些特性在【定型|Typing】层面都有
    直接的处理方式。 *)

(* ================================================================= *)
(** ** 数值 *)

(** 正如我们在 [StlcProp] 一章末尾的 [STLCArith] 练习中所见，
    为自然数添加类型、常量和【原始操作|Primitive Operations】很容易。
    基本上只需把 [Types] 与 [Stlc] 两章的内容组合起来。
    添加机器整数、浮点数等更真实的数值类型也很直接。
    当然，数值原语的【规约|Specification】会变得更加繁琐。 *)

(* ================================================================= *)
(** ** Let 绑定 *)

(** 编写复杂表达式时，给其中一些子表达式命名很有用。
    这可以避免重复并提高可读性。多数语言都提供了一种或多种做法。
    例如在 OCaml（以及 Rocq）中，我们可以写 [let x=t1 in t2]，
    意思是「把表达式 [t1] 归约成一个值，
    并在归约 [t2] 的同时把名字 [x] 绑定到这个值上」。

    我们的 [let] 绑定器沿用 OCaml 的选择，采用标准的
    【传值调用|Call-by-Value】求值顺序。
    [let] 绑定的项必须完全归约之后，
    才能开始归约 [let] 的主体。
    定型规则 [T_Let] 告诉我们，[let] 的类型可以这样计算：
    先算出被绑定项的类型；用该类型的绑定扩展语境；
    再在这个扩充后的语境中计算主体的类型。
    主体的类型就是整个 [let] 表达式的类型。

    到了本书这个位置，直接看定义这一新特性的规则，
    大概比费力阅读传达同样信息的大段英文更省事。规则如下： *)

(** 语法：

       t ::=                项
           | ...               （其他项同前）
           | let x=t1 in t2    let-绑定
*)

(**
    归约：

                                 t1 --> t1'
                     ----------------------------------               (ST_Let1)
                     let x=t1 in t2 --> let x=t1' in t2

                        ----------------------------              (ST_LetValue)
                        let x=v1 in t2 --> [x:=v1]t2

    定型：

             Gamma |-- t1 \in T1      x|->T1; Gamma |-- t2 \in T2
             ----------------------------------------------------      (T_Let)
                        Gamma |-- let x=t1 in t2 \in T2
*)

(* ================================================================= *)
(** ** 二元组 *)

(** 我们在 Rocq 中的函数式编程示例经常使用值的【二元组|Pair】。
    这样一对值的类型称为【积类型|Product Type】。

    二元组的形式化简单得几乎不值一提。
    不过，还是让我们简要看一下定义的各个部分，
    以强调其中常见的模式。 *)

(** 在 Rocq 中，从二元组中提取分量的基本方式是【模式匹配|Pattern Matching】。
    另一种方式是把 [fst] 和 [snd]（第一、第二【投影|Projection】算子）
    取为原语。就当好玩，我们也用这种方式来做二元组。
    例如，下面的函数接受一对数，返回它们的和与差：

       \x : Nat*Nat,
          let sum = x.fst + x.snd in
          let diff = x.fst - x.snd in
          (sum,diff)
*)

(** 那么，为简单类型 Lambda-演算添加二元组，
    就要添加两种新的项形式：配对（写成 [(t1,t2)]），
    以及投影（对 [t] 的第一投影写成 [t.fst]，第二投影写成 [t.snd]）。
    外加一个新的类型构造子 [T1*T2]，
    称为 [T1] 与 [T2] 的【积|Product】。 *)

(** 语法：

       t ::=                项
           | ...
           | (t1,t2)           二元组
           | t0.fst            第一投影
           | t0.snd            第二投影

       v ::=                值
           | ...
           | (v1,v2)           二元组值

       T ::=                类型
           | ...
           | T1 * T2           积类型
*)

(** 对于归约，我们需要若干新规则来指定二元组与投影的行为。

                              t1 --> t1'
                         --------------------                        (ST_Pair1)
                         (t1,t2) --> (t1',t2)

                              t2 --> t2'
                         --------------------                        (ST_Pair2)
                         (v1,t2) --> (v1,t2')

                               t0 --> t0'
                           ------------------                        (ST_Fst1)
                           t0.fst --> t0'.fst

                          ------------------                       (ST_FstPair)
                          (v1,v2).fst --> v1

                               t0 --> t0'
                           ------------------                        (ST_Snd1)
                           t0.snd --> t0'.snd

                          ------------------                       (ST_SndPair)
                          (v1,v2).snd --> v2
*)

(** 规则 [ST_FstPair] 与 [ST_SndPair] 说：
    当一个完全归约的二元组遇到第一或第二投影时，
    结果是相应的分量。
    合同规则 [ST_Fst1] 与 [ST_Snd1] 允许在被投影的项尚未完全
    归约时，归约在投影之下继续进行。
    [ST_Pair1] 与 [ST_Pair2] 归约二元组的各个部分：
    先是左边的部分，然后（当左边出现值时）是右边的部分。
    这些规则中使用元变量 [v] 与 [t] 所形成的顺序，
    为二元组强制了一种从左到右的求值策略。
    （注意其中隐含的约定：[v]、[v1] 这类元变量只能表示值。）
    我们还在上面的值定义中添加了一个子句，指定 [(v1,v2)] 是值。
    二元组值的分量本身必须是值。这一事实保证了：
    作为实参传给函数的二元组，会在函数体开始执行之前被完全
    归约。 *)

(** 二元组与投影的定型规则很直接。

              Gamma |-- t1 \in T1     Gamma |-- t2 \in T2
              -------------------------------------------              (T_Pair)
                      Gamma |-- (t1,t2) \in T1*T2

                        Gamma |-- t0 \in T1*T2
                        -----------------------                        (T_Fst)
                        Gamma |-- t0.fst \in T1

                        Gamma |-- t0 \in T1*T2
                        -----------------------                        (T_Snd)
                        Gamma |-- t0.snd \in T2
*)

(** [T_Pair] 说，若 [t1] 具有类型 [T1] 且 [t2] 具有类型 [T2]，
    则 [(t1,t2)] 具有类型 [T1*T2]。
    反过来，[T_Fst] 与 [T_Snd] 告诉我们，
    若 [t0] 具有积类型 [T1*T2]（即它将归约为一个二元组），
    则从该二元组投影所得的类型分别是 [T1] 与 [T2]。 *)

(* ================================================================= *)
(** ** 单元素类型 *)

(** 另一种 handy 的基础类型，尤其常见于函数式语言，
    是单元素类型 [Unit]。

    它只有一个元素，即项常量 [unit]（小写 [u]），
    还有一条定型规则使 [unit] 成为 [Unit] 的元素。
    我们也把 [unit] 加入可能的值的集合；
    实际上，[unit] 是归约类型为 [Unit] 的表达式时唯一可能的结果。 *)

(** 语法：

       t ::=                项
           | ...               （其他项同前）
           | unit              unit

       v ::=                值
           | ...
           | unit              unit 值

       T ::=                类型
           | ...
           | Unit              单元素类型

    定型：

                         -----------------------                       (T_Unit)
                         Gamma |-- unit \in Unit
*)

(** 费劲定义只有一个元素的类型，看起来也许有点奇怪：
    毕竟，住在这种类型里的计算不都是平凡的吗？

    这是个合理的问题，而且在 STLC 中 [Unit] 类型确实不算特别关键
    （尽管下面会看到它的两个用处）。
    [Unit] 真正派上用场的地方，是具有【副作用|Side Effects】的
    更丰富语言，例如改变变量或指针的赋值语句、异常以及其他种类的
    非局部控制结构等。
    在这类语言中，为「只因其效果而求值」的表达式所产生的
    （平凡）结果提供一个类型，是很方便的。 *)

(** 不是！例如 (\x:Unit,x) unit 也是类型 unit 的一个_项_。 *)

(* ================================================================= *)
(** ** 和类型 *)

(** 许多程序需要处理可取两种不同形式的值。
    例如，我们可能用学生的_名字_或_学号_来标识大学数据库中的学生。
    搜索函数可能返回_匹配的值_或_错误码_。

    这些是二元【和类型|Sum Type】（有时称为【不交并|Disjoint Union】）
    的具体示例。它描述从两个给定类型之一取出的值的集合，例如：

       Nat + Bool
*)
(** 我们通过给分类型的元素打上【标记|Tagging】来创建这些类型的元素。
    例如，若 [n] 是 [Nat]，则 [inl n] 是 [Nat+Bool] 的元素；
    类似地，若 [b] 是 [Bool]，则 [inr b] 是 [Nat+Bool] 的元素。
    标记 [inl] 与 [inr] 的名字来自把它们看作函数

       inl \in Nat  -> Nat + Bool
       inr \in Bool -> Nat + Bool

    它们把 [Nat] 或 [Bool] 的元素「注入」到和类型 [Nat+Bool]
    的左、右分量中。（但注意：在我们的形式化中并不真把它们当函数：
    [inl] 与 [inr] 是关键字，[inl t] 与 [inr t] 是基本语法形式，
    而非函数应用。) *)

(** 一般来说，类型 [T1 + T2] 的元素由打上 [inl] 标记的 [T1] 元素
    加上打上 [inr] 标记的 [T2] 元素组成。 *)

(** 正如我们在 Rocq 编程中所见，和类型的一个重要用途是传递错误：

      div \in Nat -> Nat -> (Nat + Unit)
      div =
        \x:Nat, \y:Nat,
          if iszero y then
            inr unit
          else
            inl ...
*)
(** 上面的类型 [Nat + Unit] 实际上同 Rocq 中的 [option nat]
    同构，因此很容易写出互相转换的函数。 *)

(** 为了_使用_和类型的元素，我们引入 [case] 结构
    （Rocq 的 [match] 的极简形式）来解构它们。
    例如，下面的过程把 [Nat+Bool] 转换为 [Nat]：

    getNat \in Nat+Bool -> Nat
    getNat =
      \x:Nat+Bool,
        case x of
          inl n => n
        | inr b => if b then 1 else 0
*)

(** 更形式化地说…… *)

(** 语法：

       t ::=                项
           | ...
           | inl T2 t1         标记（左）
           | inr T1 t2         标记（右）
           | case t0 of        分类讨论
               inl x1 => t1
             | inr x2 => t2

       v ::=                值
           | ...
           | inl T2 v1         带标记的值（左）
           | inr T1 v2         带标记的值（右）

       T ::=                类型
           | ...
           | T1 + T2           和类型
*)

(** 归约：

                               t1 --> t1'
                        ------------------------                       (ST_Inl)
                        inl T2 t1 --> inl T2 t1'

                               t2 --> t2'
                        ------------------------                       (ST_Inr)
                        inr T1 t2 --> inr T1 t2'

                               t0 --> t0'
               -------------------------------------------            (ST_Case)
                case t0 of inl x1 => t1 | inr x2 => t2 -->
               case t0' of inl x1 => t1 | inr x2 => t2

            -----------------------------------------------        (ST_CaseInl)
            case (inl T2 v1) of inl x1 => t1 | inr x2 => t2
                           -->  [x1:=v1]t1

            -----------------------------------------------        (ST_CaseInr)
            case (inr T1 v2) of inl x1 => t1 | inr x2 => t2
                           -->  [x2:=v2]t2
*)

(** 定型：

                          Gamma |-- t1 \in T1
                   -------------------------------                      (T_Inl)
                   Gamma |-- inl T2 t1 \in T1 + T2

                          Gamma |-- t2 \in T2
                   --------------------------------                     (T_Inr)
                    Gamma |-- inr T1 t2 \in T1 + T2

                        Gamma |-- t0 \in T1+T2
                     x1|->T1; Gamma |-- t1 \in T3
                     x2|->T2; Gamma |-- t2 \in T3
         -------------------------------------------------------        (T_Case)
         Gamma |-- case t0 of inl x1 => t1 | inr x2 => t2 \in T3

    我们在 [inl] 与 [inr] 上使用类型注解，
    使定型关系是确定的（每个项至多有一个类型），
    正如我们对函数所做的那样。 *)

(** 若没有这些额外信息，例如定型规则 [T_Inl] 就不得不说：
    一旦我们表明 [t1] 是类型 [T1] 的元素，
    就能对_任意_类型 [T2] 推导出 [inl t1] 是 [T1 + T2] 的元素。
    例如，我们可以同时推导出 [inl 5 : Nat + Nat]
    与 [inl 5 : Nat + Bool]（以及无穷多个其他类型）。
    这种特性（技术上说，是类型唯一性的失败）
    意味着我们不能像此前所有特性那样，
    仅靠「自底向上读规则」来构造类型检查算法。

    处理这一困难有多种方式。
    其中一种简单方式（也是我们这里采用的），
    要求程序员在执行注入时显式注解和类型的「另一侧」。
    这对程序员略显繁重（所以真实语言采用别的方案），
    但它易于理解和形式化。 *)

(* ================================================================= *)
(** ** 列表 *)

(** 我们见过的定型特性可以分为：
    像 [Bool] 这样的【基本类型|Base Types】，
    以及像 [->] 和 [*] 这样从旧类型构造新类型的
    【类型构造子|Type Constructors】。
    另一个有用的类型构造子是 [List]。
    对每个类型 [T]，类型 [List T] 描述元素取自 [T] 的有限长度列表。

    原则上，我们可以用二元组、和、单元和_递归_类型来编码列表。
    但给递归类型赋予语义并非易事。
    于是我们直接讨论列表这一特例。

    下面给出列表的语法、语义和定型规则。
    除了 [nil] 上强制要求显式类型注解、而 [cons] 上不能出现注解
    之外，这些列表与我们在 Rocq 中构造的列表本质上相同。
    我们用 [case] 而非 [head] 与 [tail] 算子来解构列表，
    以避免处理「空列表的 [head] 是什么」之类的问题。 *)

(** 例如，下面的函数计算数值列表前两个元素之和：

      \x:List Nat,
      case x of
        nil   => 0
        | a::x' => case x' of
                     nil    => a
                     | b::x'' => a+b
*)

(**
    语法：

       t ::=                项
           | ...
           | nil T             空列表
           | t1 :: t2          cons
           | case t1 of        分类讨论
               nil      => t2
               | xh::xt => t3

       v ::=                值
           | ...
           | nil T             nil 值
           | v1 :: v2          cons 值

       T ::=                类型
           | ...
           | List T            T 的列表
*)

(** 归约：

                                t1 --> t1'
                       --------------------------                    (ST_Cons1)
                         t1 :: t2 --> t1' :: t2

                                t2 --> t2'
                       --------------------------                    (ST_Cons2)
                         v1 :: t2 --> v1 :: t2'

                              t1 --> t1'
                -------------------------------------------         (ST_Lcase1)
                 (case t1 of nil => t2 | xh::xt => t3) -->
                (case t1' of nil => t2 | xh::xt => t3)

               ------------------------------------------          (ST_LcaseNil)
               (case nil T1 of nil => t2 | xh::xt => t3)
                                --> t2

              -------------------------------------------         (ST_LcaseCons)
              (case (vh::vt) of nil => t2 | xh::xt => t3)
                          --> [xh:=vh][xt:=vt]t3
*)

(** 定型：

                        ----------------------------                    (T_Nil)
                        Gamma |-- nil T1 \in List T1

            Gamma |-- t1 \in T1      Gamma |-- t2 \in List T1
            -------------------------------------------------           (T_Cons)
                    Gamma |-- t1 :: t2 \in List T1

                        Gamma |-- t1 \in List T1
                        Gamma |-- t2 \in T2
                (xh|->T1; xt|->List T1; Gamma) |-- t3 \in T2
          ----------------------------------------------------         (T_Lcase)
          Gamma |-- (case t1 of nil => t2 | xh::xt => t3) \in T2
*)

(* ================================================================= *)
(** ** 一般递归 *)

(** 多数编程语言（包括 Rocq）都有的另一项功能，是定义递归函数。
    例如，我们希望能够这样定义并使用阶乘函数：

      let fact = \x:Nat,
                   if x=0 then 1 else x * (fact (pred x))) in
      fact 3.

   注意该绑定的右侧提到了 [fact]，即被绑定的变量本身；
   按照我们上面定义 [let] 的方式，这是不允许的。 *)

(** （[let] 的主体在与 [let] 自身相同的语境中做类型检查。
   这意味着主体中对 [fact] 的递归出现，
   在被 [T_Var] 规则查找时不会在语境中有类型。） *)

(** 修改 [let] 规则以处理这类「递归定义」是可能的。
   但需要一些额外工作，例如在 [step] 关系的定义中
   传递一份额外的递归函数定义「环境」。
   我们这里要走一条更简单的路。 *)

(** 还有另一种呈现递归函数的方式。
    它有点啰嗦但同样强大，而且形式化起来直接得多。
    我们不写递归定义，而是定义一个称为 [fix] 的_不动点算子_。
    它在归约过程中按需对右侧的递归定义做「展开」。

    例如，不用

      fact = \x:Nat,
                if x=0 then 1 else x * (fact (pred x)))

    我们将写：

      fact =
          fix
            (\f:Nat->Nat,
               \x:Nat,
                  if x=0 then 1 else x * (f (pred x)))
*)

(** 我们可以如下方式由前者推导出后者：

      - 在 [fact] 定义的右侧，把对 [fact] 的递归引用
        替换为新变量 [f]。

      - 在最前面添加一个绑定 [f] 的抽象，并带适当的类型注解。
        （由于我们用 [f] 代替类型为 [Nat->Nat] 的 [fact]，
        应当要求 [f] 也具有相同类型。）
        新抽象的类型是 [(Nat->Nat) -> (Nat->Nat)]。

      - 对这个抽象应用 [fix]。这个应用的类型为 [Nat->Nat]。

      - 把这一切用作 [fact] 的普通 [let] 绑定的右侧。
*)

(** 对数学倾向的读者而言，这里的直觉是：
    传给 [fix] 的高阶函数 [f] 是 [fact] 函数的_生成器|Generator_。
    若 [f] 被应用于某个「逼近」[fact] 期望行为直到某个数 [n]
    的函数，则 [f] 返回一个对 [fact] 稍好的逼近。
    所谓逼近，是在小于等于 [n] 的输入上返回正确结果的函数；
    我们不在乎它在大于 [n] 的输入上做什么。
    稍好的逼近是在直到 [n+1] 的输入上返回正确结果的函数。
    对这个生成器应用 [fix] 返回它的_不动点|Fixed Point_，
    即一个对所有输入 [n] 都给出期望行为的函数。

    （「不动点」一词在这里的含义与普通数学中完全相同。
    函数 [f] 的不动点是满足 [f(x) = x] 的输入 [x]。
    这里，类型为 [(Nat->Nat)->(Nat->Nat)] 的函数 [F] 的不动点，
    是类型为 [Nat->Nat] 的函数 [f]，使得 [F f] 的行为与 [f] 相同。） *)

(** 语法：

       t ::=                项
           | ...
           | fix t1            不动点算子

   归约：

                                t1 --> t1'
                            ------------------                     (ST_Fix1)
                            fix t1 --> fix t1'

               --------------------------------------------      (ST_FixAbs)
               fix (\xf:T1.t1) --> [xf:=fix (\xf:T1.t1)] t1

   定型：

                           Gamma |-- t1 \in T1->T1
                           -----------------------                    (T_Fix)
                           Gamma |-- fix t1 \in T1
*)

(** 让我们通过归约 [fact 3 = fix F 3] 来看 [ST_FixAbs] 如何工作，其中

    F = (\f. \x. if x=0 then 1 else x * (f (pred x)))

    （为简洁起见，省略类型注解）。

    fix F 3

[-->] [ST_FixAbs] + [ST_App1]

    (\x. if x=0 then 1 else x * (fix F (pred x))) 3

[-->] [ST_AppAbs]

    if 3=0 then 1 else 3 * (fix F (pred 3))

[-->] [ST_If0_Nonzero]

    3 * (fix F (pred 3))

[-->] [ST_FixAbs + ST_Mult2 + ST_App1]

    3 * ((\x. if x=0 then 1 else x * (fix F (pred x))) (pred 3))

[-->] [ST_PredNat + ST_Mult2 + ST_App2]

    3 * ((\x. if x=0 then 1 else x * (fix F (pred x))) 2)

[-->] [ST_AppAbs + ST_Mult2]

    3 * (if 2=0 then 1 else 2 * (fix F (pred 2)))

[-->] [ST_If0_Nonzero + ST_Mult2]

    3 * (2 * (fix F (pred 2)))

[-->] [ST_FixAbs + 2 x ST_Mult2 + ST_App1]

    3 * (2 * ((\x. if x=0 then 1 else x * (fix F (pred x))) (pred 2)))

[-->] [ST_PredNat + 2 x ST_Mult2 + ST_App2]

    3 * (2 * ((\x. if x=0 then 1 else x * (fix F (pred x))) 1))

[-->] [ST_AppAbs + 2 x ST_Mult2]

    3 * (2 * (if 1=0 then 1 else 1 * (fix F (pred 1))))

[-->] [ST_If0_Nonzero + 2 x ST_Mult2]

    3 * (2 * (1 * (fix F (pred 1))))

[-->] [ST_FixAbs + 3 x ST_Mult2 + ST_App1]

    3 * (2 * (1 * ((\x. if x=0 then 1 else x * (fix F (pred x))) (pred 1))))

[-->] [ST_PredNat + 3 x ST_Mult2 + ST_App2]

    3 * (2 * (1 * ((\x. if x=0 then 1 else x * (fix F (pred x))) 0)))

[-->] [ST_AppAbs + 3 x ST_Mult2]

    3 * (2 * (1 * (if 0=0 then 1 else 0 * (fix F (pred 0)))))

[-->] [ST_If0Zero + 3 x ST_Mult2]

    3 * (2 * (1 * 1))

[-->] [ST_MultNats + 2 x ST_Mult2]

    3 * (2 * 1)

[-->] [ST_MultNats + ST_Mult2]

    3 * 2

[-->] [ST_MultNats]

    6
*)

(** 带不动点的简单类型 Lambda-演算是一个著名且被广泛研究的系统。
    它常被称为 _PCF_，因为它是一种「部分可计算函数」的简单语言。 *)

(** **** Exercise: 1 star, standard, optional (halve_fix)

    把下列非形式化的递归定义翻译成使用 [fix] 的形式：

      halve =
        \x:Nat,
           if x=0 then 0
           else if (pred x)=0 then 0
           else 1 + (halve (pred (pred x)))

    (* FILL IN HERE *)
*)
(** [] *)

(** **** Exercise: 1 star, standard, optional (fact_steps)

    写出项 [fact 1] 归约到正规形所经过的步骤序列
    （假定算术运算有通常的归约规则）。

    (* FILL IN HERE *)
*)
(** [] *)

(** 对任意 [T]，构造类型为 [T->T] 的函数的不动点的能力
    有一些令人惊讶的推论。
    特别地，它意味着_每个_类型都有某个项居住其中。
    要看到这一点，注意对每个类型 [T]，我们可以定义项

    fix (\x:T,x)

    由 [T_Fix] 与 [T_Abs]，该项具有类型 [T]。
    由 [ST_FixAbs]，它一遍又一遍地归约为自身。
    因此它是 [T] 的一个_不停机元素|Diverging Element_。

    更有用的是，下面是用 [fix] 定义双参数递归函数的示例：

    equal =
      fix
        (\eq:Nat->Nat->Bool,
           \m:Nat, \n:Nat,
             if m=0 then iszero n
             else if n=0 then false
             else eq (pred m) (pred n))
*)
(** 最后，这是一个用 [fix] 定义一对递归函数的示例
    （说明规则 [T_Fix] 中的类型 [T1] 不必是函数类型）：

    let evenodd =
         fix
           (\eo: ((Nat -> Nat) * (Nat -> Nat)),
              (\n:Nat, if0 n then 1 else (eo.snd (pred n)),
               \n:Nat, if0 n then 0 else (eo.fst (pred n)))) in
    let even = evenodd.fst in
    let odd  = evenodd.snd in
    (even 3, even 4)}
*)

(* ================================================================= *)
(** ** 记录 *)

(** 作为 STLC 基础扩展的最后一个示例，
    让我们简要看一下如何定义_记录|Record_及其类型。
    直观地说，记录可以通过两种直接的一般化从二元组得到：
    它们是 n 元的（而非只是二元）。
    其字段通过_标签|Label_（而非位置）访问。 *)

(** 语法：

       t ::=                          项
           | ...
           | {i1=t1, ..., in=tn}         记录
           | t0.i                        投影

       v ::=                          值
           | ...
           | {i1=v1, ..., in=vn}         记录值

       T ::=                          类型
           | ...
           | {i1:T1, ..., in:Tn}         记录类型
*)

(** 从积出发的一般化应当相当明显。
   但我们实际写下的内容，甚至比先前章节中使用的非形式语法
   _更加_非形式：
   我们在若干处用「[...]」表示「任意多个这样的」。
   并且省略了通常的附加条件的显式说明，
   即记录的标签不应包含任何重复。 *)

(**
   归约：

                              ti --> ti'
                 ------------------------------------                  (ST_Rcd)
                     {i1=v1, ..., im=vm, in=ti , ...}
                 --> {i1=v1, ..., im=vm, in=ti', ...}

                              t0 --> t0'
                            --------------                           (ST_Proj1)
                            t0.i --> t0'.i

                      -------------------------                    (ST_ProjRcd)
                      {..., i=vi, ...}.i --> vi
*)

(** 再次提醒，这些规则有点非形式。
    例如，第一条规则的意图应读作「若 [ti] 是最左边的非值字段，
    且 [ti] 步进到 [ti']，则整个记录步进……」。
    在最后一条规则中，意图是应当只有一个名为 [i] 的字段，
    且所有其他字段必须包含值。 *)

(** 定型规则也很简单：

            Gamma |-- t1 \in T1     ...     Gamma |-- tn \in Tn
          -----------------------------------------------------        (T_Rcd)
          Gamma |-- {i1=t1, ..., in=tn} \in {i1:T1, ..., in:Tn}

                    Gamma |-- t0 \in {..., i:Ti, ...}
                    ---------------------------------                  (T_Proj)
                          Gamma |-- t0.i \in Ti
*)

(** 形式化上述定义有若干途径。

      - 我们可以直接形式化语法形式与推理规则，
        尽可能贴近上面给出的形式。
        这在概念上很直接，大概也是我们在构建真正的编译器时想做的
        （特别是，它允许我们以程序员易懂的形式打印错误信息）。
        但规则的形式化版本不会很漂亮或好用，
        因为上面所有的 [...] 都必须替换为显式的量化或内包式。
        出于这个原因，记录没有包括在本章末尾的扩展练习中。
        （在这里非形式地讨论记录仍然有用。
        当我们讲到 [Sub] 一章时，
        它将有助于激发向类型系统添加【子类型|Subtyping】的动机。）

      - 另外，我们可以寻找更顺畅的方式来呈现记录。
        例如用二元表示：一个构造子表示空记录，
        另一个构造子为已有记录添加单个字段，
        而非一次性构造整个记录的单一整体构造子。
        如果我们主要关心研究带记录演算的【元理论|Metatheory】，
        这是正确的做法，因为它带来干净优雅的定义与证明。
        [Records] 一章展示了如何做到这一点。

      - 最后，如果愿意，我们可以完全避免形式化记录，
        规定记录记法只是涉及二元组与积类型的
        更复杂表达式的非形式简写。
        我们在下一节简述这一途径。 *)

(* ----------------------------------------------------------------- *)
(** *** 编码记录（选读） *)

(** 让我们看看如何只用二元组与 [unit] 编码记录。
    （这一巧妙的编码，以及它同样可扩展到带子类型系统的观察，
    归功于 Luca Cardelli。）

    首先，注意我们可以用嵌套二元组与 [unit] 值
    编码任意大小的_元组|Tuple_。
    为避免与二元组记法 [(t1,t2)] 冲突，
    我们用无标签的花括号书写元组。
    所以 [{}] 是空元组，[{5}] 是单元素元组，
    [{5,6}] 是二元组（本质上等同于一对），
    [{5,6,7}] 是三元组，等等。

      {}                 ---->  unit
      {t1, t2, ..., tn}  ---->  (t1, trest)
                                where {t2, ..., tn} ----> trest

    类似地，我们可以用嵌套积类型编码元组类型：

      {}                 ---->  Unit
      {T1, T2, ..., Tn}  ---->  T1 * TRest
                                where {T2, ..., Tn} ----> TRest

    从元组投影一个字段的操作，
    可以用一串第二投影后跟一个第一投影来编码：

      t.0        ---->  t.fst
      t.(n+1)    ---->  (t.snd).n

    接下来，假设记录标签上存在某种全序，
    使我们可以把每个标签与唯一的自然数关联。
    这个数称为标签的_位置|Position_。
    例如，我们可以这样分配位置：

      LABEL   POSITION
      a       0
      b       1
      c       2
      ...     ...
      bar     1395
      ...     ...
      foo     4460
      ...     ...

    我们按位置对字段排序，并用这些位置把记录值编码为元组
    （即嵌套二元组）。例如：

      {a=5,b=6}       ---->   {5,6}
      {a=5,c=7}       ---->   {5,unit,7}
      {c=7,a=5}       ---->   {5,unit,7}
      {c=5,b=3}       ---->   {unit,3,5}
      {f=8,c=5,a=7}   ---->   {7,unit,5,unit,unit,8}
      {f=8,c=5}       ---->   {unit,unit,5,unit,unit,8}

    每个字段出现在与其标签关联的位置上。
    元组的大小由位置最高的标签决定。
    我们用 [unit] 填充未使用的位置。

    对记录类型我们做完全相同的事情：

      {a:Nat,b:Nat}       ---->   {Nat,Nat}
      {c:Nat,a:Nat}       ---->   {Nat,Unit,Nat}
      {f:Nat,c:Nat}       ---->   {Unit,Unit,Nat,Unit,Unit,Nat}

    最后，记录投影编码为从适当位置对元组投影：

      t.l ----> t.(position of l)

    不难验证，记录「直接」呈现的全部定型规则
    都被这一编码所证实。
    （归约规则「几乎被证实」，并非完全，
    因为编码会重排字段。） *)

(** 当然，若我们碰巧使用标签为 [foo] 的记录，
    这一编码不会很高效！
    但实际情况并没有看起来那么糟。
    例如，若假设编译器能同时看到整个程序，
    我们可以_选择_标签的编号，
    使最常用的标签得到较小的位置。
    实际上，一些工业级编译器本质上就是这么做的！ *)

(* ----------------------------------------------------------------- *)
(** *** 变体（选读） *)

(** 正如积可以一般化为记录，和也可以一般化为称为_变体|Variant_
    的 n 元带标签类型。
    我们可以不写 [T1+T2]，而写形如 [<l1:T1,l2:T2,...ln:Tn>]，
    其中 [l1],[l2],... 是字段标签，
    既用于构造实例，也用作情况分支的标签。

    这些 n 元变体为我们提供了几乎足够的机制
    来从头构造任意归纳数据类型，如列表和树；
    唯一缺少的是在类型定义中允许_递归|Recursion_的方式。
    我们不在这里涵盖这些，但许多教科书有详细处理，
    例如 Types and Programming Languages [Pierce 2002] (in Bib.v)。 *)

(* ################################################################# *)
(** * 练习：形式化这些扩展 *)

Module STLCExtended.

(** 在这一系列练习中，你将形式化本章描述的一些扩展。
    我们提供了项与类型语法的必要补充，
    并包含了一些示例，你可以用它们测试定义是否按预期工作。
    你将补全其余定义，并相应地扩展所有证明。

    作为开始，我们提供了下列实现：
     - 数值
     - 和
     - 列表
     - 单元

    你需要完成的实现有：
     - 二元组
     - let（涉及绑定）
     - fix

    好的策略是一次做一个扩展（先二元组，再 let，再 fix）。
    分几遍完成，而非试图一遍做完全部三个。
    对每个定义或证明，先仔细阅读为你提供的部分。
    高层次直觉可参考 [Stlc] 一章的正文。
    细节机制可参考嵌入的注释。 *)

(* ----------------------------------------------------------------- *)
(** *** 语法 *)

Inductive ty : Type :=
  | Ty_Arrow : ty -> ty -> ty
  | Ty_Nat  : ty
  | Ty_Sum  : ty -> ty -> ty
  | Ty_List : ty -> ty
  | Ty_Unit : ty
  | Ty_Prod : ty -> ty -> ty.

Inductive tm : Type :=
  (* 纯 STLC *)
  | tm_var : string -> tm
  | tm_app : tm -> tm -> tm
  | tm_abs : string -> ty -> tm -> tm
  (* 数值 *)
  | tm_const: nat -> tm
  | tm_succ : tm -> tm
  | tm_pred : tm -> tm
  | tm_mult : tm -> tm -> tm
  | tm_if0  : tm -> tm -> tm -> tm
  (* 和 *)
  | tm_inl : ty -> tm -> tm
  | tm_inr : ty -> tm -> tm
  | tm_case : tm -> string -> tm -> string -> tm -> tm
          (* 即 [case t0 of inl x1 => t1 | inr x2 => t2] *)
  (* 列表 *)
  | tm_nil : ty -> tm
  | tm_cons : tm -> tm -> tm
  | tm_lcase : tm -> tm -> string -> string -> tm -> tm
           (* 即 [case t1 of | nil => t2 | x::y => t3] *)
  (* 单元 *)
  | tm_unit : tm

  (* 你将要处理以下扩展： *)

  (* 二元组 *)
  | tm_pair : tm -> tm -> tm
  | tm_fst : tm -> tm
  | tm_snd : tm -> tm
  (* let *)
  | tm_let : string -> tm -> tm -> tm
         (* 即 [let x = t1 in t2] *)
  (* fix *)
  | tm_fix  : tm -> tm.

(** 注意，为简洁起见，我们省略了布尔值，
    改为提供单一的 [if0] 形式，把零测试与条件结合在一起。
    也就是，不写

       if x = 0 then ... else ...

    而写成：

       if0 x then ... else ...
*)
Definition w : string := "w".
Definition x : string := "x".
Definition y : string := "y".
Definition z : string := "z".

Hint Unfold x : core.
Hint Unfold y : core.
Hint Unfold z : core.

Delimit Scope stlc_scope with stlc.
Open Scope stlc_scope.

Notation "x" := x (in custom stlc_ty at level 0, x global) : stlc_scope.

Notation "<{{ x }}>" := x (x custom stlc_ty).

Notation "( t )" := t (in custom stlc_ty at level 0, t custom stlc_ty) : stlc_scope.
Notation "S -> T" := (Ty_Arrow S T) (in custom stlc_ty at level 99, right associativity) : stlc_scope.

Notation "$( t )" := t (in custom stlc_ty at level 0, t constr) : stlc_scope.

Notation "x" := x (in custom stlc_tm at level 0, x global) : stlc_scope.
Notation "'_'" := _ (in custom stlc_tm at level 0) : stlc_scope.
Notation "'$' x" := x (in custom stlc_tm at level 0, x constr at level 0) : stlc_scope.
Notation "'$(' x ')'" := x (in custom stlc_tm at level 0, x constr, only parsing) : stlc_scope.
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

Notation "'Nat'" := Ty_Nat (in custom stlc_ty at level 0).
Notation "'succ' x" := (tm_succ x) (in custom stlc_tm at level 10,
                                     x custom stlc_tm at level 0) : stlc_scope.
Notation "'pred' x" := (tm_pred x) (in custom stlc_tm at level 10,
                                     x custom stlc_tm at level 0) : stlc_scope.
Notation "x * y" := (tm_mult x y) (in custom stlc_tm at level 95,
                                      right associativity) : stlc_scope.
Notation "'if0' x 'then' y 'else' z" :=
  (tm_if0 x y z) (in custom stlc_tm at level 0,
                    x custom stlc_tm at level 0,
                    y custom stlc_tm at level 0,
                    z custom stlc_tm at level 0) : stlc_scope.

Coercion tm_const : nat >-> tm.

Notation "S + T" :=
  (Ty_Sum S T) (in custom stlc_ty at level 3, left associativity).
Notation "'inl' T t" := (tm_inl T t) (in custom stlc_tm at level 10,
                                         T custom stlc_ty,
                                         t custom stlc_tm at level 0).
Notation "'inr' T t" := (tm_inr T t) (in custom stlc_tm at level 10,
                                         T custom stlc_ty,
                                         t custom stlc_tm at level 0).
Notation "'case' t0 'of' '|' 'inl' x1 '=>' t1 '|' 'inr' x2 '=>' t2" :=
  (tm_case t0 x1 t1 x2 t2) (in custom stlc_tm at level 200,
                               t0 custom stlc_tm at level 200,
                               x1 global,
                               t1 custom stlc_tm at level 200,
                               x2 global,
                               t2 custom stlc_tm at level 200,
                               left associativity).

Notation "X * Y" :=
  (Ty_Prod X Y) (in custom stlc_ty at level 2, X custom stlc_ty, Y custom stlc_ty at level 0) : stlc_scope.

Notation "( x ',' y )" := (tm_pair x y) (in custom stlc_tm at level 0,
                                                x custom stlc_tm,
                                                y custom stlc_tm) : stlc_scope.
Notation "t '.fst'" := (tm_fst t) (in custom stlc_tm at level 1) : stlc_scope.
Notation "t '.snd'" := (tm_snd t) (in custom stlc_tm at level 1) : stlc_scope.

Notation "'List' T" :=
  (Ty_List T) (in custom stlc_ty at level 4) : stlc_scope.
Notation "'List' T" := (Ty_List T) (at level 0) : stlc_scope.
Notation "'nil' T" := (tm_nil T) (in custom stlc_tm at level 0, T custom stlc_ty) : stlc_scope.
Notation "h '::' t" := (tm_cons h t) (in custom stlc_tm at level 2, right associativity) : stlc_scope.
Notation "'case' t1 'of' '|' 'nil' '=>' t2 '|' x '::' y '=>' t3" :=
  (tm_lcase t1 t2 x y t3) (in custom stlc_tm at level 200,
                              t1 custom stlc_tm at level 200,
                              t2 custom stlc_tm at level 0,
                              x global,
                              y global,
                              t3 custom stlc_tm at level 0,
                              left associativity) : stlc_scope.

Notation "'Unit'" :=
  (Ty_Unit) (in custom stlc_ty at level 0) : stlc_scope.
Notation "'unit'" := tm_unit (in custom stlc_tm at level 0) : stlc_scope.

Notation "'let' x '=' t1 'in' t2" :=
  (tm_let x t1 t2) (in custom stlc_tm at level 200) : stlc_scope.

Notation "'fix' t" := (tm_fix t) (in custom stlc_tm at level 200) : stlc_scope.

(* ----------------------------------------------------------------- *)
(** *** 替换 *)

Reserved Notation "'[' x ':=' s ']' t" (in custom stlc_tm at level 5, x global, s custom stlc_tm,
      t custom stlc_tm at next level, right associativity).

(** **** Exercise: 3 stars, standard (STLCExtended.subst) *)
Fixpoint subst (x : string) (s : tm) (t : tm) : tm :=
  match t with
  (* 纯 STLC *)
  | tm_var y =>
      if String.eqb x y then s else t
  | <{\y:T, t1}> =>
      if String.eqb x y then t else <{\y:T, [x:=s] t1}>
  | <{t1 t2}> =>
      <{([x:=s] t1) ([x:=s] t2)}>
  (* 数值 *)
  | tm_const _ =>
      t
  | <{succ t1}> =>
      <{succ ([x := s] t1)}>
  | <{pred t1}> =>
      <{pred ([x := s] t1)}>
  | <{t1 * t2}> =>
      <{ ([x := s] t1) * ([x := s] t2)}>
  | <{if0 t1 then t2 else t3}> =>
      <{if0 [x := s] t1 then [x := s] t2 else [x := s] t3}>
  (* 和 *)
  | <{inl T2 t1}> =>
      <{inl T2 ( [x:=s] t1) }>
  | <{inr T1 t2}> =>
      <{inr T1 ( [x:=s] t2) }>
  | <{case t0 of | inl y1 => t1 | inr y2 => t2}> =>
      <{case ([x:=s] t0) of
         | inl y1 => $(if String.eqb x y1 then t1 else <{ [x:=s] t1 }> )
         | inr y2 => $(if String.eqb x y2 then t2 else <{ [x:=s] t2 }> ) }>
  (* 列表 *)
  | <{nil T}> =>
      t
  | <{t1 :: t2}> =>
      <{ ([x:=s] t1) :: [x:=s] t2 }>
  | <{case t1 of | nil => t2 | y1 :: y2 => t3}> =>
      <{case ( [x:=s] t1 ) of
        | nil => [x:=s] t2
        | y1 :: y2 =>
        $(if String.eqb x y1 then
           t3
         else if String.eqb x y2 then t3
              else <{ [x:=s] t3 }>) }>
  (* 单元 *)
  | <{unit}> => <{unit}>

  (* 完成下列情形。 *)

  (* 二元组 *)
  (* FILL IN HERE *)
  (* let *)
  (* FILL IN HERE *)
  (* fix *)
  (* FILL IN HERE *)
  | _ => t  (* ……并在完成练习后删除此行 *)
  end

where "'[' x ':=' s ']' t" := (subst x s t) (in custom stlc_tm) : stlc_scope.

(* 用 reflexivity 确认下列测试成立： *)
Example substeg1 :
  <{ [z:=$0] (let w = z in z) }> = <{ let w = $0 in $0 }>.
Proof.
(*
  reflexivity.
*)
(* FILL IN HERE *) Admitted.

Example substeg2 :
  <{ [z:=$0] (let w = z in w) }> = <{ let w = $0 in w }>.
Proof.
(*
  reflexivity.
*)
(* FILL IN HERE *) Admitted.

Example substeg3 :
  <{ [z:=$0] (let y = succ $0 in z) }> = <{ let y = succ $0 in $0 }>.
Proof.
(*
  reflexivity.
*)
(* FILL IN HERE *) Admitted.

(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 归约 *)

(** 接下来我们定义语言的值。 *)

Inductive value : tm -> Prop :=
  (* 在纯 STLC 中，函数抽象是值： *)
  | v_abs : forall x T2 t1,
      value <{\x:T2, t1}>
  (* 数值是值： *)
  | v_nat : forall n : nat,
      value <{n}>
  (* 带标记的值也是值： *)
  | v_inl : forall v T1,
      value v ->
      value <{inl T1 v}>
  | v_inr : forall v T1,
      value v ->
      value <{inr T1 v}>
  (* 列表是值当且仅当其头部与尾部都是值： *)
  | v_lnil : forall T1, value <{nil T1}>
  | v_lcons : forall v1 v2,
      value v1 ->
      value v2 ->
      value <{v1 :: v2}>
  (* 单元总是值 *)
  | v_unit : value <{unit}>
  (* 若两个分量都是值，则二元组是值： *)
  | v_pair : forall v1 v2,
      value v1 ->
      value v2 ->
      value <{(v1, v2)}>.

Hint Constructors value : core.

Reserved Notation "t '-->' t'" (at level 40).

(** **** Exercise: 3 stars, standard (STLCExtended.step) *)
Inductive step : tm -> tm -> Prop :=
  (* 纯 STLC *)
  | ST_AppAbs : forall x T2 t1 v2,
         value v2 ->
         <{(\x:T2, t1) v2}> --> <{ [x:=v2]t1 }>
  | ST_App1 : forall t1 t1' t2,
         t1 --> t1' ->
         <{t1 t2}> --> <{t1' t2}>
  | ST_App2 : forall v1 t2 t2',
         value v1 ->
         t2 --> t2' ->
         <{v1 t2}> --> <{v1  t2'}>
  (* 数值 *)
  | ST_Succ : forall t1 t1',
         t1 --> t1' ->
         <{succ t1}> --> <{succ t1'}>
  | ST_SuccNat : forall n : nat,
         <{succ n}> --> <{ $(S n) }>
  | ST_Pred : forall t1 t1',
         t1 --> t1' ->
         <{pred t1}> --> <{pred t1'}>
  | ST_PredNat : forall n:nat,
         <{pred n}> --> <{ $(n - 1) }>
  | ST_Mulconsts : forall n1 n2 : nat,
         <{n1 * n2}> --> <{ $(n1 * n2) }>
  | ST_Mult1 : forall t1 t1' t2,
         t1 --> t1' ->
         <{t1 * t2}> --> <{t1' * t2}>
  | ST_Mult2 : forall v1 t2 t2',
         value v1 ->
         t2 --> t2' ->
         <{v1 * t2}> --> <{v1 * t2'}>
  | ST_If0 : forall t1 t1' t2 t3,
         t1 --> t1' ->
         <{if0 t1 then t2 else t3}> --> <{if0 t1' then t2 else t3}>
  | ST_If0_Zero : forall t2 t3,
         <{if0 $0 then t2 else t3}> --> t2
  | ST_If0_Nonzero : forall n t2 t3,
         <{if0 $(S n) then t2 else t3}> --> t3
  (* 和 *)
  | ST_Inl : forall t1 t1' T2,
        t1 --> t1' ->
        <{inl T2 t1}> --> <{inl T2 t1'}>
  | ST_Inr : forall t2 t2' T1,
        t2 --> t2' ->
        <{inr T1 t2}> --> <{inr T1 t2'}>
  | ST_Case : forall t0 t0' x1 t1 x2 t2,
        t0 --> t0' ->
        <{case t0 of | inl x1 => t1 | inr x2 => t2}> -->
        <{case t0' of | inl x1 => t1 | inr x2 => t2}>
  | ST_CaseInl : forall v0 x1 t1 x2 t2 T2,
        value v0 ->
        <{case inl T2 v0 of | inl x1 => t1 | inr x2 => t2}> --> <{ [x1:=v0]t1 }>
  | ST_CaseInr : forall v0 x1 t1 x2 t2 T1,
        value v0 ->
        <{case inr T1 v0 of | inl x1 => t1 | inr x2 => t2}> --> <{ [x2:=v0]t2 }>
  (* 列表 *)
  | ST_Cons1 : forall t1 t1' t2,
       t1 --> t1' ->
       <{t1 :: t2}> --> <{t1' :: t2}>
  | ST_Cons2 : forall v1 t2 t2',
       value v1 ->
       t2 --> t2' ->
       <{v1 :: t2}> --> <{v1 :: t2'}>
  | ST_Lcase1 : forall t1 t1' t2 x1 x2 t3,
       t1 --> t1' ->
       <{case t1 of | nil => t2 | x1 :: x2 => t3}> -->
       <{case t1' of | nil => t2 | x1 :: x2 => t3}>
  | ST_LcaseNil : forall T1 t2 x1 x2 t3,
       <{case nil T1 of | nil => t2 | x1 :: x2 => t3}> --> t2
  | ST_LcaseCons : forall v1 vl t2 x1 x2 t3,
       value v1 ->
       value vl ->
       <{case v1 :: vl of | nil => t2 | x1 :: x2 => t3}>
         -->  <{ [x2 := vl] ([x1 := v1] t3) }>

  (* 为下列扩展添加规则。 *)

  (* 二元组 *)
  (* FILL IN HERE *)
  (* let *)
  (* FILL IN HERE *)
  (* fix *)
  (* FILL IN HERE *)

  where "t '-->' t'" := (step t t').

(** [] *)

Notation multistep := (multi step).
Notation "t1 '-->*' t2" := (multistep t1 t2) (at level 40).

Hint Constructors step : core.

(* ----------------------------------------------------------------- *)
(** *** 定型 *)

Definition context := partial_map ty.

(** 接下来我们定义定型规则。
    它们几乎是上面所示推理规则的直接转写。 *)

Notation "x '|->' v ';' m " := (update m x v)
  (in custom stlc_tm at level 0, x global, v custom stlc_ty, right associativity) : stlc_scope.

Notation "x '|->' v " := (update empty x v)
  (in custom stlc_tm at level 0, x global, v custom stlc_ty) : stlc_scope.

Notation "'empty'" := empty (in custom stlc_tm) : stlc_scope.

Reserved Notation "<{ Gamma '|--' t '\in' T }>"
            (at level 0, Gamma custom stlc_tm at level 200, t custom stlc_tm, T custom stlc_ty).

(** **** Exercise: 3 stars, standard (STLCExtended.has_type) *)
Inductive has_type : context -> tm -> ty -> Prop :=
  (* 纯 STLC *)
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
  (* 数值 *)
  | T_Nat : forall Gamma (n : nat),
      <{ Gamma |-- n \in Nat }>
  | T_Succ : forall Gamma t,
      <{ Gamma |-- t \in Nat }> ->
      <{ Gamma |-- succ t \in Nat }>
  | T_Pred : forall Gamma t,
      <{ Gamma |-- t \in Nat }> ->
      <{ Gamma |-- pred t \in Nat }>
  | T_Mult : forall Gamma t1 t2,
      <{ Gamma |-- t1 \in Nat }> ->
      <{ Gamma |-- t2 \in Nat }> ->
      <{ Gamma |-- t1 * t2 \in Nat }>
  | T_If0 : forall Gamma t1 t2 t3 T0,
      <{ Gamma |-- t1 \in Nat }> ->
      <{ Gamma |-- t2 \in T0 }> ->
      <{ Gamma |-- t3 \in T0 }> ->
      <{ Gamma |-- if0 t1 then t2 else t3 \in T0 }>
  (* 和 *)
  | T_Inl : forall Gamma t1 T1 T2,
      <{ Gamma |-- t1 \in T1 }> ->
      <{ Gamma |-- (inl T2 t1) \in T1 + T2 }>
  | T_Inr : forall Gamma t2 T1 T2,
      <{ Gamma |-- t2 \in T2 }> ->
      <{ Gamma |-- (inr T1 t2) \in T1 + T2 }>
  | T_Case : forall Gamma t0 x1 T1 t1 x2 T2 t2 T3,
      <{ Gamma |-- t0 \in T1 + T2 }> ->
      <{ x1 |-> T1 ; Gamma |-- t1 \in T3 }> ->
      <{ x2 |-> T2 ; Gamma |-- t2 \in T3 }> ->
      <{ Gamma |-- case t0 of | inl x1 => t1 | inr x2 => t2 \in T3 }>
  (* 列表 *)
  | T_Nil : forall Gamma T1,
      <{ Gamma |-- nil T1 \in List T1 }>
  | T_Cons : forall Gamma t1 t2 T1,
      <{ Gamma |-- t1 \in T1 }> ->
      <{ Gamma |-- t2 \in List T1 }> ->
      <{ Gamma |-- t1 :: t2 \in List T1 }>
  | T_Lcase : forall Gamma t1 T1 t2 x1 x2 t3 T2,
      <{ Gamma |-- t1 \in List T1 }> ->
      <{ Gamma |-- t2 \in T2 }> ->
      <{ x1 |-> T1 ; x2 |-> List T1 ; Gamma |-- t3 \in T2 }> ->
      <{ Gamma |-- case t1 of | nil => t2 | x1 :: x2 => t3 \in T2 }>
  (* 单元 *)
  | T_Unit : forall Gamma,
      <{ Gamma |-- unit \in Unit }>

  (* 为下列扩展添加规则。 *)

  (* 二元组 *)
  (* FILL IN HERE *)
  (* let *)
  (* FILL IN HERE *)
  (* fix *)
  (* FILL IN HERE *)

where "<{ Gamma '|--' t '\in' T }>" := (has_type Gamma t T).

(** [] *)

Hint Constructors has_type : core.

(* ================================================================= *)
(** ** 示例 *)

(** **** Exercise: 5 stars, standard, optional (STLCExtended_examples)

    本节给出上文示例的形式化版本（外加若干其他示例）。

    对每个示例，一旦你实现了足够的定义使测试通过，
    就取消证明的注释，并把 [Admitted] 换成 [Qed]。

    开头的示例聚焦于特定特性；在继续为文件后面与该特性相关的
    情形扩展证明之前，你可以用它们确保对该特性的定义是合理的。
    后面的示例需要全部特性一起工作，
    所以等你填完所有定义后再回到这里。 *)

Module Examples.

(* ----------------------------------------------------------------- *)
(** *** 预备知识 *)

(** 首先，我们定义几个变量名： *)

Open Scope string_scope.
Notation x := "x".
Notation y := "y".
Notation a := "a".
Notation f := "f".
Notation g := "g".
Notation l := "l".
Notation k := "k".
Notation i1 := "i1".
Notation i2 := "i2".
Notation processSum := "processSum".
Notation n := "n".
Notation eq := "eq".
Notation m := "m".
Notation evenodd := "evenodd".
Notation even := "even".
Notation odd := "odd".
Notation eo := "eo".

(** 接下来是一点 Rocq 技巧，用于自动搜索定型推导。
    你不需要详细了解这部分，大致浏览一下即可。
    这样，将来需要为 [auto] 做自定义扩展时，知道该找什么。

    下面的 [Hint] 声明说，每当 [auto] 到达形如
    [(Gamma |-- (tm_app e1 e1) \in T)] 的目标时，
    应当考虑 [eapply T_App]，为中间类型 T1 留下存在性变量；
    [lcase] 类似。该变量随后会在为 [e1] 与 [e2]
    搜索定型推导的过程中被填入。
    我们还包含一条提示，在求解等式目标时「更努力一点」；
    这有助于自动化 [T_Var] 的使用（它把等式作为前提）。 *)

Hint Extern 2 (has_type _ (tm_app _ _) _) =>
  eapply T_App; auto : core.
Hint Extern 2 (has_type _ (tm_lcase _ _ _ _ _) _) =>
  eapply T_Lcase; auto : core.
Hint Extern 2 (_ = _) => compute; reflexivity : core.

(* ----------------------------------------------------------------- *)
(** *** 数值 *)

Module Numtest.

Definition tm_test :=
  <{if0
    (pred
      (succ
        (pred
          ($2 * $0))))
    then $5
    else $6}>.

Example typechecks :
  <{ empty |-- tm_test \in Nat }>.
Proof.
  unfold tm_test.
  (* 这里的定型推导相当深，因此我们需要把 [auto] 的
     最大搜索深度从默认的 5 增加到 10。 *)
  auto 10.
(* FILL IN HERE *) Admitted.

Example reduces :
  tm_test -->* 5.
Proof.
(*
  unfold tm_test. normalize.
*)
(* FILL IN HERE *) Admitted.

End Numtest.

(* ----------------------------------------------------------------- *)
(** *** 积 *)

Module ProdTest.

Definition tm_test :=
  <{(($5,$6),$7).fst.snd}>.

Example typechecks :
  <{ empty |-- tm_test \in Nat }>.
Proof. unfold tm_test. eauto. (* FILL IN HERE *) Admitted.

Example reduces :
  tm_test -->* 6.
Proof.
(*
  unfold tm_test. normalize.
*)
(* FILL IN HERE *) Admitted.

End ProdTest.

(* ----------------------------------------------------------------- *)
(** *** [let] *)

Module LetTest.

Definition tm_test :=
  <{let x = (pred $6) in
    (succ x)}>.

Example typechecks :
  <{ empty |-- tm_test \in Nat }>.
Proof. unfold tm_test. eauto.
(* FILL IN HERE *) Admitted.

Example reduces :
  tm_test -->* 6.
Proof.
(*
  unfold tm_test. normalize.
*)
(* FILL IN HERE *) Admitted.

End LetTest.

Module LetTest1.

Definition tm_test :=
  <{ let z = pred $6 in
     (succ z) }>.

Example typechecks :
  <{ empty |-- tm_test \in Nat }>.
Proof. unfold tm_test. eauto.
(* FILL IN HERE *) Admitted.

Example reduces :
  tm_test -->* 6.
Proof.
(*
  unfold tm_test. normalize.
*)
(* FILL IN HERE *) Admitted.

End LetTest1.

(* ----------------------------------------------------------------- *)
(** *** 和 *)

Module Sumtest1.

Definition tm_test :=
  <{ case (inl Nat $5) of
     | inl x => x
     | inr y => y }>.

Example typechecks :
  <{ empty |-- tm_test \in Nat }>.
Proof. unfold tm_test. eauto. (* FILL IN HERE *) Admitted.

Example reduces :
  tm_test -->* 5.
Proof.
(*
  unfold tm_test. normalize.
*)
(* FILL IN HERE *) Admitted.

End Sumtest1.

Module Sumtest2.

(* let processSum =
     \x:Nat+Nat.
        case x of
          inl n => n
          inr n => tm_test0 n then 1 else 0 in
   (processSum (inl Nat 5), processSum (inr Nat 5))    *)

Definition tm_test :=
  <{ let processSum =
     (\x:Nat + Nat,
       case x of
        | inl n => n
        | inr n => (if0 n then $1 else $0)) in
     (processSum (inl Nat $5), processSum (inr Nat $5)) }>.

Example typechecks :
  <{ empty |-- tm_test \in Nat * Nat }>.
Proof. unfold tm_test. eauto 10. (* FILL IN HERE *) Admitted.

Example reduces :
  tm_test -->* <{ ($5, $0) }>.
Proof.
(*
  unfold tm_test. normalize.
*)
(* FILL IN HERE *) Admitted.

End Sumtest2.

(* ----------------------------------------------------------------- *)
(** *** 列表 *)

Module ListTest.

(* let l = cons 5 (cons 6 (nil Nat)) in
   case l of
     nil => 0
   | x::y => x*x *)

Definition tm_test :=
  <{ let l = ($5 :: $6 :: (nil Nat)) in
     case l of
     | nil => $0
     | x :: y => (x * x) }>.

Example typechecks :
  <{ empty |-- tm_test \in Nat }>.
Proof. unfold tm_test. eauto. (* FILL IN HERE *) Admitted.

Example reduces :
  tm_test -->* 25.
Proof.
(*
  unfold tm_test. normalize.
*)
(* FILL IN HERE *) Admitted.

End ListTest.

(* ----------------------------------------------------------------- *)
(** *** [fix] *)

Module FixTest1.

Definition fact :=
  <{ fix
      (\f:Nat->Nat,
        \a:Nat,
         if0 a then $1 else (a * (f (pred a)))) }>.

(** （警告：你可能让 [fact] 通过了类型检查，但仍有某些规则是错的！） *)

Example typechecks :
  <{ empty |-- fact \in Nat -> Nat }>.
Proof. unfold fact. auto 10. (* FILL IN HERE *) Admitted.

Example reduces :
  <{ fact $4 }> -->* 24.
Proof.
(*
  unfold fact. normalize.
*)
(* FILL IN HERE *) Admitted.

End FixTest1.

Module FixTest2.

Definition map :=
  <{ \g:Nat->Nat,
       fix
         (\f:(List Nat)->(List Nat),
            \l:List Nat,
               case l of
               | nil => nil Nat
               | x::l => ((g x)::(f l))) }>.

Example typechecks :
  <{ empty |-- map \in
     (Nat -> Nat) -> (List Nat) -> (List Nat) }>.
Proof. unfold map. auto 10. (* FILL IN HERE *) Admitted.

Example reduces :
  <{ map (\a:Nat, succ a) ($1 :: $2 :: (nil Nat)) }>
  -->* <{ $2 :: $3 :: (nil Nat) }>.
Proof.
(*
  unfold map. normalize.
*)
(* FILL IN HERE *) Admitted.

End FixTest2.

Module FixTest3.

Definition equal :=
  <{ fix
        (\eq:Nat->Nat->Nat,
           \m:Nat, \n:Nat,
             if0 m then (if0 n then $1 else $0)
             else (if0 n
                   then $0
                   else (eq (pred m) (pred n)))) }>.

Example typechecks :
 <{ empty |-- equal \in Nat -> Nat -> Nat }>.
Proof. unfold equal. auto 10. (* FILL IN HERE *) Admitted.

Example reduces :
  <{ equal $4 $4 }> -->* 1.
Proof.
(*
  unfold equal. normalize.
*)
(* FILL IN HERE *) Admitted.
(* GRADE_THEOREM 0.25: reduces *)

Example reduces2 :
  <{ equal $4 $5 }> -->* 0.
Proof.
(*
  unfold equal. normalize.
*)
(* FILL IN HERE *) Admitted.
(* GRADE_THEOREM 0.25: reduces2 *)

End FixTest3.

Module FixTest4.

Definition eotest :=
  <{ let evenodd =
           fix
           (\eo: (Nat -> Nat) * (Nat -> Nat),
              (\n:Nat, if0 n then $1 else (eo.snd (pred n)),
               \n:Nat, if0 n then $0 else (eo.fst (pred n)))) in
     let even = evenodd.fst in
     let odd  = evenodd.snd in
     (even $3, even $4) }>.

Example typechecks :
  <{ empty |-- eotest \in Nat * Nat }>.
Proof. unfold eotest. eauto 30. (* FILL IN HERE *) Admitted.

Example reduces :
  eotest -->* <{ ($0, $1) }>.
Proof.
(*
  unfold eotest. eauto 10. normalize.
*)
(* FILL IN HERE *) Admitted.

End FixTest4.
End Examples.
(** [] *)

(* ================================================================= *)
(** ** 定型的性质 *)

(** 对这一扩充系统证明可归约性与保型性，
    与纯 STLC 基本相同（当然更长）。 *)

(* ----------------------------------------------------------------- *)
(** *** 可进性 *)

(** **** Exercise: 3 stars, standard (STLCExtended.progress)

    完成 [progress] 的证明。

    定理：假定 empty |-- t \in T。则要么
      1. t 是值，要么
      2. 对某个 t' 有 t --> t'。

    证明：对给定的定型推导归纳。 *)
Theorem progress : forall t T,
     <{ empty |-- t \in T }> ->
     value t \/ exists t', t --> t'.
Proof with eauto.
  intros t T Ht.
  remember empty as Gamma.
  generalize dependent HeqGamma.
  induction Ht; intros HeqGamma; subst.
  - (* T_Var *)
    (* 给定定型推导中的最后一条规则不可能是 [T_Var]，
       因为 [empty |-- x \in T] 永远不会成立
       （语境为空）。 *)
    discriminate H.
  - (* T_Abs *)
    (* 若最后使用的是 [T_Abs] 规则，则
       [t = \ x0 : T2, t1]，它是一个值。 *)
    left...
  - (* T_App *)
    (* 若最后应用的规则是 T_App，则 [t = t1 t2]，
       由规则形式可知
         [empty |-- t1 \in T1 -> T2]
         [empty |-- t2 \in T1]
       由归纳假设，t1 与 t2 各自要么是值，要么可步进。 *)
    right.
    destruct IHHt1; subst...
    + (* t1 是值 *)
      destruct IHHt2; subst...
      * (* t2 是值 *)
        (* 若 [t1] 与 [t2] 都是值，则可知
           [t1 = \x0 : T0, t11]，因为抽象是
           唯一可能具有箭头类型的值。但由 [ST_AppAbs]，
           [(\x0 : T0, t11) t2 --> [x:=t2]t11]。 *)
        destruct H; try solve_by_invert.
        exists <{ [x0 := t2]t1 }>...
      * (* t2 步进 *)
        (* 若 [t1] 是值且 [t2 --> t2']，
           则由 [ST_App2] 有 [t1 t2 --> t1 t2']。 *)
        destruct H0 as [t2' Hstp]. exists <{t1 t2'}>...
    + (* t1 步进 *)
      (* 最后，若 [t1 --> t1']，则由 [ST_App1] 有
         [t1 t2 --> t1' t2]。 *)
      destruct H as [t1' Hstp]. exists <{t1' t2}>...
  - (* T_Nat *)
    left...
  - (* T_Succ *)
    right.
    destruct IHHt...
    + (* t1 是值 *)
      destruct H; try solve_by_invert.
      exists <{ $(S n) }>...
    + (* t1 步进 *)
      destruct H as [t' Hstp].
      exists <{succ t'}>...
  - (* T_Pred *)
    right.
    destruct IHHt...
    + (* t1 是值 *)
      destruct H; try solve_by_invert.
      exists <{ $(n - 1) }>...
    + (* t1 步进 *)
      destruct H as [t' Hstp].
      exists <{pred t'}>...
  - (* T_Mult *)
    right.
    destruct IHHt1...
    + (* t1 是值 *)
      destruct IHHt2...
      * (* t2 是值 *)
        destruct H; try solve_by_invert.
        destruct H0; try solve_by_invert.
        exists <{ $(n * n0) }>...
      * (* t2 步进 *)
        destruct H0 as [t2' Hstp].
        exists <{t1 * t2'}>...
    + (* t1 步进 *)
      destruct H as [t1' Hstp].
      exists <{t1' * t2}>...
  - (* T_Test0 *)
    right.
    destruct IHHt1...
    + (* t1 是值 *)
      destruct H; try solve_by_invert.
      destruct n as [|n'].
      * (* n1=0 *)
        exists t2...
      * (* n1<>0 *)
        exists t3...
    + (* t1 步进 *)
      destruct H as [t1' H0].
      exists <{if0 t1' then t2 else t3}>...
  - (* T_Inl *)
    destruct IHHt...
    + (* t1 步进 *)
      right. destruct H as [t1' Hstp]...
      (* exists (tm_inl _ t1')... *)
  - (* T_Inr *)
    destruct IHHt...
    + (* t1 步进 *)
      right. destruct H as [t1' Hstp]...
      (* exists (tm_inr _ t1')... *)
  - (* T_Case *)
    right.
    destruct IHHt1...
    + (* t0 是值 *)
      destruct H; try solve_by_invert.
      * (* t0 是 inl *)
        exists <{ [x1:=v]t1 }>...
      * (* t0 是 inr *)
        exists <{ [x2:=v]t2 }>...
    + (* t0 步进 *)
      destruct H as [t0' Hstp].
      exists <{case t0' of | inl x1 => t1 | inr x2 => t2}>...
  - (* T_Nil *)
    left...
  - (* T_Cons *)
    destruct IHHt1...
    + (* 头部是值 *)
      destruct IHHt2...
      * (* 尾部步进 *)
        right. destruct H0 as [t2' Hstp].
        exists <{t1 :: t2'}>...
    + (* 头部步进 *)
      right. destruct H as [t1' Hstp].
      exists <{t1' :: t2}>...
  - (* T_Lcase *)
    right.
    destruct IHHt1...
    + (* t1 是值 *)
      destruct H; try solve_by_invert.
      * (* t1=tm_nil *)
        exists t2...
      * (* t1=tm_cons v1 v2 *)
        exists <{ [x2:=v2]([x1:=v1]t3) }>...
    + (* t1 步进 *)
      destruct H as [t1' Hstp].
      exists <{case t1' of | nil => t2 | x1 :: x2 => t3}>...
  - (* T_Unit *)
    left...

  (* 完成证明。 *)

  (* 二元组 *)
  (* FILL IN HERE *)
  (* let *)
  (* FILL IN HERE *)
  (* fix *)
  (* FILL IN HERE *)
(* FILL IN HERE *) Admitted.

(** [] *)

(* ================================================================= *)
(** ** 弱化 *)

(** 弱化断言与（自动化的）证明同原始 STLC 完全相同。
    （我们只需把 eauto 的搜索深度增加到 7。） *)

Lemma weakening : forall Gamma Gamma' t T,
     includedin Gamma Gamma' ->
     <{ Gamma  |-- t \in T }> ->
     <{ Gamma' |-- t \in T }>.
Proof.
  intros Gamma Gamma' t T H Ht.
  generalize dependent Gamma'.
  induction Ht; eauto 7 using includedin_update.
Qed.

Lemma weakening_empty : forall Gamma t T,
     <{ empty |-- t \in T }> ->
     <{ Gamma |-- t \in T }>.
Proof.
  intros Gamma t T.
  eapply weakening.
  discriminate.
Qed.

(* ----------------------------------------------------------------- *)
(** *** 替换 *)

(** **** Exercise: 2 stars, standard (STLCExtended.substitution_preserves_typing)

    完成 [substitution_preserves_typing] 的证明。 *)

Lemma substitution_preserves_typing : forall Gamma x U t v T,
  <{ x |-> U ; Gamma |-- t \in T }> ->
  <{ empty |-- v \in U }>  ->
  <{ Gamma |-- [x:=v]t \in T }>.
Proof with eauto.
  intros Gamma x U t v T Ht Hv.
  generalize dependent Gamma. generalize dependent T.
  (* 证明：对项 [t] 归纳。除 [var] 与 [abs] 外，
     多数情形直接由归纳假设得出。它们并非自动完成，
     因为我们必须推理变量如何相互作用。
     这些情形的证明与 STLC 中的类似。
     解释请读者参见 StlcProp.v。 *)
  induction t; intros T Gamma H;
  (* 每种情形我们都要用到 H 的推导 *)
    inversion H; clear H; subst; simpl; eauto.
  - (* var *)
    rename s into y. destruct (eqb_spec x y); subst.
    + (* x=y *)
      rewrite update_eq in H2.
      injection H2 as H2; subst.
      apply weakening_empty. assumption.
    + (* x<>y *)
      apply T_Var. rewrite update_neq in H2; auto.
  - (* abs *)
    rename s into y, t into S.
    destruct (eqb_spec x y); subst; apply T_Abs.
    + (* x=y *)
      rewrite update_shadow in H5. assumption.
    + (* x<>y *)
      apply IHt.
      rewrite update_permute; auto.

  - (* tm_case *)
    rename s into x1, s0 into x2.
    eapply T_Case...
    + (* 左分支 *)
      destruct (eqb_spec x x1); subst.
      * (* x = x1 *)
        rewrite update_shadow in H8. assumption.
      * (* x <> x1 *)
        apply IHt2.
        rewrite update_permute; auto.
    + (* 右分支 *)
      destruct (eqb_spec x x2); subst.
      * (* x = x2 *)
        rewrite update_shadow in H9. assumption.
      * (* x <> x2 *)
        apply IHt3.
        rewrite update_permute; auto.
  - (* tm_lcase *)
    rename s into y1, s0 into y2.
    eapply T_Lcase...
    destruct (eqb_spec x y1); subst.
    + (* x=y1 *)
      destruct (eqb_spec y2 y1); subst.
      * (* y2=y1 *)
        repeat rewrite update_shadow in H9.
        rewrite update_shadow.
        assumption.
      * rewrite update_permute in H9; [|assumption].
        rewrite update_shadow in H9.
        rewrite update_permute;  assumption.
    + (* x<>y1 *)
      destruct (eqb_spec x y2); subst.
      * (* x=y2 *)
        rewrite update_shadow in H9.
        assumption.
      * (* x<>y2 *)
        apply IHt3.
        rewrite (update_permute _ _ _ _ _ _ n0) in H9.
        rewrite (update_permute _ _ _ _ _ _ n) in H9.
        assumption.

  (* 完成证明。 *)

  (* FILL IN HERE *) Admitted.

(** [] *)

(* ----------------------------------------------------------------- *)
(** *** 保型性 *)

(** **** Exercise: 3 stars, standard (STLCExtended.preservation)

    完成 [preservation] 的证明。 *)

Theorem preservation : forall t t' T,
     <{ empty |-- t \in T }> ->
     t --> t'  ->
     <{ empty |-- t' \in T }>.
Proof with eauto.
  intros t t' T HT. generalize dependent t'.
  remember empty as Gamma.
  (* 证明：对给定的定型推导归纳。许多情形是矛盾的
     （[T_Var]、[T_Abs]）。我们只展示有趣的情形。
     再次请读者参见 StlcProp.v 中的解释。 *)
  induction HT;
    intros t' HE; subst; inversion HE; subst...
  - (* T_App *)
    inversion HE; subst...
    + (* ST_AppAbs *)
      apply substitution_preserves_typing with T2...
      inversion HT1...
  (* T_Case *)
  - (* ST_CaseInl *)
    inversion HT1; subst.
    eapply substitution_preserves_typing...
  - (* ST_CaseInr *)
    inversion HT1; subst.
    eapply substitution_preserves_typing...
  - (* T_Lcase *)
    + (* ST_LcaseCons *)
      inversion HT1; subst.
      apply substitution_preserves_typing with <{{List T1}}>...
      apply substitution_preserves_typing with T1...

  (* 完成证明。 *)

  (* fst 与 snd *)
  (* FILL IN HERE *)
  (* let *)
  (* FILL IN HERE *)
  (* fix *)
  (* FILL IN HERE *)
(* FILL IN HERE *) Admitted.

(** [] *)

End STLCExtended.

(* 2026-11-26 07:19 *)
