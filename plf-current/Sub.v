(** * Sub: 子类型化 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
From Stdlib Require Import Strings.String.
From PLF Require Import Maps.
From PLF Require Import Types.
From PLF Require Import Smallstep.
Set Default Goal Selector "!".

(* ################################################################# *)
(** * 概念 *)

(** 我们现在转向【子类型化|Subtyping】，它是（尤其是）
    【面向对象|Object-Oriented】编程语言的一项关键特性。 *)

(* ================================================================= *)
(** ** 引子 *)

(** 假设我们正在编写一个程序，其中涉及如下定义的两个【记录|Record】
    类型：

      Person  = {name:String, age:Nat}
      Student = {name:String, age:Nat, gpa:Nat}
*)

(** 在带记录的简单类型 lambda 演算中，项

      (\r:Person, (r.age)+1) {name="Pat",age=21,gpa=1}

   是不可定型的。它把一个想要两字段记录的函数，应用于一个实际
   提供了三字段的实参。而 [T_App] 规则要求：被应用函数的
   【定义域类型|Domain Type】必须与实参的类型精确匹配。

   但这很荒谬：我们给函数的是一个比它需要的【更好】的实参！
   函数体对其记录实参 [r] 唯一能做的事，就是从中投影出字段
   [age]。类型不允许做任何别的事情，而额外 [gpa] 字段的有无
   完全没有影响。因此直观看来，这个函数应当可以应用于任何
   至少具有 [age] 字段的记录值。

   更一般地，具有更多字段的记录，在「任何上下文中都至少一样好」
   于只具有其中一部分字段的记录。属于较长记录类型的任何值，
   都可以【安全地】用于期望较短记录类型的任何上下文。
   如果上下文期望较短类型的东西，而我们实际给出较长类型的东西，
   也不会出问题（形式化地说，程序不会卡住）。

   这里起作用的原理称为【子类型化】。
   我们说「[S] 是 [T] 的子类型」，记作 [S <: T]，
   如果类型 [S] 的值可以安全地用于任何期望类型 [T] 的值的上下文。
   子类型化的思想不仅适用于记录，也适用于语言中所有类型构造子，
   如函数、序对等。 *)

(** 安全【替换|Substitution】原理：

       - [S] 是 [T] 的【子类型|Subtype】，记作 [S <: T]，如果
         类型 [S] 的值可以安全地用于任何期望类型 [T] 的值的
         上下文。
*)

(* ================================================================= *)
(** ** 子类型化与面向对象语言 *)

(** 【子类型化】在许多编程语言中起着基础性作用，尤其是
    它处于面向对象语言及其库的设计核心。

    Java、C# 等语言中的【对象】可以看作一个记录。
    其中某些字段是函数（「方法」），某些字段是数据值
    （「字段」或「实例变量」）。
    在实参 [a1..an] 上调用对象 [o] 的方法 [m]，大致就是从 [o]
    投影出 [m] 字段，再把它应用于 [a1..an]。

    对象的类型称为【类】，在某些语言中也称【接口】。
    它描述对象提供哪些方法和哪些数据字段。
    类与接口通过【子类】和【子接口】关系相联系。
    属于子类（或子接口）的对象，必须提供属于超类（或超接口）
    的对象的全部方法和字段，外加可能还有一些额外的。

    子类的对象可以代替超类的对象使用。
    这一事实提供了某种程度的灵活性，对于组织复杂的库极为方便。
    例如，像 Java 的 Swing 框架这样的 GUI 工具包，可能会定义
    一个抽象接口 [Component]。
    它把所有具有图形表示、可显示在屏幕上并与用户交互的对象的
    公共字段和方法汇集在一起，例如典型 GUI 的按钮、复选框和
    滚动条。
    一个只依赖这一公共接口的方法，现在可以应用于这些
    对象中的任何一个。

    当然，真正的面向对象语言还包含许多别的特性。例如，字段
    可以被更新；字段和方法可以声明为「私有」的；类可以给出
    在构造对象时使用的【初始化器】；子类中的代码可以通过【继承】
    与超类中的代码协作；类可以有静态方法和字段；等等。

    为保持简单，我们不处理这些问题中的任何一个。
    事实上，我们甚至不再谈论对象或类。
    （如果你感兴趣，[Pierce 2002] (in Bib.v) 中有大量讨论。）
    取而代之，我们将在 STLC 的简化设定下研究
    子类 / 子接口关系背后的核心概念。 *)

(* ================================================================= *)
(** ** 包含规则 *)

(** 本章的目标是给简单类型 lambda 演算（以及 [MoreStlc] 中一些
    基本扩展）加上子类型化。这包含两个步骤：

      - 定义类型之间的二元【子类型关系|Subtype Relation】。

      - 丰富【定型关系|Typing Relation】，使其考虑子类型化。

    第二步实际上非常简单。我们只给定型关系加一条规则，即所谓的
    【包含规则|Subsumption Rule】：

                         Gamma |-- t1 \in T1     T1 <: T2
                         --------------------------------           (T_Sub)
                               Gamma |-- t1 \in T2

    直观地说，这条规则表明，「忘掉」我们关于一个项所知的某些
    信息是可以的。 *)

(** 例如，我们可能知道 [t1] 是一个两字段记录
    （例如 [T1 = {x:A->A, y:B->B}]），但选择忘掉其中一个字段
    （[T2 = {y:B->B}]），以便把 [t1] 传给一个只需要单字段记录的
    函数。 *)

(* ================================================================= *)
(** ** 子类型关系 *)

(** 第一步，即关系 [S <: T] 的定义，才是关键所在。我们逐条
    查看它的定义。 *)

(* ----------------------------------------------------------------- *)
(** *** 结构规则 *)

(** 首先，我们施加两条与任何特定类型构造子无关的
    【结构规则|Structural Rules】。
    一条是【传递】规则。直观地说，如果 [S] 比 [U] 更好
    （更丰富、更安全），而 [U] 比 [T] 更好，那么 [S] 就比 [T] 更好……

                              S <: U    U <: T
                              ----------------                        (S_Trans)
                                   S <: T

    ……另一条是【自反】规则，因为任何类型 [T] 当然都不比自己差：

                                   ------                              (S_Refl)
                                   T <: T
*)

(* ----------------------------------------------------------------- *)
(** *** 积类型 *)

(** 现在我们逐个考察各个类型构造子，先从【积类型|Product Types】开始。如果一个
    序对的每个分量都是另一个序对对应分量的子类型，我们就认为
    前者是后者的子类型。

                            S1 <: T1    S2 <: T2
                            --------------------                        (S_Prod)
                             S1 * S2 <: T1 * T2
*)

(* ----------------------------------------------------------------- *)
(** *** 箭头类型 *)

(** 【箭头类型|Arrow Types】的子类型规则不那么直观。
    假设我们有类型如下的函数 [f] 和 [g]：

       f : C -> Student
       g : (C->Person) -> D

    [f] 是一个产生 [Student] 类型记录的函数。
    [g] 是一个（高阶）函数，它期望实参是一个产生 [Person] 类型
    记录的函数。
    再假设 [Student] 是 [Person] 的子类型。
    那么应用 [g f] 是安全的，尽管它们的类型并不精确匹配。
    [g] 对 [f] 唯一能做的事，就是把它应用于某个（[C] 类型的）
    实参。结果实际上会是一个 [Student]，而 [g] 期望的是 [Person]。
    但这是安全的：[g] 接下来唯一能做的，就是投影出它知道的
    两个字段（[name] 和 [age]）。这些字段当然会出现在实际的
    字段之中。

    这个示例提示，箭头类型的子类型规则应当说：
    如果两个箭头类型的结果类型处于子类型关系中，
    它们就处于子类型关系中：

                                  S2 <: T2
                              ----------------                     (S_Arrow_Co)
                            S1 -> S2 <: S1 -> T2

    我们可以把它推广为允许两个箭头类型的参数也处于子类型
    关系中：

                            T1 <: S1    S2 <: T2
                            --------------------                      (S_Arrow)
                            S1 -> S2 <: T1 -> T2

    但注意参数类型是「反过来」的子类型：
    要得出 [S1->S2] 是 [T1->T2] 的子类型，必须有 [T1] 是 [S1]
    的子类型。箭头构造子在其第一个参数上是【逆变】的，
    在第二个参数上是【协变】的。

    下面是一个说明这一点的示例：

       f : Person -> C
       g : (Student -> C) -> D

    应用 [g f] 是安全的。[g] 的函数体对 [f] 唯一能做的，
    就是把它应用于某个 [Student] 类型的实参。
    由于 [f] 要求记录至少具有 [Person] 的字段，这总是行得通。
    所以 [Person -> C] 是 [Student -> C] 的子类型，
    因为 [Student] 是 [Person] 的子类型。

    直觉是，如果我们有类型 [S1->S2] 的函数 [f]，
    那么我们知道 [f] 接受类型 [S1] 的元素。
    显然，[f] 也会接受 [S1] 的任何子类型 [T1] 的元素。
    [f] 的类型还告诉我们它返回类型 [S2] 的元素。
    我们也可以把这些结果看作属于 [S2] 的任何
    【超类型|Supertype】 [T2]。
    因此，任何类型 [S1->S2] 的函数 [f]
    也可以看作具有类型 [T1->T2]。 *)

(* ----------------------------------------------------------------- *)
(** *** 记录 *)

(** 记录类型的子类型化又如何？ *)

(** 基本直觉是，用「更大的」记录代替「更小的」总是安全的。也
    就是说，给定一个记录类型，添加额外字段总是会得到一个子
    类型。如果某段代码期望具有字段 [x] 和 [y] 的记录，它完全
    可以接受具有字段 [x]、[y] 和 [z] 的记录；[z] 字段只会被
    忽略。例如，

    {name:String, age:Nat, gpa:Nat} <: {name:String, age:Nat}
    {name:String, age:Nat} <: {name:String}
    {name:String} <: {}

    这就是记录的所谓「宽度子类型化」。 *)

(** 我们也可以通过把记录类型某个字段的类型替换为其子类型来
    创建记录类型的子类型。
    如果某段代码期望具有类型 [T] 的字段 [x] 的记录，
    只要 [S] 是 [T] 的子类型，它就可以接受具有类型 [S] 的
    字段 [x] 的记录。例如，

    {x:Student} <: {x:Person}

    这就是所谓的「深度子类型化」。 *)

(** 最后，虽然记录类型的字段按特定顺序书写，顺序其实并不
    重要。例如，

    {name:String,age:Nat} <: {age:Nat,name:String}

    这就是所谓的「排列子类型化」。 *)

(** 我们【可以】用一条记录子类型规则把这些要求形式化如下：

                        forall jk in j1..jn,
                    exists ip in i1..im, such that
                          jk=ip and Sp <: Tk
                  ----------------------------------                    (S_Rcd)
                  {i1:S1...im:Sm} <: {j1:T1...jn:Tn}

    左边的记录应当具有右边记录的所有字段标签（可能还有更多）。
    公共字段的类型应当处于子类型关系中。

    然而，这条规则相当繁琐且难以阅读。
    因此它常被分解为三条更简单的规则。
    这些规则可以用 [S_Trans] 组合起来，达到完全相同的效果。 *)

(** 首先，给记录类型末尾添加字段会得到子类型：

                               n > m
                 ---------------------------------                 (S_RcdWidth)
                 {i1:T1...in:Tn} <: {i1:T1...im:Tm}

    我们可以用 [S_RcdWidth] 丢弃多字段记录中靠后的字段而保留
    靠前的字段，例如表明 [{age:Nat,name:String} <: {age:Nat}]。 *)

(** 其次，子类型化可以应用于复合记录类型的分量内部：

                       S1 <: T1  ...  Sn <: Tn
                  ----------------------------------               (S_RcdDepth)
                  {i1:S1...in:Sn} <: {i1:T1...in:Tn}

    例如，我们可以把 [S_RcdDepth] 和 [S_RcdWidth] 一起使用，
    表明 [{y:Student, x:Nat} <: {y:Person}]。 *)

(** 第三，子类型化可以重新排列字段。例如，我们想要
    [{name:String, gpa:Nat, age:Nat} <: Person]，但目前还
    没有完全做到：只用 [S_RcdDepth] 和 [S_RcdWidth]，我们
    只能从记录类型【末尾】丢弃字段。所以我们添加：

         {i1:S1...in:Sn} is a permutation of {j1:T1...jn:Tn}
         ---------------------------------------------------        (S_RcdPerm)
                  {i1:S1...in:Sn} <: {j1:T1...jn:Tn}
*)

(** 完全成熟的语言设计可能选择不采用所有这些子类型规则。
    例如在 Java 中：

    - 每个类成员（字段或方法）可以分配一个单一索引。
      随着子类中添加更多成员，会在「右边」添加新索引
      （即类不允许排列）。

    - 一个类可以实现多个接口，即所谓的接口「多重继承」
      （即接口允许排列）。

    - 在早期版本的 Java 中，子类不能改变其超类方法的参数或
      结果类型（即没有深度子类型化，或没有箭头子类型化，
      取决于你怎么看）。 *)

(** **** Exercise: 2 stars, standard, especially useful (arrow_sub_wrong)

    假设我们错误地把子类型化定义为在箭头类型左右两侧都是
    协变的：

                            S1 <: T1    S2 <: T2
                            --------------------                (S_Arrow_wrong)
                            S1 -> S2 <: T1 -> T2

    给出类型如下的具体函数 [f] 和 [g] 的示例……

       f : Student -> Nat
       g : (Person -> Nat) -> Nat

    ……使得应用 [g f] 在执行期间会卡住。（使用非形式化语法。
    无需形式化地证明该应用会卡住。）

*)

(* Do not modify the following line: *)
Definition manual_grade_for_arrow_sub_wrong : option (nat*string) := None.
(** [] *)

(* ----------------------------------------------------------------- *)
(** *** Top *)

(** 最后，给子类型关系一个最大元是很方便的。
    也就是一个位于所有其它类型之上、并被所有（良定型的）值
    所占据的类型。我们通过给语言添加一个称为 [Top] 的新类型
    常量，以及一条把它置于子类型关系中所有其它类型之上的
    子类型规则来做到这一点：

                                   --------                             (S_Top)
                                   S <: Top

    [Top] 类型类似于 Java 和 C# 中的 [Object] 类型。 *)

(* ----------------------------------------------------------------- *)
(** *** 小结 *)

(** 总之，我们通过从纯 STLC（基于某组基类型）出发，然后……

    - 添加基类型 [Top]，

    - 给定型关系添加包含规则

                         Gamma |-- t1 \in T1     T1 <: T2
                         --------------------------------            (T_Sub)
                               Gamma |-- t1 \in T2

      ，以及

    - 按如下方式定义子类型关系：

                              S <: U    U <: T
                              ----------------                        (S_Trans)
                                   S <: T

                                   ------                              (S_Refl)
                                   T <: T

                                   --------                             (S_Top)
                                   S <: Top

                            S1 <: T1    S2 <: T2
                            --------------------                       (S_Prod)
                             S1 * S2 <: T1 * T2

                            T1 <: S1    S2 <: T2
                            --------------------                      (S_Arrow)
                            S1 -> S2 <: T1 -> T2

                               n > m
                 ---------------------------------                 (S_RcdWidth)
                 {i1:T1...in:Tn} <: {i1:T1...im:Tm}

                       S1 <: T1  ...  Sn <: Tn
                  ----------------------------------               (S_RcdDepth)
                  {i1:S1...in:Sn} <: {i1:T1...in:Tn}

         {i1:S1...in:Sn} is a permutation of {j1:T1...jn:Tn}
         ---------------------------------------------------        (S_RcdPerm)
                  {i1:S1...in:Sn} <: {j1:T1...jn:Tn}
*)

(* ================================================================= *)
(** ** 习题 *)

(** 下列「思考题」稍后会作为形式化习题再次出现。 *)

(** **** Exercise: 1 star, standard, optional (subtype_instances_tf_1)

    假设我们有类型 [S]、[T]、[U] 和 [V]，满足 [S <: T] 和
    [U <: V]。下列子类型断言哪些为真？在每条后面写 _true_ 或
    _false_。（这里的 [A]、[B] 和 [C] 是像 [Bool]、[Nat] 等
    那样的基类型。）

    - [T->S <: T->S]

    - [Top->U <: S->Top]

    - [(C->C) -> (A*B)  <:  (C->C) -> (Top*B)]

    - [T->T->U <: S->S->V]

    - [(T->T)->U <: (S->S)->V]

    - [((T->S)->T)->U <: ((S->T)->S)->V]

    - [S*V <: T*U]

    [] *)

(** **** Exercise: 2 stars, standard (subtype_order)

    下列类型关于子类型化恰好构成一个线性序：
    - [Top]
    - [Top -> Student]
    - [Student -> Person]
    - [Student -> Top]
    - [Person -> Student]

把这些类型从最特殊到最一般排序。

类型 [Top->Top->Student] 在这个序中的位置是什么？
说明 [Top -> (Top -> Student)] 与上面五个类型各自如何比较。
它可能与其中一些无关。
*)

(* Do not modify the following line: *)
Definition manual_grade_for_subtype_order : option (nat*string) := None.
(** [] *)

(** **** Exercise: 1 star, standard (subtype_instances_tf_2)

    下列语句哪些为真？在每条后面写 _true_ 或 _false_。

      forall S T,
          S <: T  ->
          S->S   <:  T->T

      forall S,
           S <: A->A ->
           exists T,
              S = T->T  /\  T <: A

      forall S T1 T2,
           (S <: T1 -> T2) ->
           exists S1 S2,
              S = S1 -> S2  /\  T1 <: S1  /\  S2 <: T2

      exists S,
           S <: S->S

      exists S,
           S->S <: S

      forall S T1 T2,
           S <: T1*T2 ->
           exists S1 S2,
              S = S1*S2  /\  S1 <: T1  /\  S2 <: T2
*)

(* Do not modify the following line: *)
Definition manual_grade_for_subtype_instances_tf_2 : option (nat*string) := None.
(** [] *)

(** **** Exercise: 1 star, standard (subtype_concepts_tf)

    下列语句哪些为真，哪些为假？
    - 存在一个类型，它是其它每个类型的超类型。

    - 存在一个类型，它是其它每个类型的子类型。

    - 存在一个序对类型，它是其它每个序对类型的超类型。

    - 存在一个序对类型，它是其它每个序对类型的子类型。

    - 存在一个箭头类型，它是其它每个箭头类型的超类型。

    - 存在一个箭头类型，它是其它每个箭头类型的子类型。

    - 在子类型关系中存在一条由互不相同的类型构成的无穷下降
      链，即一列类型 [S0]、[S1] 等，使得所有 [Si] 互不相同，
      且每个 [S(i+1)] 都是 [Si] 的子类型。

    - 在子类型关系中存在一条由互不相同的类型构成的无穷【上升】
      链，即一列类型 [S0]、[S1] 等，使得所有 [Si] 互不相同，
      且每个 [S(i+1)] 都是 [Si] 的超类型。

*)

(* Do not modify the following line: *)
Definition manual_grade_for_subtype_concepts_tf : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard (proper_subtypes)

    下列语句是真的还是假的？简要解释你的答案。（这里 [Base n]
    代表一个基类型，其中 [n] 是代表基类型名称的字符串。参见
    下面的语法一节。）

    forall T,
         ~(T = Bool \/ exists n, T = Base n) ->
         exists S,
            S <: T  /\  S <> T
*)

(* Do not modify the following line: *)
Definition manual_grade_for_proper_subtypes : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard (small_large_1)
   - 使下列断言为真的【最小】类型 [T]（「最小」指关于子类型
     关系）是什么？（假设基类型中有 [Unit]，并有作为该类型
     常量的 [unit]。）

       empty |-- (\p:T*Top, p.fst) ((\z:A,z), unit) \in A->A

   - 使同一断言为真的【最大】类型 [T] 是什么？

*)

(* Do not modify the following line: *)
Definition manual_grade_for_small_large_1 : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard (small_large_2)
   - 使下列断言为真的【最小】类型 [T] 是什么？

       empty |-- (\p:(A->A * B->B), p) ((\z:A,z), (\z:B,z)) \in T

   - 使同一断言为真的【最大】类型 [T] 是什么？

*)

(* Do not modify the following line: *)
Definition manual_grade_for_small_large_2 : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (small_large_3)
   - 使下列断言为真的【最小】类型 [T] 是什么？

       a:A |-- (\p:(A*T), (p.snd) (p.fst)) (a, \z:A,z) \in A

   - 使同一断言为真的【最大】类型 [T] 是什么？

    [] *)



(** **** Exercise: 2 stars, standard (small_large_4)
   - 使下列断言为真的【最小】类型 [T]（如果存在）是什么？

       exists S,
         empty |-- (\p:(A*T), (p.snd) (p.fst)) \in S

   - 使同一断言为真的【最大】类型 [T] 是什么？

*)

(* Do not modify the following line: *)
Definition manual_grade_for_small_large_4 : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard (smallest_1)

    使下列断言为真的【最小】类型 [T]（如果存在）是什么？

      exists S t,
        empty |-- (\x:T, x x) t \in S
*)

(* Do not modify the following line: *)
Definition manual_grade_for_smallest_1 : option (nat*string) := None.
(** [] *)

(** **** Exercise: 2 stars, standard (smallest_2)

    使下列断言为真的【最小】类型 [T] 是什么？

      empty |-- (\x:Top, x) ((\z:A,z) , (\z:B,z)) \in T
*)

(* Do not modify the following line: *)
Definition manual_grade_for_smallest_2 : option (nat*string) := None.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (count_supertypes)

    记录类型 [{x:A, y:C->C}] 有多少个超类型？
    也就是满足 [{x:A, y:C->C} <: T] 的不同类型 [T] 有多少个？
    （如果两个类型写法不同，即使它们互为子类型，我们也视为不同的。
    例如 [{x:A,y:B}] 和 [{y:B,x:A}] 是不同的。）

    [] *)

(** **** Exercise: 2 stars, standard (pair_permutation)

    积类型的子类型规则

                            S1 <: T1    S2 <: T2
                            --------------------                        (S_Prod)
                               S1*S2 <: T1*T2

    直观上对应于记录的「深度」子类型规则。沿用这个类比，我们
    可以考虑为积添加一条「排列」规则

                                   --------------
                                   T1*T2 <: T2*T1

    这是个好主意吗？简要解释为什么是或为什么不是。

*)

(* Do not modify the following line: *)
Definition manual_grade_for_pair_permutation : option (nat*string) := None.
(** [] *)

(* ################################################################# *)
(** * 形式化定义 *)

Module STLCSub.

(** 形式化上面讨论所需的大部分定义，尤其是语言的语法和操作
    语义，与上一章所见的完全相同。我们只需要用包含规则扩展
    定型关系，并为子类型关系添加新的 [Inductive] 定义。
    先做相同的部分。 *)

(** 我们把积纳入类型和项的语法，但暂时不纳入其它任何地方。
    下面的 [products] 习题会要求你扩展值关系、操作语义、
    子类型关系和定型关系的定义，并扩展【进展|Progress】与
    【保持|Preservation】的证明，以完全支持积。 *)

(* ================================================================= *)
(** ** 核心定义 *)

(* ----------------------------------------------------------------- *)
(** *** 语法 *)

(** 在本章其余部分，我们只形式化基类型、布尔值、箭头类型、
    [Unit] 和 [Top]，省略记录类型，并把积类型留作习题。
    为了示例更有趣，我们会添加一组任意的基类型，如 [String]、
    [Float] 等。
    （由于它们只是用于示例，我们不会费心为这些基类型添加任何
    运算，但我们可以很容易地做到。） *)

Inductive ty : Type :=
  | Ty_Top   : ty
  | Ty_Bool  : ty
  | Ty_Base  : string -> ty
  | Ty_Arrow : ty -> ty -> ty
  | Ty_Unit  : ty
  | Ty_Prod : ty -> ty -> ty
.

Inductive tm : Type :=
  | tm_var : string -> tm
  | tm_app : tm -> tm -> tm
  | tm_abs : string -> ty -> tm -> tm
  | tm_true : tm
  | tm_false : tm
  | tm_if : tm -> tm -> tm -> tm
  | tm_unit : tm
  | tm_pair : tm -> tm -> tm
  | tm_fst : tm -> tm
  | tm_snd : tm -> tm
.

Declare Custom Entry stlc_ty.
Declare Custom Entry stlc_tm.
Declare Scope stlc_scope.
Open Scope stlc_scope.

Notation "x" := x (in custom stlc_ty at level 0, x global) : stlc_scope.

Notation "<{{ x }}>" := x (x custom stlc_ty).

Notation "( t )" := t (in custom stlc_ty at level 0, t custom stlc_ty) : stlc_scope.
Notation "S -> T" := (Ty_Arrow S T) (in custom stlc_ty at level 99, right associativity) : stlc_scope.

Notation "$( t )" := t (in custom stlc_ty at level 0, t constr) : stlc_scope.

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

Notation "'Base' x" := (Ty_Base x) (in custom stlc_ty at level 0, x constr at level 0) : stlc_scope.

Notation "'Unit'" :=
  (Ty_Unit) (in custom stlc_ty at level 0) : stlc_scope.
Notation "'unit'" := tm_unit (in custom stlc_tm at level 0) : stlc_scope.

Notation "X * Y" :=
  (Ty_Prod X Y) (in custom stlc_ty at level 2, X custom stlc_ty, Y custom stlc_ty at level 0).

Notation "( x ',' y )" := (tm_pair x y) (in custom stlc_tm at level 0,
                                                x custom stlc_tm,
                                                y custom stlc_tm) : stlc_scope.
Notation "t '.fst'" := (tm_fst t) (in custom stlc_tm at level 1) : stlc_scope.
Notation "t '.snd'" := (tm_snd t) (in custom stlc_tm at level 1) : stlc_scope.

Notation "'Top'" := (Ty_Top) (in custom stlc_ty at level 0) : stlc_scope.

(* ----------------------------------------------------------------- *)
(** *** 替换 *)

(** 替换的定义与纯 STLC 中完全相同。 *)

Reserved Notation "'[' x ':=' s ']' t" (in custom stlc_tm at level 5, x global, s custom stlc_tm,
      t custom stlc_tm at next level, right associativity).

Fixpoint subst (x : string) (s : tm) (t : tm) : tm :=
  match t with
  | tm_var y =>
      if String.eqb x y then s else t
  | <{\y:T, t1}> =>
      if String.eqb x y then t else <{\y:T, [x:=s] t1}>
  | <{t1 t2}> =>
      <{([x:=s] t1) ([x:=s] t2)}>
  | <{true}> =>
      <{true}>
  | <{false}> =>
      <{false}>
  | <{if t1 then t2 else t3}> =>
      <{if ([x:=s] t1) then ([x:=s] t2) else ([x:=s] t3)}>
  | <{unit}> =>
      <{unit}>
  | <{ (t1, t2) }> =>
      <{( [x:=s] t1, [x:=s] t2 )}>
  | <{t0.fst}> =>
      <{ ([x:=s] t0).fst}>
  | <{t0.snd}> =>
      <{ ([x:=s] t0).snd}>
  end
where "'[' x ':=' s ']' t" := (subst x s t) (in custom stlc_tm) : stlc_scope.

(* ----------------------------------------------------------------- *)
(** *** 归约 *)

(** [value] 和 [step] 的定义也类似。 *)

Inductive value : tm -> Prop :=
  | v_abs : forall x T2 t1,
      value <{\x:T2, t1}>
  | v_true :
      value <{true}>
  | v_false :
      value <{false}>
  | v_unit :
      value <{unit}>
.

Hint Constructors value : core.

Reserved Notation "t '-->' t'" (at level 40).

Inductive step : tm -> tm -> Prop :=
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
  | ST_IfTrue : forall t1 t2,
      <{if true then t1 else t2}> --> t1
  | ST_IfFalse : forall t1 t2,
      <{if false then t1 else t2}> --> t2
  | ST_If : forall t1 t1' t2 t3,
      t1 --> t1' ->
      <{if t1 then t2 else t3}> --> <{if t1' then t2 else t3}>
where "t '-->' t'" := (step t t').

Hint Constructors step : core.

(* ================================================================= *)
(** ** 子类型化 *)

(** 现在我们来到有趣的部分。我们首先定义子类型关系，并
    发展它的一些重要技术性质。 *)

(** 子类型关系的定义正如我们在动机讨论中所勾勒的那样。 *)

Reserved Notation "T '<:' U" (at level 40).

Inductive subtype : ty -> ty -> Prop :=
  | S_Refl : forall T,
      T <: T
  | S_Trans : forall S U T,
      S <: U ->
      U <: T ->
      S <: T
  | S_Top : forall S,
      S <: <{{ Top }}>
  | S_Arrow : forall S1 S2 T1 T2,
      T1 <: S1 ->
      S2 <: T2 ->
      <{{ S1->S2 }}> <: <{{ T1->T2 }}>
where "T '<:' U" := (subtype T U).

(** 注意，我们不需要为基类型（[Bool] 和 [Base]）添加任何特殊
    规则：它们通过 [S_Refl] 自动是自身的子类型。
    它们通过 [S_Top] 自动是 [Top] 的子类型。
    这正是我们想要的全部。 *)

Hint Constructors subtype : core.

Module Examples.

Open Scope string_scope.
Notation x := "x".
Notation y := "y".
Notation z := "z".

Notation A := <{{ Base "A" }}>.
Notation B := <{{ Base "B" }}>.
Notation C := <{{ Base "C" }}>.

Notation String := <{{ Base "String" }}>.
Notation Float := <{{ Base "Float" }}>.
Notation Integer := <{{ Base "Integer" }}>.

Example subtyping_example_0 :
  <{{ C->Bool }}> <: <{{ C->Top }}>.
Proof. auto. Qed.

(** **** Exercise: 2 stars, standard, optional (subtyping_judgements)

    （在你完成给语言添加积类型之前，把本习题留作 [Admitted]
    。参见习题 [products]，至少到文件的这个位置为止。）

    回想一下，在 [MoreStlc] 一章中，可选小节「编码记录」
    描述了如何把记录编码为序对。使用这种编码，定义表示下列
    记录类型的序对类型：

    Person := { name : String }
    Student := { name : String ; gpa : Float }
    Employee := { name : String ; ssn : Integer }
*)
Definition Person : ty
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.
Definition Student : ty
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.
Definition Employee : ty
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

(** 现在使用子类型关系的定义证明下列事实： *)

Example sub_student_person :
  Student <: Person.
Proof.
(* FILL IN HERE *) Admitted.

Example sub_employee_person :
  Employee <: Person.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** 下列事实在 Rocq 中大多容易证明。为了从习题中充分获益，
    请确保你也理解如何在纸上证明它们！ *)

(** **** Exercise: 1 star, standard, optional (subtyping_example_1) *)
Example subtyping_example_1 :
  <{{ Top->Student }}> <:  <{{ (C->C)->Person }}>.
Proof with eauto.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard, optional (subtyping_example_2) *)
Example subtyping_example_2 :
  <{{ Top->Person }}> <: <{{ Person->Top }}>.
Proof with eauto.
  (* FILL IN HERE *) Admitted.
(** [] *)

End Examples.

(* ================================================================= *)
(** ** 定型 *)

(** 定型关系唯一的变化是添加了包含规则 [T_Sub]。 *)

Definition context := partial_map ty.

Notation "x '|->' v ';' m " := (update m x v)
  (in custom stlc_tm at level 0, x constr at level 0, v  custom stlc_ty, right associativity) : stlc_scope.

Notation "x '|->' v " := (update empty x v)
  (in custom stlc_tm at level 0, x constr at level 0, v custom stlc_ty) : stlc_scope.

Notation "'empty'" := empty (in custom stlc_tm) : stlc_scope.

Reserved Notation "<{ Gamma '|--' t '\in' T }>"
            (at level 0, Gamma custom stlc_tm at level 200, t custom stlc_tm, T custom stlc_ty).

Inductive has_type : context -> tm -> ty -> Prop :=
  (* Pure STLC, same as before: *)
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
  | T_Unit : forall Gamma,
      <{ Gamma |-- unit \in Unit }>
  (* New rule of subsumption: *)
  | T_Sub : forall Gamma t1 T1 T2,
      <{ Gamma |-- t1 \in T1 }> ->
      T1 <: T2 ->
      <{ Gamma |-- t1 \in T2 }>

where "<{ Gamma '|--' t '\in' T }>" := (has_type Gamma t T) : stlc_scope.

Hint Constructors has_type : core.

Module Examples2.
Import Examples.

(** 在给语言添加积类型之后做下列习题。对每个非形式化的定型
    判断，把它写成 Rocq 中的形式语句并证明它。 *)

(** **** Exercise: 1 star, standard, optional (typing_example_0) *)
(* empty |-- ((\z:A,z), (\z:B,z)) \in (A->A * B->B) *)
(* FILL IN HERE

    [] *)

(** **** Exercise: 2 stars, standard, optional (typing_example_1) *)
(* empty |-- (\x:(Top * B->B), x.snd) ((\z:A,z), (\z:B,z))
         \in B->B *)
(* FILL IN HERE

    [] *)

(** **** Exercise: 2 stars, standard, optional (typing_example_2) *)
(* empty |-- (\z:(C->C)->(Top * B->B), (z (\x:C,x)).snd)
              (\z:C->C, ((\z:A,z), (\z:B,z)))
         \in B->B *)
(* FILL IN HERE

    [] *)

End Examples2.

(* ################################################################# *)
(** * 性质 *)

(** 我们想要检查的系统基本性质与往常一样：进展与保持。
    与给 STLC 添加引用的扩展（[References] 一章）不同，
    我们不需要改变这些性质的【陈述】来考虑子类型化。
    不过，它们的证明确实会变得稍微复杂一些。 *)

(* ================================================================= *)
(** ** 子类型化的反演引理 *)

(** 在考察定型关系的性质之前，我们需要确立子类型关系的几个
    关键结构性质：
       - [Bool] 是 [Bool] 的唯一子类型，且
       - 箭头类型的每个子类型本身都是箭头类型。 *)

(** 这些称为【反演引理】，因为它们在证明中起着与内置
    [inversion] 策略类似的作用。
    给定存在某个子类型语句 [S <: T] 的导出式，
    以及关于 [S] 和/或 [T] 形状的某些约束的假设，
    每个反演引理都会推断该导出式必定是什么样子。
    由此我们可以知道更多关于 [S] 和 [T] 的形状，
    以及它们的分量之间是否存在子类型关系。 *)

(** **** Exercise: 2 stars, standard, optional (sub_inversion_Bool) *)
Lemma sub_inversion_Bool : forall U,
     U <: <{{ Bool }}> ->
     U = <{{ Bool }}>.
Proof with auto.
  intros U Hs.
  remember <{{ Bool }}> as V.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard (sub_inversion_arrow) *)
Lemma sub_inversion_arrow : forall U V1 V2,
     U <: <{{ V1->V2 }}> ->
     exists U1 U2,
     U = <{{ U1->U2 }}> /\ V1 <: U1 /\ U2 <: V2.
Proof with eauto.
  intros U V1 V2 Hs.
  remember <{{ V1->V2 }}> as V.
  generalize dependent V2. generalize dependent V1.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 对其它类型还有额外的【反演引理】：
       - [Unit] 是 [Unit] 的唯一子类型，且
       - [Base n] 是 [Base n] 的唯一子类型，且
       - [Top] 是 [Top] 的唯一超类型。 *)

(** **** Exercise: 2 stars, standard, optional (sub_inversion_Unit) *)
Lemma sub_inversion_Unit : forall U,
     U <: <{{ Unit }}> ->
     U = <{{ Unit }}>.
Proof with auto.
  intros U Hs.
  remember <{{ Unit }}> as V.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (sub_inversion_Base) *)
Lemma sub_inversion_Base : forall U s,
     U <: <{{ Base s }}> ->
     U = <{{ Base s }}>.
Proof with auto.
  intros U s Hs.
  remember <{{ Base s }}> as V.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (sub_inversion_Top) *)
Lemma sub_inversion_Top : forall U,
     <{{ Top }}> <: U ->
     U = <{{ Top }}>.
Proof with auto.
  intros U Hs.
  remember <{{ Top }}> as V.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** 典范形式 *)

(** 进展定理的证明，即良定型的非值总能走一步，不需要
    改变太多：我们只需要一处小的精化。
    当所讨论的项是应用 [t1 t2]、且 [t1] 和 [t2] 都是值时，
    我们需要知道 [t1] 具有 lambda 抽象的【形式】，
    以便应用 [ST_AppAbs] 归约规则。
    在普通 STLC 中，这是显然的：
    我们知道 [t1] 具有函数类型 [T11->T12]。
    能给值赋予函数类型的规则只有一条，即规则 [T_Abs]。
    该规则结论的形式迫使 [t1] 是一个抽象。

    在带子类型化的 STLC 中，这个推理不太行得通。
    还有另一条规则可以用来表明一个值具有函数类型：包含规则。
    幸运的是，这种可能性不会改变太多。
    如果用来表明 [Gamma |-- t1 \in T11->T12] 的最后一条规则是
    包含，那么存在某个主体也是 [t1] 的【子】导出式。
    我们可以做归纳推理，直到最终落到使用 [T_Abs]。

    这段推理被封装在下列引理中。
    它告诉我们函数类型可能的【典范形式|Canonical Forms】（即值）。 *)

(** **** Exercise: 3 stars, standard, optional (canonical_forms_of_arrow_types) *)
Lemma canonical_forms_of_arrow_types : forall Gamma s T1 T2,
  <{ Gamma |-- s \in T1->T2 }> ->
  value s ->
  exists x S1 s2,
     s = <{\x:S1,s2}>.
Proof with eauto.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** 类似地，类型 [Bool] 的典范形式是常量 [tm_true] 和
    [tm_false]。 *)

Lemma canonical_forms_of_Bool : forall Gamma s,
  <{ Gamma |-- s \in Bool }> ->
  value s ->
  s = tm_true \/ s = tm_false.
Proof with eauto.
  intros Gamma s Hty Hv.
  remember <{{ Bool }}> as T.
  induction Hty; try solve_by_invert...
  - (* T_Sub *)
    subst. apply sub_inversion_Bool in H. subst...
Qed.

(* ================================================================= *)
(** ** 进展 *)

(** 进展的证明现在与纯 STLC 的证明完全一样，只是在几处
    我们调用典范形式引理……

    【定理】（进展）：对任何项 [t] 和类型 [T]，如果
    [empty |-- t \in T]，那么 [t] 是值，或者对某个项 [t'] 有
    [t --> t']。

    【证明】：设给定 [t] 和 [T]，满足 [empty |-- t \in T]。
    对定型导出式做归纳。

    [T_Abs]、[T_Unit]、[T_True] 和 [T_False] 的情形是直接的，
    因为抽象、[unit]、[true] 和 [false] 已经是值。
    [T_Var] 的情形是空的，因为空语境中不能给变量定型。其余
    情形更有趣：

    - 如果定型导出式的最后一步使用规则 [T_App]，那么存在项
      [t1]、[t2] 和类型 [T1]、[T2]，使得 [t = t1 t2]、
      [T = T2]、[empty |-- t1 \in T1 -> T2] 且
      [empty |-- t2 \in T1]。此外，由归纳假设，[t1] 或者是值
      或者能走一步，[t2] 或者是值或者能走一步。有三种可能
      需要考虑：

      - 首先，假设对某个项 [t1'] 有 [t1 --> t1']。那么由
        [ST_App1] 有 [t1 t2 --> t1' t2]。

      - 其次，假设 [t1] 是值，且对某个项 [t2'] 有
        [t2 --> t2']。那么由规则 [ST_App2] 有
        [t1 t2 --> t1 t2']，因为 [t1] 是值。

      - 第三，假设 [t1] 和 [t2] 都是值。由箭头类型的典范形式
        引理，我们知道 [t1] 对某个 [x]、[S1] 和 [s2] 具有形式
        [\x:S1,s2]。但随后由 [ST_AppAbs] 有
        [(\x:S1,s2) t2 --> [x:=t2]s2]，因为 [t2] 是值。

    - 如果导出式的最后一步使用规则 [T_If]，那么存在项 [t1]、
      [t2] 和 [t3]，使得 [t = if t1 then t2 else t3]，且
      [empty |-- t1 \in Bool]、[empty |-- t2 \in T] 且
      [empty |-- t3 \in T]。此外，由归纳假设，[t1] 或者是值
      或者能走一步。

       - 如果 [t1] 是值，那么由布尔值的典范形式引理，
         [t1 = true] 或 [t1 = false]。无论哪种情况，[t] 都能
         走一步，使用规则 [ST_IfTrue] 或 [ST_IfFalse]。

       - 如果 [t1] 能走一步，那么由规则 [ST_If]，[t] 也能。

    - 如果导出式的最后一步是 [T_Sub]，那么存在类型 [T2]，使得
      [T1 <: T2] 且 [empty |-- t1 \in T1]。所需结果恰好是
      定型子导出式的归纳假设。 *)

(** 形式化地： *)

Theorem progress : forall t T,
     <{ empty |-- t \in T }> ->
     value t \/ exists t', t --> t'.
Proof with eauto.
  intros t T Ht.
  remember empty as Gamma.
  induction Ht; subst Gamma; auto.
  - (* T_Var *)
    discriminate.
  - (* T_App *)
    right.
    destruct IHHt1; subst...
    + (* t1 is a value *)
      destruct IHHt2; subst...
      * (* t2 is a value *)
        eapply canonical_forms_of_arrow_types in Ht1; [|assumption].
        destruct Ht1 as [x [S1 [s2 H1]]]. subst.
        exists (<{ [x:=t2]s2 }>)...
      * (* t2 steps *)
        destruct H0 as [t2' Hstp]. exists <{ t1 t2' }>...
    + (* t1 steps *)
      destruct H as [t1' Hstp]. exists <{ t1' t2 }>...
  - (* T_If *)
    right.
    destruct IHHt1.
    + (* t1 is a value *) eauto.
    + apply canonical_forms_of_Bool in Ht1; [|assumption].
      destruct Ht1; subst...
    + destruct H. rename x into t1'. eauto.
Qed.

(* ================================================================= *)
(** ** 定型的反演引理 *)

(** 加上子类型化后，保持定理的证明也变得稍微复杂一些。
    原因与上面「子类型化的反演引理」类似。
    关于定型关系，有一些事实在纯 STLC 中由定义立即得到
    （形式化地说：可以直接由 [inversion] 策略得到）。
    但在有子类型化时，需要真正的证明。
    因为导出同一个 [has_type] 语句有多种方式。

    下列反演引理告诉我们：
    如果某个主体为抽象的定型语句
    [Gamma |-- \x:S1,t2 \in T] 有导出式，
    那么必定存在某个给函数体 [t2] 赋予类型的子导出式。 *)

(** 【引理】：若 [Gamma |-- \x:S1,t2 \in T]，则存在类型 [S2]，
    使得 [x|->S1; Gamma |-- t2 \in S2] 且 [S1 -> S2 <: T]。

    注意该引理【没有】说「那么 [T] 本身是箭头类型」，这个说法
    很诱人，但是错的！（为什么？） *)

(** 【证明】：设给定如上所述的 [Gamma]、[x]、[S1]、[t2] 和
     [T]。对 [Gamma |-- \x:S1,t2 \in T] 的导出式做归纳。
     [T_Var] 和 [T_App] 的情形是空的，因为那些规则不能用来
     给语法抽象赋予类型。

     - 如果导出式的最后一步是使用 [T_Abs]，那么存在类型
       [T12]，使得 [T = S1 -> T12] 且
       [x:S1; Gamma |-- t2 \in T12]。取 [T12] 作为 [S2]
       就给出我们所需，因为 [S1 -> T12 <: S1 -> T12] 由
       [S_Refl] 得出。

     - 如果导出式的最后一步是使用 [T_Sub]，那么存在类型
       [S]，使得 [S <: T] 且 [Gamma |-- \x:S1,t2 \in S]。
       定型子导出式的归纳假设告诉我们，存在某个类型 [S2]，
       满足 [S1 -> S2 <: S] 且
       [x:S1; Gamma |-- t2 \in S2]。取类型 [S2] 就给出
       我们所需，因为随后 [S1 -> S2 <: T] 由 [S_Trans]
       得出。 *)

(** 形式化地： *)

Lemma typing_inversion_abs : forall Gamma x S1 t2 T,
     <{ Gamma |-- \x:S1,t2 \in T }> ->
     exists S2,
       <{{ S1->S2 }}> <: T
       /\ <{ x |-> S1 ; Gamma |-- t2 \in S2 }>.
Proof with eauto.
  intros Gamma x S1 t2 T H.
  remember <{\x:S1,t2}> as t.
  induction H;
    inversion Heqt; subst; intros; try solve_by_invert.
  - (* T_Abs *)
    exists T1...
  - (* T_Sub *)
    destruct IHhas_type as [S2 [Hsub Hty]]...
  Qed.

(** **** Exercise: 3 stars, standard, optional (typing_inversion_var) *)
Lemma typing_inversion_var : forall Gamma (x:string) T,
  <{ Gamma |-- x \in T }> ->
  exists S,
    Gamma x = Some S /\ S <: T.
Proof with eauto.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (typing_inversion_app) *)
Lemma typing_inversion_app : forall Gamma t1 t2 T2,
  <{ Gamma |-- t1 t2 \in T2 }> ->
  exists T1,
    <{ Gamma |-- t1 \in T1->T2 }> /\
    <{ Gamma |-- t2 \in T1 }>.
Proof with eauto.
  (* FILL IN HERE *) Admitted.
(** [] *)

Lemma typing_inversion_unit : forall Gamma T,
  <{ Gamma |-- unit \in T }> ->
  <{{ Unit }}> <: T.
Proof with eauto.
  intros Gamma T Htyp. remember <{ unit }> as tu.
  induction Htyp;
    inversion Heqtu; subst; intros...
Qed.

(** 箭头类型之间定型与子类型的反演引理可以打包为一条有用的
    「组合引理」，它准确地告诉我们下面实际需要什么。 *)

Lemma abs_arrow : forall x S1 s2 T1 T2,
  <{ empty |-- \x:S1,s2 \in T1->T2 }> ->
  T1 <: S1
  /\ <{ x |-> S1 |-- s2 \in T2 }>.
Proof with eauto.
  intros x S1 s2 T1 T2 Hty.
  apply typing_inversion_abs in Hty.
  destruct Hty as [S2 [Hsub Hty1]].
  apply sub_inversion_arrow in Hsub.
  destruct Hsub as [U1 [U2 [Heq [Hsub1 Hsub2]]]].
  injection Heq as Heq; subst...  Qed.

(* ================================================================= *)
(** ** 削弱 *)

(** 【削弱|Weakening】引理的证明与纯 STLC 中相同。 *)

Lemma weakening : forall Gamma Gamma' t T,
     includedin Gamma Gamma' ->
     <{ Gamma  |-- t \in T }> ->
     <{ Gamma' |-- t \in T }>.
Proof.
  intros Gamma Gamma' t T H Ht.
  generalize dependent Gamma'.
  induction Ht; eauto using includedin_update.
Qed.

Corollary weakening_empty : forall Gamma t T,
     <{ empty |-- t \in T }> ->
     <{ Gamma |-- t \in T }>.
Proof.
  intros Gamma t T.
  eapply weakening.
  discriminate.
Qed.

(* ================================================================= *)
(** ** 替换 *)

(** 涉及子类型化时，对定型导出式做归纳的证明通常比对项
    做归纳更容易。【替换引理】的证明与纯 STLC 相同，但这次使用
    对定型导出式的归纳（参见 StlcProp.v 中的习题
    substitution_preserves_typing_from_typing_ind）。 *)

Lemma substitution_preserves_typing : forall Gamma x U t v T,
   <{ x |-> U ; Gamma |-- t \in T }> ->
   <{ empty |-- v \in U }>  ->
   <{ Gamma |-- [x:=v]t \in T }>.
Proof.
  intros Gamma x U t v T Ht Hv.
  remember (x |-> U; Gamma) as Gamma'.
  generalize dependent Gamma.
  induction Ht; intros Gamma' G; simpl; eauto.
 (* FILL IN HERE *) Admitted.

(* ================================================================= *)
(** ** 保持 *)

(** 保持的证明现在与前面几章大体相同。
    我们在适当时刻使用替换引理，并用上面的反演引理，
    从定型假设中提取结构性信息。 *)

(** 【定理】（保持）：若 [t]、[t'] 是项，[T] 是类型，满足
    [empty |-- t \in T] 且 [t --> t']，则
    [empty |-- t' \in T]。

    【证明】：设给定 [t] 和 [T]，满足 [empty |-- t \in T]。
    我们对该定型导出式的结构做归纳。[T_Abs]、[T_Unit]、
    [T_True] 和 [T_False] 的情形是空的，因为抽象和常量不会
    走步。[T_Var] 的情形也是空的，因为空语境……

     - 如果导出式的最后一步是 [T_App]，那么存在项 [t1] 和
       [t2] 以及类型 [T1] 和 [T2]，使得 [t = t1 t2]、
       [T = T2]、[empty |-- t1 \in T1 -> T2] 且
       [empty |-- t2 \in T1]。

       由步进关系的定义，[t1 t2] 有三种走步方式。[ST_App1]
       和 [ST_App2] 的情形由定型子导出式的归纳假设并使用
       [T_App] 立即得出。

       假设 [t1 t2] 由 [ST_AppAbs] 走步。那么对某个类型 [S]
       和项 [t12]，有 [t1 = \x:S,t12]，且
       [t' = [x:=t2]t12]。

       由引理 [abs_arrow]，我们有 [T1 <: S] 和
       [x:S1 |-- s2 \in T2]。随后由替换引理
       （[substitution_preserves_typing]）得出
       [empty |-- [x:=t2] t12 \in T2]，这正是所需。

     - 如果导出式的最后一步使用规则 [T_If]，那么存在项
       [t1]、[t2] 和 [t3]，使得 [t = if t1 then t2 else t3]，
       且 [empty |-- t1 \in Bool]、[empty |-- t2 \in T] 且
       [empty |-- t3 \in T]。此外，由归纳假设，若 [t1] 走步到
       [t1']，则 [empty |-- t1' : Bool]。根据用哪条规则表明
       [t --> t']，有三种情形要考虑。

          - 若 [t --> t'] 由规则 [ST_If]，则
            [t' = if t1' then t2 else t3] 且 [t1 --> t1']。
            由归纳假设 [empty |-- t1' \in Bool]，从而由
            [T_If] 得 [empty |-- t' \in T]。

          - 若 [t --> t'] 由规则 [ST_IfTrue] 或 [ST_IfFalse]，
            则 [t' = t2] 或 [t' = t3]，且
            [empty |-- t' \in T] 由假设得出。

     - 如果导出式的最后一步是 [T_Sub]，那么存在类型 [S]，
       使得 [S <: T] 且 [empty |-- t \in S]。结果由定型子
       导出式的归纳假设并应用 [T_Sub] 立即得出。[] *)

Theorem preservation : forall t t' T,
     <{ empty |-- t \in T }> ->
     t --> t'  ->
     <{ empty |-- t' \in T }>.
Proof with eauto.
  intros t t' T HT. generalize dependent t'.
  remember empty as Gamma.
  induction HT;
       intros t' HE; subst;
       try solve [inversion HE; subst; eauto].
  - (* T_App *)
    inversion HE; subst...
    (* Most of the cases are immediate by induction,
       and [eauto] takes care of them *)
    + (* ST_AppAbs *)
      destruct (abs_arrow _ _ _ _ _ HT1) as [HA1 HA2].
      apply substitution_preserves_typing with T0...
Qed.

(* ================================================================= *)
(** ** 经由积与 Top 的记录 *)

(** 这个带子类型化的 STLC 形式化为简洁起见省略了记录类型。
    如果我们想更认真地处理它们，有两个选择。

    首先，我们可以把它们当作核心语言的一部分，为它们写出真正的
    语法、定型和子类型规则。[RecordSub] 一章展示了这种
    扩展如何工作。

    另一方面，如果我们把它们当作在解析器中脱糖的派生形式，
    那么我们不应需要任何新规则。
    我们只需检查：积类型和 [Unit] 类型的现有子类型规则，
    经由这种编码是否导出合理的记录子类型规则。
    为此，我们只需对前面描述的编码做一个小改动。
    在编码和「无所谓」占位符中，不再用 [Unit] 作为基础情形，
    而是使用 [Top]。于是：

    {a:Nat, b:Nat} ----> {Nat,Nat}       i.e., (Nat,(Nat,Top))
    {c:Nat, a:Nat} ----> {Nat,Top,Nat}   i.e., (Nat,(Top,(Nat,Top)))

    记录值的编码完全不变。
    检查上述子类型规则被该编码验证是容易的（也是有启发的）。 *)

(* ================================================================= *)
(** ** 习题 *)

(** **** Exercise: 2 stars, standard (variations)

    本题每一部分提出一种不同的方式来改变带 Unit 和子类型化的
    STLC 的定义。（这些改变不是累积的：每部分都从原始语言出发。）
    在每部分中，列出哪些性质（进展、保持、二者、或都不）变为
    假。若某性质变为假，给出一个反例。

    - 假设我们添加下列定型规则：

                           <{ Gamma |-- t \in S1->S2
                    S1 <: T1     T1 <: S1      S2 <: T2
                    -----------------------------------     (T_Funny1)
                           <{ Gamma |-- t \in T1->T2

    - 假设我们添加下列归约规则：

                             --------------------          (ST_Funny2)
                             unit --> (\x:Top. x)

    - 假设我们添加下列子类型规则：

                               ----------------            (S_Funny3)
                               Unit <: Top->Top

    - 假设我们添加下列子类型规则：

                               ----------------            (S_Funny4)
                               Top->Top <: Unit

    - 假设我们添加下列归约规则：

                             ---------------------        (ST_Funny5)
                             (unit t) --> (t unit)

    - 假设我们添加相同的归约规则【以及】一条新的定型规则：

                             ---------------------        (ST_Funny5)
                             (unit t) --> (t unit)

                           ---------------------------     (T_Funny6)
                           empty |-- unit \in Top->Top

    - 假设我们【改变】箭头子类型规则为：

                          S1 <: T1   S2 <: T2
                          -------------------              (S_Arrow')
                          S1->S2 <: T1->T2

*)

(* Do not modify the following line: *)
Definition manual_grade_for_variations : option (nat*string) := None.
(** [] *)

(* ################################################################# *)
(** * 习题：添加积 *)

(** **** Exercise: 5 stars, standard (products)

    给我们已定义的系统添加序对、投影和积类型是相对直接的事。
    通过修改上面的定义和证明来完成这一扩展：

    - 序对、第一和第二投影以及积类型的构造子已经添加到 [ty]
      和 [tm] 的定义中。替换的定义也已扩展。

    - 相应地扩展周围的定义（参见 [MoreSTLC]）：

        - 值关系
        - 操作语义
        - 定型关系

    - 用下列规则扩展子类型关系：

                        S1 <: T1    S2 <: T2
                        --------------------   (S_Prod)
                         S1 * S2 <: T1 * T2

    - 扩展进展、保持及所有辅助引理的证明以处理新构造。
      （你还需要添加几个全新的引理。） *)

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_products_value_step : option (nat*string) := None.
(* Do not modify the following line: *)
Definition manual_grade_for_products_subtype_has_type : option (nat*string) := None.
(* Do not modify the following line: *)
Definition manual_grade_for_products_progress : option (nat*string) := None.
(* Do not modify the following line: *)
Definition manual_grade_for_products_preservation : option (nat*string) := None.
(** [] *)

(* ================================================================= *)
(** ** 形式化的「思考题」 *)

(** 下列是基于前面「思考题」的形式化习题。 *)

Module FormalThoughtExercises.
Import Examples.
Notation p := "p".
Notation a := "a".

Definition TF P := P \/ ~P.

(** **** Exercise: 1 star, standard, optional (formal_subtype_instances_tf_1a) *)
Theorem formal_subtype_instances_tf_1a:
  TF (forall S T U V, S <: T -> U <: V ->
         <{{ T->S }}> <: <{{ T->S }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard, optional (formal_subtype_instances_tf_1b) *)
Theorem formal_subtype_instances_tf_1b:
  TF (forall S T U V, S <: T -> U <: V ->
         <{{ Top->U }}> <: <{{ S->Top }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard, optional (formal_subtype_instances_tf_1c) *)
Theorem formal_subtype_instances_tf_1c:
  TF (forall S T U V, S <: T -> U <: V ->
         <{{ (C->C)->(A*B) }}> <: <{{ (C->C)->(Top*B) }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard, optional (formal_subtype_instances_tf_1d) *)
Theorem formal_subtype_instances_tf_1d:
  TF (forall S T U V, S <: T -> U <: V ->
         <{{ T->(T->U) }}> <: <{{ S->(S->V) }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard, optional (formal_subtype_instances_tf_1e) *)
Theorem formal_subtype_instances_tf_1e:
  TF (forall S T U V, S <: T -> U <: V ->
         <{{ (T->T)->U }}> <: <{{ (S->S)->V }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard, optional (formal_subtype_instances_tf_1f) *)
Theorem formal_subtype_instances_tf_1f:
  TF (forall S T U V, S <: T -> U <: V ->
         <{{ ((T->S)->T)->U }}> <: <{{ ((S->T)->S)->V }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 1 star, standard, optional (formal_subtype_instances_tf_1g) *)
Theorem formal_subtype_instances_tf_1g:
  TF (forall S T U V, S <: T -> U <: V ->
         <{{ S*V }}> <: <{{ T*U }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (formal_subtype_instances_tf_2a) *)
Theorem formal_subtype_instances_tf_2a:
  TF (forall S T,
         S <: T ->
         <{{ S->S }}> <: <{{ T->T }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (formal_subtype_instances_tf_2b) *)
Theorem formal_subtype_instances_tf_2b:
  TF (forall S,
         S <: <{{ A->A }}> ->
         exists T,
           S = <{{ T->T }}> /\ T <: A).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (formal_subtype_instances_tf_2d)

    提示：断言待证语句的一个泛化，并对类型做归纳（而非对子类型
    导出式做归纳）。 *)
Theorem formal_subtype_instances_tf_2d:
  TF (exists S,
         S <: <{{ S->S }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (formal_subtype_instances_tf_2e) *)
Theorem formal_subtype_instances_tf_2e:
  TF (exists S,
         <{{ S->S }}> <: S).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (formal_subtype_concepts_tfa) *)
Theorem formal_subtype_concepts_tfa:
  TF (exists T, forall S, S <: T).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (formal_subtype_concepts_tfb) *)
Theorem formal_subtype_concepts_tfb:
  TF (exists T, forall S, T <: S).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (formal_subtype_concepts_tfc) *)
Theorem formal_subtype_concepts_tfc:
  TF (exists T1 T2, forall S1 S2, <{{ S1*S2 }}> <: <{{ T1*T2 }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (formal_subtype_concepts_tfd) *)
Theorem formal_subtype_concepts_tfd:
  TF (exists T1 T2, forall S1 S2, <{{ T1*T2 }}> <: <{{ S1*S2 }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (formal_subtype_concepts_tfe) *)
Theorem formal_subtype_concepts_tfe:
  TF (exists T1 T2, forall S1 S2, <{{ S1->S2 }}> <: <{{ T1->T2 }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (formal_subtype_concepts_tff) *)
Theorem formal_subtype_concepts_tff:
  TF (exists T1 T2, forall S1 S2, <{{ T1->T2 }}> <: <{{ S1->S2 }}>).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (formal_subtype_concepts_tfg) *)

Theorem formal_subtype_concepts_tfg:
  TF (exists f : nat -> ty,
         (forall i j, i <> j -> f i <> f j) /\
         (forall i, f (S i) <: f i)).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 2 stars, standard, optional (formal_subtype_concepts_tfh) *)
Theorem formal_subtype_concepts_tfh:
  TF (exists f : nat -> ty,
         (forall i j, i <> j -> f i <> f j) /\
         (forall i, f i <: f (S i))).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercise: 3 stars, standard, optional (formal_proper_subtypes) *)
Theorem formal_proper_subtypes:
  TF (forall T,
         ~(T = <{{ Bool }}> \/ (exists n, T = <{{ Base n }}>) \/ T = <{{ Unit }}>) ->
         exists S,
           S <: T /\ S <> T).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)


End FormalThoughtExercises.

End STLCSub.

(* 2026-11-26 15:07 *)
