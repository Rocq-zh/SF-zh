(** * References: 可变引用的类型判断 *)

(** 到目前为止，我们已经考虑了各种_纯_语言特性，
   包括函数抽象、数字与布尔值等基本类型，
   以及记录与变体等结构化类型。
   这些特性构成了大多数编程语言的骨干。
   它们既见于 Haskell 这样的纯函数式语言，
   也见于 ML 这类「mostly functional」的语言、
   C 这样的指令式语言，
   以及 Java、C[#]、Scala 等面向对象语言。

   大多数实用语言还包含各种_非纯_特性，
   它们无法用我们迄今所用的简单语义框架来描述。
   特别地，这些语言中的计算除产生结果外，
   还可能给可变变量赋值
   （引用单元、数组、可变记录字段等）；
   对文件、显示器或网络连接进行输入输出；
   通过异常、跳转或续延做非局部控制转移；
   进行进程间同步与通信；等等。
   在编程语言文献中，计算的这类「副作用」
   统称为_计算效应（Computational Effects）_。

   本章将说明如何把一种计算效应，即_可变引用（Mutable References）_，
   加入我们研究过的演算之中。
   主要的扩展是显式处理_存储（Store）_（或_堆（Heap）_）
   以及命名存储位置的_指针（Pointer）_。
   这一扩展的定义相当直接；
   最有趣的部分是类型保持定理的陈述需要做出的细化。 *)

Set Warnings "-notation-overridden,-parsing,-deprecated-hint-without-locality".
Set Warnings "-deprecated-syntactic-definition".
From Stdlib Require Import Strings.String.
From Stdlib Require Import Init.Nat.
From Stdlib Require Import Arith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From PLF Require Import Maps.
From PLF Require Import Smallstep.
From Stdlib Require Import List. Import Datatypes.
Check length.

Import Nat.

(* ################################################################# *)
(** * 定义 *)

(** 几乎每种编程语言都提供某种赋值操作，
   用来改变先前已分配存储块的内容。
   （Rocq 的内部语言 Gallina 是罕见的例外！）

   在某些语言中，尤其是 ML 及其亲属，
   名字绑定机制与赋值机制是分开的。
   我们可以有变量 [x]，其_值_是数字 [5]；
   也可以有变量 [y]，其值是指向某个可变单元的_引用_（或_指针_），
   该单元当前内容是 [5]。
   这二者是不同的东西，而且这种区别对程序员是可见的。
   我们可以把 [x] 与另一个数相加，却不能对它赋值。
   我们可以用 [y] 给它所指向的单元赋新值（写成 [y:=84]），
   却不能把 [y] 直接用作 [+] 这类操作的实参。
   相反，我们必须显式地_解引用_它，
   写成 [!y] 以获得其当前内容。

   在大多数其他语言中，
   尤其是 C 家族的全体成员（包括 Java），
   _每个_变量名都指向一个可变单元。
   解引用变量以获得其当前内容的操作是隐式的。

   为形式化研究起见，把这些机制分开是有用的。
   本章的展开将紧密遵循 ML 的模型。
   把这里的教训应用到类 C 语言上，
   就是把某些区别折叠起来，
   并让解引用等操作由显式变为隐式。 *)

(* ################################################################# *)
(** * 语法 *)

(** 本章研究如何在带自然数的简单类型 λ-演算中加入可变引用。 *)

Module STLCRef.

(** 引用上的基本操作是_分配_、_解引用_与_赋值_。

    - 要分配一个引用，我们使用 [ref] 操作符，
     为新单元提供初始值。

     例如，[ref 5] 创建一个含值 [5] 的新单元，
     并归约为指向该单元的引用。

    - 要读出该单元的当前值，我们使用解引用操作符 [!]。

     例如，[!(ref 5)] 归约为 [5]。

    - 要改变单元中存储的值，我们使用赋值操作符。

     若 [r] 是引用，[r := 7] 会把值 [7] 存入 [r] 所引用的单元。 *)

(* ----------------------------------------------------------------- *)
(** *** 类型 *)

(** 我们从自然数上的简单类型 λ-演算开始。
   除了基本的自然数类型与箭头类型，
   我们再加两种类型来处理引用。
   首先需要_单元类型（Unit Type）_，
   我们将用它作为赋值操作的结果类型。
   然后加入_引用类型（Reference Type）_。 *)

(** 若 [T] 是类型，则 [Ref T] 是引用的类型，
   这些引用指向存放类型 [T] 值的单元。

   T ::= Nat
     | Unit
     | T -> T
     | Ref T
*)

Inductive ty : Type :=
 | Ty_Nat  : ty
 | Ty_Unit : ty
 | Ty_Arrow : ty -> ty -> ty
 | Ty_Ref  : ty -> ty.

(* ----------------------------------------------------------------- *)
(** *** 项 *)

(** 除了通常的变量、抽象、应用、与自然数相关的项以及 [unit]，
   我们还需要另外四种项来处理可变引用：

   t ::= ...       Terms
     | ref t       allocation
     | !t         dereference
     | t := t       assignment
     | l         location
*)

Inductive tm : Type :=
 (* STLC with numbers: *)
 | tm_var  : string -> tm
 | tm_app  : tm -> tm -> tm
 | tm_abs  : string -> ty -> tm -> tm
 | tm_const : nat -> tm
 | tm_succ  : tm -> tm
 | tm_pred  : tm -> tm
 | tm_mult  : tm -> tm -> tm
 | tm_if0 : tm -> tm -> tm -> tm
 (* New terms: *)
 | tm_unit  : tm
 | tm_ref  : tm -> tm
 | tm_deref : tm -> tm
 | tm_assign : tm -> tm -> tm
 | tm_loc  : nat -> tm.

Declare Custom Entry stlc_ty.
Declare Custom Entry stlc_tm.
Declare Scope stlc_scope.
Notation "x" := x (in custom stlc_ty at level 0, x global) : stlc_scope.

Notation "<{{ x }}>" := x (x custom stlc_ty).

Notation "( t )" := t (in custom stlc_ty at level 0, t custom stlc_ty) : stlc_scope.
Notation "S -> T" :=
 (Ty_Arrow S T) (in custom stlc_ty at level 99, right associativity) : stlc_scope.

Notation "$( t )" := t (in custom stlc_ty at level 0, t constr) : stlc_scope.

Notation "$( x )" := x (in custom stlc_tm at level 0, x constr, only parsing) : stlc_scope.
Notation "x" := x (in custom stlc_tm at level 0, x constr at level 0) : stlc_scope.
Notation "<{ e }>" := e (e custom stlc_tm at level 200) : stlc_scope.
Notation "( x )" := x (in custom stlc_tm at level 0, x custom stlc_tm) : stlc_scope.

Notation "x y" :=
 (tm_app x y) (in custom stlc_tm at level 10, left associativity)
 : stlc_scope.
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

Notation "'Unit'" :=
 (Ty_Unit) (in custom stlc_ty at level 0) : stlc_scope.
Notation "'unit'" := tm_unit (in custom stlc_tm at level 0) : stlc_scope.

Notation "'Ref' t" :=
 (Ty_Ref t) (in custom stlc_ty at level 4).
Notation "'loc' x" := (tm_loc x) (in custom stlc_tm at level 2) : stlc_scope.
Notation "'ref' x" := (tm_ref x) (in custom stlc_tm at level 2) : stlc_scope.
Notation "'!' x " := (tm_deref x) (in custom stlc_tm at level 2) : stlc_scope.
Notation " e1 ':=' e2 " := (tm_assign e1 e2) (in custom stlc_tm at level 21) : stlc_scope.

Open Scope stlc_scope.

(** 直观地说：
  - [ref t]（形式地，[ref t]）分配一个新引用单元，
   其值为 [t]，并归约为新分配单元的位置；

  - [!t]（形式地，[deref t]）归约为 [t] 所引用单元的内容；

  - [t1 := t2]（形式地，[assign t1 t2]）把 [t2] 赋给
   [t1] 所引用的单元；以及

  - [l]（形式地，[loc l]）是指向位置 [l] 处单元的引用。
   位置将在后文讨论。 *)

(** 在非形式化示例中，我们也会自由使用
   [MoreStlc] 一章中发展的 STLC 扩展；
   不过，为使证明简短，我们不会在这里再形式化它们。
   （这样做很容易，因为那些特性与引用之间
   没有什么很有趣的相互作用。） *)

(* ----------------------------------------------------------------- *)
(** *** 类型判断（预览） *)

(** 非形式地，分配、解引用与赋值的类型规则大致如下：

              Gamma |-- t1 \in T1
            ---------------------------          (T_Ref)
            Gamma |-- ref t1 \in Ref T1

            Gamma |-- t1 \in Ref T1
            -----------------------           (T_Deref)
             Gamma |-- !t1 \in T1

            Gamma |-- t1 \in Ref T2
             Gamma |-- t2 \in T2
            -------------------------          (T_Assign)
            Gamma |-- t1 := t2 : Unit

  位置的规则会需要更多机制，
  这也将促使其他规则做出一些改动；我们稍后再回到这里。 *)

(* ----------------------------------------------------------------- *)
(** *** 值与替换 *)

(** 除了抽象、数字与单元值之外，我们还有一种新值：位置。

  位置是指针值的一种具体形式，可以把它想成内存中的地址。
  位置绝不能由程序员直接书写；
  它们用于跟踪涉及引用的程序的中间状态。
  特别地，[ref] 表达式的结果就是一个位置。 *)

Inductive value : tm -> Prop :=
 | v_abs : forall x T2 t1,
   value <{\x:T2, t1}>
 | v_nat : forall n : nat ,
   value <{ n }>
 | v_unit :
   value <{ unit }>
 | v_loc : forall l,
   value <{ loc l }>.

Hint Constructors value : core.

(** 把替换扩展以处理新的项语法很直接：
  对指针做替换不会改变它。 *)
Reserved Notation "'[' x ':=' s ']' t"
   (in custom stlc_tm at level 5, x global, s custom stlc_tm,
   t custom stlc_tm at next level, right associativity).

Fixpoint subst (x : string) (s : tm) (t : tm) : tm :=
 match t with
 (* pure STLC *)
 | tm_var y =>
   if String.eqb x y then s else t
 | <{\y:T, t1}> =>
   if String.eqb x y then t else <{\y:T, [x:=s] t1}>
 | <{t1 t2}> =>
   <{([x:=s] t1) ([x:=s] t2)}>
 (* numbers *)
 | tm_const _ =>
   t
 | <{succ t1}> =>
   <{succ [x := s] t1}>
 | <{pred t1}> =>
   <{pred [x := s] t1}>
 | <{t1 * t2}> =>
   <{ ([x := s] t1) * ([x := s] t2)}>
 | <{if0 t1 then t2 else t3}> =>
   <{if0 [x := s] t1 then [x := s] t2 else [x := s] t3}>
 (* unit *)
 | <{ unit }> =>
  t
 (* references *)
 | <{ ref t1 }> =>
   <{ ref ([x:=s] t1) }>
 | <{ !t1 }> =>
   <{ !([x:=s] t1) }>
 | <{ t1 := t2 }> =>
  <{ ([x:=s] t1) := ([x:=s] t2) }>
 | <{ loc _ }> =>
   t
 end

where "'[' x ':=' s ']' t" := (subst x s t) (in custom stlc_tm) : stlc_scope.

(* ################################################################# *)
(** * 实用层面 *)

(* ================================================================= *)
(** ** 副作用与串连 *)

(** 我们把赋值表达式的结果选为平凡值 [unit]，
   这一事实使得_串连（Sequencing）_可以有漂亮的缩写。
   例如，我们可以写

    r:=succ(!r); !r

   作为

    (\x:Unit, !r) (r:=succ(!r)).

   的缩写。
   其效果是依次归约两个表达式并返回第二个的值。
   把第一个表达式的类型限制为 [Unit]，
   有助于类型检查器捕获一些愚蠢错误。
   只有确实保证第一个值平凡时，我们才被允许丢弃它。

   注意，若第二个表达式也是赋值，
   则整个序列的类型是 [Unit]。
   因此我们可以把它合法地放在另一个 [;] 的左边，
   构造更长的赋值序列：

    r:=succ(!r); r:=succ(!r); r:=succ(!r); r:=succ(!r); !r
*)
(** 形式地，我们引入串连作为_派生形式_ [tseq]，
   它展开为一个抽象与一个应用。 *)

Definition x : string := "x".
Definition y : string := "y".
Definition z : string := "z".
Hint Unfold x : core.
Hint Unfold y : core.
Hint Unfold z : core.

Definition tseq t1 t2 :=
 <{ (\ x : Unit, t2) t1 }>.

Notation "t1 ; t2" := (tseq t1 t2) (in custom stlc_tm at level 3) : stlc_scope.

(* ================================================================= *)
(** ** 引用与别名 *)

(** 必须牢记绑定到某个变量 [r] 的_引用_
  与该引用在存储中所指向的_单元_之间的区别。

  若我们复制 [r]，例如把它的值绑定到另一个变量 [s]，
  被复制的只是引用，而非单元本身的内容。

  例如，归约

   let r = ref 5 in
   let s = r in
   s := 82;
   (!r)+1

  之后，[r] 所引用的单元将含值 [82]，
  而整个表达式的结果将是 [83]。
  引用 [r] 与 [s] 被称为同一单元的_别名（Alias）_。 *)

(** 别名的可能性会使带引用的程序推理相当棘手。
  例如，表达式

   r := 5; r := !s

  先把 [5] 赋给 [r]，随后立即用 [s] 的当前值覆盖它；
  这与单次赋值

   r := !s

  的效果完全相同，_除非_我们恰好在 [r] 与 [s]
  是同一单元别名的上下文中这样做！

   let r = ref 0 in
   let s = r in
   r := 5; r := !s
*)

(* ================================================================= *)
(** ** 共享状态 *)

(** 当然，别名也是让引用有用的一大原因。
  特别地，它允许我们在程序的不同部分之间
  建立「隐式通信通道」，即_共享状态（Shared State）_。
  例如，假设我们定义一个引用单元和两个操作其内容的函数：

   let c = ref 0 in
   let incc = \_:Unit, (c := succ (!c); !c) in
   let decc = \_:Unit, (c := pred (!c); !c) in
   ...
*)

(** 注意，它们的参数类型是 [Unit]。
   因此 [incc] 与 [decc] 定义中的抽象参数
   并未向函数体提供任何有用信息。
   （用通配符 [_] 作为被绑定变量名正是在提醒这一点。）
   相反，这些抽象的目的是「减慢」函数体的执行。
   函数抽象是值，所以两个 [let] 只是把
   这些函数绑定到名字 [incc] 与 [decc]，
   并未实际对 [c] 做增减。
   之后，每次调用其中一个函数都会使其体执行一次，
   并对 [c] 做相应修改。
   这类函数常被称为_延迟计算体（Thunk）_。

   在这些声明的上下文中，调用 [incc] 会对 [c] 产生
   可通过调用 [decc] 观察到的变化。
   例如，若我们用 [(incc unit; incc unit; decc unit)]
   替换 [...]，整个程序的结果将是 [1]。 *)

(* ================================================================= *)
(** ** 对象 *)

(** 我们可以更进一步，写一个_函数_来创建 [c]、[incc] 与 [decc]，
  把 [incc] 与 [decc] 打包进一个记录，
  并返回该记录：

   newcounter =
     \_:Unit,
       let c = ref 0 in
       let incc = \_:Unit, (c := succ (!c); !c) in
       let decc = \_:Unit, (c := pred (!c); !c) in
       {i=incc, d=decc}
*)

(** 现在，每次调用 [newcounter]，
  我们都得到一个新的函数记录，
  它们共享对同一存储单元 [c] 的访问。
  [newcounter] 的调用者无法直接访问该存储单元，
  但可以通过调用两个函数来间接影响它。
  换言之，我们创建了一种简单形式的_对象（Object）_。

   let c1 = newcounter unit in
   let c2 = newcounter unit in
   // we've allocated two separate storage cells now!
   let r1 = c1.i unit in
   let r2 = c2.i unit in
   r2 // yields 1, not 2!
*)

(** **** Exercise: 1 star, standard, optional (store_draw)

    （在纸上）画出执行到前两个 [let] 已完成、
  第三个即将开始时存储的内容。 *)

(* FILL IN HERE

    [] *)

(* ================================================================= *)
(** ** 指向复合类型的引用 *)

(** 引用单元不必只含一个数。
  上面定义的基本操作允许我们创建指向任意类型值的引用，
  包括函数。
  例如，可用函数引用实现一种（低效的）数字数组。

  用 [NatArray] 表示类型 [Ref (Nat->Nat)]。 *)

(** 回想 [MoreStlc] 一章中的 [equal] 函数：

   equal =
    fix
     (\eq:Nat->Nat->Bool,
       \m:Nat, \n:Nat,
        if m=0 then iszero n
        else if n=0 then false
        else eq (pred m) (pred n))
*)

(** 要构造新数组，先分配一个引用单元。
  再用一个函数填充它：该函数在给定索引时总返回 [0]。

   newarray = \_:Unit, ref (\n:Nat,0)
*)

(** 要查找数组的一个元素，我们把该函数应用于所需索引。

   lookup = \a:NatArray, \n:Nat, (!a) n
*)

(** 这一编码中有趣的部分是 [update] 函数。
  它接受一个数组、一个索引，
  以及要存放在该索引处的新值。
  做法是创建一个新函数并存入引用。
  当被要求给出恰好该索引处的值时，
  它返回交给 [update] 的新值。
  在其他索引上，它把查找委托给
  先前存放在引用中的那个函数。

   update = \a:NatArray, \m:Nat, \v:Nat,
          let oldf = !a in
          a := (\n:Nat, if equal m n then v else oldf n);
*)

(** 指向含其他引用之值的引用也可以非常有用，
  它们使我们能够定义可变列表与树等数据结构。 *)

(** **** Exercise: 2 stars, standard, especially useful (compact_update)

    若我们更紧凑地定义 [update] 如下

   update = \a:NatArray, \m:Nat, \v:Nat,
         a := (\n:Nat, if equal m n then v else (!a) n)

行为会一样吗？ *)

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_compact_update : option (nat*string) := None.
(** [] *)

(* ================================================================= *)
(** ** 空引用 *)

(** 我们的引用与 C 风格可变变量还有最后一个重大区别。
  在类 C 语言中，持有指向堆的指针的变量
  有时可能取值 [NULL]。
  解引用这样的「空指针」是错误：
  要么导致干净的异常（Java 与 C[#]），
  要么导致任意且可能不安全的行为（C、C++ 等）。
  空指针在类 C 语言中造成大麻烦。
  任何指针都可能为空，
  因而程序中任何解引用操作都可能失败。

  即便在类 ML 语言中，
  有时我们手里也可能有也可能没有有效指针。
  幸运的是，无需扩展引用的基本机制。
  [MoreStlc] 一章引入的和类型已足够。

  首先，我们可以用和来构造
  _Logical Foundations_ 的 [Lists] 一章中
  引入的 [option] 类型的类似物。
  把 [Option T] 定义为 [Unit + T] 的缩写。

  于是，「指向 [T] 的可空引用」就是类型
  [Option (Ref T)] 的一个元素。 *)

(* ================================================================= *)
(** ** 垃圾回收 *)

(** 在继续形式化引用之前，我们还应提到最后一个议题：
  存储的_释放_。
  我们没有提供任何在引用单元不再需要时释放它们的基本操作。
  相反，像许多现代语言（OCaml、Haskell、Java 等）一样，
  我们依赖运行时系统做_垃圾回收（Garbage Collection）_。
  它会自动识别并复用程序已无法到达的单元。 *)

(** 这_并非_只是语言设计上的品味问题。
  若语言提供显式释放操作，
  要达到类型安全极其困难。
  一个原因是熟悉的_悬垂引用（Dangling Reference）_问题。
  我们分配一个含数的单元，
  把对它的引用存入某个数据结构。
  使用一段时间后释放它，
  再分配一个含布尔值的新单元。
  新单元可能复用同一存储。
  于是同一存储单元可能有两个名字：
  一个类型为 [Ref Nat]，另一个类型为 [Ref Bool]。 *)

(** **** Exercise: 2 stars, standard (type_safety_violation)

    说明这如何会导致类型安全被违反。 *)

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_type_safety_violation : option (nat*string) := None.
(** [] *)

(* ################################################################# *)
(** * 操作语义 *)

(* ================================================================= *)
(** ** 位置 *)

(** 引用处理中最微妙的方面，
  出现在我们考虑如何形式化其操作行为之时。
  看清原因的一种方式是问：
  「[Ref T] 类型的_值_应该是什么？」
  关键观察是：
  归约 [ref] 操作符应当_做_某件事，即分配一些存储。
  该操作的结果应当是指向这块存储的引用。

  那么，什么是引用？

  大多数编程语言实现中的运行时存储
  本质上不过是一个大字节数组。
  运行时系统跟踪该数组中哪些部分当前在使用。
  需要分配新引用单元时，
  从存储空闲区域分配足够大的段。
  例如整数单元 4 字节，存 [Float] 的单元 8 字节。
  系统在某处记录它正在被使用，
  并返回新分配区域起点的索引
  （通常是 32 位或 64 位整数）。
  这些索引就是引用。

  就当前目的而言，无需如此具体。
  我们可以把存储想成_值_的数组而非字节数组，
  抽象掉不同值的运行时表示所占不同大小。
  于是，引用 简单地是存储中的一个索引。
  （若愿意，我们甚至可以抽象掉这些索引是数字这一事实，
  但为了在 Rocq 中形式化，使用数字是方便的。）
  我们用_位置（Location）_一词而非_引用_或_指针_，
  以强调这种抽象性质。

  这样抽象地处理位置，
  将使我们无法建模 C 等低级语言中的_指针算术（Pointer Arithmetic）_。
  这一限制是有意的。
  指针算术偶尔很有用，
  尤其是为垃圾回收器等低级服务。
  但大多数类型系统无法跟踪它。
  知道位置 [n] 含一个 [float]，
  并不能告诉我们位置 [n+4] 的类型。
  在 C 中，指针算术是类型安全违反的臭名昭著来源。 *)

(* ================================================================= *)
(** ** 存储 *)

(** 回想在 Imp 的小步操作语义中，
   步进关系除了被执行的程序之外，
   还需要携带一个辅助状态。
   同样地，一旦我们给 STLC 加入引用单元，
   我们的步进关系就必须携带一个存储，
   以跟踪引用单元的内容。

   我们可以复用 Imp 中状态所用的同一函数表示。
   但为完成本章证明，
   把存储简单表示为值的_列表_更方便。
   （先前不用这种表示，是因为在 Imp 中
   程序可在任意时刻修改任意位置。
   状态必须准备把_任意_变量映到值。
   但在带引用的 STLC 中，
   创建引用单元的唯一方式是 [ref t1]。
   它把 [t1] 的值放入新单元，
   并归约为该单元的位置。
   归约这样的表达式时，
   我们只需在表示存储的列表末尾
   追加一个新引用单元。） *)

Definition store := list tm.

(** 我们用 [store_lookup n st] 取存储 [st]
  中位置 [n] 处引用单元的值。
  注意必须给 [nth] 一个默认值，
  以备我们试图查找过大索引。
  （事实上我们从不真正这样做，
  但_证明_我们不这样做需要一点工作。） *)

Definition store_lookup (n:nat) (st:store) :=
 nth n st <{ unit }>.

(** 要更新存储，我们使用 [replace] 函数，
  它替换特定索引处单元的内容。 *)

Fixpoint replace {A:Type} (n:nat) (x:A) (l:list A) : list A :=
 match l with
 | nil  => nil
 | h :: t =>
  match n with
  | O  => x :: t
  | S n' => h :: replace n' x t
  end
 end.

(** 不出所料，我们还需要一些关于 [replace] 的技术引理；
  它们的证明很直接。 *)

Lemma replace_nil : forall A n (x:A),
 replace n x nil = nil.
Proof.
 destruct n; auto.
Qed.

Lemma length_replace : forall A n x (l:list A),
 length (replace n x l) = length l.
Proof with auto.
 intros A n x l. generalize dependent n.
 induction l; intros n.
  destruct n...
  destruct n...
   simpl. rewrite IHl...
Qed.

Lemma lookup_replace_eq : forall l t st,
 l < length st ->
 store_lookup l (replace l t st) = t.
Proof with auto.
 intros l t st.
 unfold store_lookup.
 generalize dependent l.
 induction st as [|t' st']; intros l Hlen.
 - (* st = [] *)
  inversion Hlen.
 - (* st = t' :: st' *)
  destruct l; simpl...
  apply IHst'. simpl in Hlen. lia.
Qed.

Lemma lookup_replace_neq : forall l1 l2 t st,
 l1 <> l2 ->
 store_lookup l1 (replace l2 t st) = store_lookup l1 st.
Proof with auto.
 unfold store_lookup.
 induction l1 as [|l1']; intros l2 t st Hneq.
 - (* l1 = 0 *)
  destruct st.
  + (* st = [] *) rewrite replace_nil...
  + (* st = _ :: _ *) destruct l2... contradict Hneq...
 - (* l1 = S l1' *)
  destruct st as [|t2 st2].
  + (* st = [] *) destruct l2...
  + (* st = t2 :: st2 *)
   destruct l2...
   simpl; apply IHl1'...
Qed.

(* ================================================================= *)
(** ** 归约 *)

(** 现在可以给出新构造的规则：

          ------------------------------         (ST_RefValue)
          ref v / st --> loc |st| / st,v

            t1 / st --> t1' / st'
          -----------------------------          (ST_Ref)
          ref t1 / st --> ref t1' / st'

                l < |st|
           ----------------------------------      (ST_DerefLoc)
           !(loc l) / st --> lookup l st / st

            t1 / st --> t1' / st'
            -----------------------            (ST_Deref)
            !t1 / st --> !t1' / st'

                l < |st|
        ------------------------------------------     (ST_Assign)
        loc l := v / st --> unit / replace l v st

            t1 / st --> t1' / st'
         -----------------------------------        (ST_Assign1)
         t1 := t2 / st --> t1' := t2 / st'

            t2 / st --> t2' / st'
         -----------------------------------        (ST_Assign2)
         v1 := t2 / st --> v1 := t2' / st'
*)

(** 接下来，我们需要扩展操作语义以考虑存储。
   归约结果一般依赖所在存储的内容。
   因此求值规则不仅要接受项，
   还要接受存储作为实参。
   此外，项的归约可能对存储产生副作用。
   这些副作用又会影响以后其他项的归约。
   因此归约规则需要返回一个新存储。
   因此，单步归约关系的形状需要
   从 [t --> t'] 变为 [t / st --> t' / st']，
   其中 [st] 与 [st'] 是存储的起始与结束状态。

   为完成这一改动，我们首先需要用存储
   扩展所有现有归约规则：

                value v2
        ------------------------------------- (ST_AppAbs)
        (\x:T2,t1) v2 / st --> [x:=v2]t1 / st

            t1 / st --> t1' / st'
           --------------------------- (ST_App1)
           t1 t2 / st --> t1' t2 / st'

         value v1   t2 / st --> t2' / st'
         ---------------------------------- (ST_App2)
           v1 t2 / st --> v1 t2' / st'

   注意这里第一条规则原样返回存储，
   因为函数应用本身没有副作用。
   另外两条规则只是把副作用从前提出发传到结论。

   现在，[ref] 表达式归约的结果将是一个新位置；
   这正是我们把位置加入项语法与值集合的原因。
   注意，扩展项语法
   并不意味着要让_程序员_
   写出含显式具体位置的项。
   这类项只会作为归约的中间结果出现。
   这或许奇怪，却自然来自我们的设计决定：
   用修改后的_项_表示每一步归约的结果。
   若采用更「机器式」的模型，
   例如用显式栈存放被绑定标识符的值，
   把位置加入允许值集合会更自然。

   在这一扩展语法之下，我们可以陈述
   操纵位置与存储的新构造的归约规则。
   首先，要归约解引用表达式 [!t1]，
   我们必须先把 [t1] 归约到成为值：

            t1 / st --> t1' / st'
            --------------------- (ST_Deref)
            !t1 / st --> !t1' / st'

   一旦 [t1] 完成归约，
   我们应得到形如 [!l] 的表达式，
   其中 [l] 是某个位置。
   （试图解引用其他种类的值（如函数或 [unit]）是错误的。
   试图解引用大于已分配存储大小 [|st|] 的位置也是如此；
   这种情况下归约规则会卡住。
   下面建立的类型安全性质向我们保证，
   良型项绝不会以这种方式出错。）

                l < |st|
           ---------------------------------- (ST_DerefLoc)
           !(loc l) / st --> lookup l st / st

   接下来归约赋值表达式 [t1:=t2]。
   我们必须先把 [t1] 归约成值（一个位置），
   再把 [t2] 归约成值（任意种类）：

            t1 / st --> t1' / st'
         ----------------------------------- (ST_Assign1)
         t1 := t2 / st --> t1' := t2 / st'

            t2 / st --> t2' / st'
         --------------------------------- (ST_Assign2)
         v1 := t2 / st --> v1 := t2' / st'

   一旦完成 [t1] 与 [t2]，
   我们得到形如 [l:=v] 的表达式，
   其执行方式是更新存储使位置 [l] 含 [v]：

                l < |st|
        -----------------------------------  (ST_Assign)
        loc l := v / st --> unit / [l:=v]st

   记号 [[l:=v]st] 意为「把 [l] 映到 [v]、
   并把所有其他位置映到与 [st] 相同之物的存储。」
   注意此步归约得到的项只是 [unit]；
   有趣的结果是更新后的存储。

   最后，要归约形如 [ref t1] 的表达式，
   我们先把 [t1] 归约到成为值：

            t1 / st --> t1' / st'
          --------------------------- (ST_Ref)
          ref t1 / st --> ref t1' / st'

   然后，为归约 [ref] 本身，
   我们在当前存储末尾选择一个新位置，
   即位置 [|st|]，
   并给出一个用新值 [v] 扩展 [st] 的新存储。

          -------------------------------- (ST_RefValue)
          ref v / st --> loc |st| / st,v

   此步得到的值就是新分配的位置本身。
   （形式地，[st,v] 意为 [st ++ v::nil]，
   即要把新引用单元加入存储，我们把它追加到末尾。）

   注意，这些归约规则不做任何垃圾回收。
   我们只是允许存储随归约无界增长。
   这不影响归约结果的正确性。
   「垃圾」正是不再可达、
   不能在归约中继续起作用的存储部分。
   但朴素求值器可能因内存耗尽而崩溃。
   更复杂的求值器可复用已成垃圾的位置继续运行。

   下面再次给出形式化的规则： *)

Reserved Notation "t '/' st '-->' t' '/' st'"
 (at level 40, st at next level, t' at next level, left associativity).

Inductive step : tm * store -> tm * store -> Prop :=
 | ST_AppAbs : forall x T2 t1 v2 st,
     value v2 ->
     <{ (\x : T2, t1) v2 }> / st --> <{ [x := v2] t1 }> / st
 | ST_App1 : forall t1 t1' t2 st st',
     t1 / st --> t1' / st' ->
     <{ t1 t2 }> / st --> <{ t1' t2 }> / st'
 | ST_App2 : forall v1 t2 t2' st st',
     value v1 ->
     t2 / st --> t2' / st' ->
     <{ v1 t2 }> / st --> <{ v1 t2' }> / st'
 (* numbers *)
 | ST_SuccNat : forall (n : nat) st,
     <{ succ n }> / st --> tm_const (S n) / st
 | ST_Succ : forall t1 t1' st st',
     t1 / st --> t1' / st' ->
     <{ succ t1 }> / st --> <{ succ t1' }> / st'
 | ST_PredNat : forall (n : nat) st,
     <{ pred n }> / st --> tm_const (n - 1) / st
 | ST_Pred : forall t1 t1' st st',
     t1 / st --> t1' / st' ->
     <{ pred t1 }> / st --> <{ pred t1' }> / st'
 | ST_MultNats : forall (n1 n2 : nat) st,
   <{ n1 * n2 }> / st --> tm_const (n1 * n2) / st
 | ST_Mult1 : forall t1 t2 t1' st st',
     t1 / st --> t1' / st' ->
     <{ t1 * t2 }> / st --> <{ t1' * t2 }> / st'
 | ST_Mult2 : forall v1 t2 t2' st st',
     value v1 ->
     t2 / st --> t2' / st' ->
     <{ v1 * t2 }> / st --> <{ v1 * t2' }> / st'
 | ST_If0 : forall t1 t1' t2 t3 st st',
     t1 / st --> t1' / st' ->
     <{ if0 t1 then t2 else t3 }> / st --> <{ if0 t1' then t2 else t3 }> / st'
 | ST_If0_Zero : forall t2 t3 st,
     <{ if0 0 then t2 else t3 }> / st --> t2 / st
 | ST_If0_Nonzero : forall n t2 t3 st,
     <{ if0 $(S n) then t2 else t3 }> / st --> t3 / st
 (* references *)
 | ST_RefValue : forall v st,
     value v ->
     <{ ref v }> / st --> <{ loc $(length st) }> / (st ++ v::nil)
 | ST_Ref : forall t1 t1' st st',
     t1 / st --> t1' / st' ->
     <{ ref t1 }> / st --> <{ ref t1' }> / st'
 | ST_DerefLoc : forall st l,
     l < length st ->
     <{ !(loc l) }> / st --> <{ $(store_lookup l st) }> / st
 | ST_Deref : forall t1 t1' st st',
     t1 / st --> t1' / st' ->
     <{ ! t1 }> / st --> <{ ! t1' }> / st'
 | ST_Assign : forall v l st,
     value v ->
     l < length st ->
     <{ (loc l) := v }> / st --> <{ unit }> / replace l v st
 | ST_Assign1 : forall t1 t1' t2 st st',
     t1 / st --> t1' / st' ->
     <{ t1 := t2 }> / st --> <{ t1' := t2 }> / st'
 | ST_Assign2 : forall v1 t2 t2' st st',
     value v1 ->
     t2 / st --> t2' / st' ->
     <{ v1 := t2 }> / st --> <{ v1 := t2' }> / st'

where "t '/' st '-->' t' '/' st'" := (step (t,st) (t',st')).

(** 这里应指出一个略显难看之处：
   在 [ST_RefValue] 规则中，
   我们写 [st ++ v::nil] 而非更自然的 [st ++ [v]]
   来扩展状态。
   原因是我们为替换定义的记号使用方括号，
   它与标准库的列表记号冲突。 *)

Hint Constructors step : core.

Definition multistep := (multi step).
Notation "t '/' st '-->*' t' '/' st'" :=
        (multistep (t,st) (t',st'))
        (at level 40, st at level 39, t' at level 39).

(* ################################################################# *)
(** * 类型判断 *)

(** 给自由变量指派类型的上下文与 STLC 完全相同：
  从标识符到类型的偏映射。 *)

Definition context := partial_map ty.

(* ================================================================= *)
(** ** 存储类型 *)

(** 既然已扩展语法与归约规则以容纳引用，
   最后一项工作是为新构造写下类型规则。
   （当然，还要检查这些规则是否可靠！）

   自然，关键问题是：「位置的类型是什么？」
*)

(** 首先注意，对程序员真正书写的项做类型检查时，
   这个问题不会出现。
   具体位置常量只出现在作为归约中间结果的项中；
   它们不在程序员书写的语言里。
   因此，只需在归约序列进行到一半时
   （例如应用前进性或保持性引理时）
   确定位置的类型。
   类型通常被看作程序的_静态_性质。
   但位置的类型依赖于程序的_动态_进展，这也有意义。

   作为首次尝试，注意当我们归约含具体位置的项时，
   结果的类型依赖于起始存储的内容。
   例如，若我们在存储 [[unit, unit]] 中归约项 [!(loc 1)]，
   结果是 [unit]；
   若在存储 [[unit, \x:Unit,x]] 中归约同一项，
   结果是 [\x:Unit,x]。
   相对于前一存储，位置 [1] 类型为 [Unit]，
   相对于后一则类型为 [Unit->Unit]。
   这一观察立即引出位置类型规则的首次尝试：

               Gamma |-- lookup l st : T1
               --------------------------
               Gamma |-- loc l : Ref T1
*)
(** 也就是说，要找出位置 [l] 的类型，
   我们在存储中查出 [l] 的当前内容，
   并计算内容的类型 [T1]。
   位置的类型于是是 [Ref T1]。

   从这里出发，还需再进一步以达到一致状态。
   让项的类型依赖于存储后，
   类型关系从三元关系
   （上下文、项与类型之间）
   变为四元关系。
   新关系是
   （上下文、_存储_、项与类型之间）。
   存储直观上是计算项类型时上下文的一部分。
   因此把这个四元关系写成存储在推演杠左边：
   [Gamma; st |-- t : T]。
   我们的引用类型规则现在具有形式

           Gamma; st |-- lookup l st : T1
           ------------------------------
           Gamma; st |-- loc l : Ref T1
*)
(**
  系统中所有其余类型规则也类似地用存储扩展。
  （其他规则无需对存储做任何有趣之事，
  只需从前提出发传到结论。）

   然而，这条规则并不完全够用。
   一方面，类型检查相当低效，
   因为计算位置 [l] 的类型
   涉及计算 [l] 当前内容 [v] 的类型。
   若 [l] 在项 [t] 中出现多次，
   我们将在构造 [t] 的类型推导过程中
   多次重新计算 [v] 的类型。
   更糟的是，若 [v] 本身含位置，
   我们将不得不在它们每次出现时重新计算_它们_的类型。
   再糟的是，若存储含_环_，
   所提出的位置类型规则可能根本推不出任何东西。
   例如，相对于下列存储，
   位置 [0] 没有有限的类型推导：

  [\x:Nat, (!(loc 1)) x, \x:Nat, (!(loc 0)) x]
*)
(** **** Exercise: 3 stars, standard (cyclic_store)

    你能找到一个项，
  其归约会创建这个特定的循环存储吗？ *)

Theorem cyclic_store:
 exists t,
  t / nil -->*
  <{ unit }> / (<{ \x:Nat, (!(loc 1)) x }> :: <{ \x:Nat, (!(loc 0)) x }> :: nil).
Proof.
 (* FILL IN HERE *) Admitted.
(** [] *)

(** 这些问题源于所提的位置类型规则：
   项中每次提到位置时都要重新计算其类型。
   但直观上这并不必要。
   位置首次创建时，
   我们已知道存入其中的初始值的类型。
   假设强制如下不变式：
   给定位置中所含值的类型_永不改变_。
   尽管后来可能存入其他值，
   这些值始终与初始值类型相同。
   换言之，存储中每个位置都有
   一个单一、确定的类型，
   它在位置被分配时固定。
   那么这些预期类型可以收集为_存储类型（Store Typing）_，
   即一个把位置映到类型的有限函数。

   与其他类型系统一样，
   这一保守类型限制意味着：
   某些本可顺利归约的程序
   仍会被判为非良型。

   与存储的表示方式一样，
   存储类型也简单表示为类型列表：
   索引 [i] 处的类型记录
   我们期望存入单元 [i] 的值的类型。 *)

Definition store_ty := list ty.

(** [store_Tlookup] 函数取出特定索引处的类型。 *)

Definition store_Tlookup (n:nat) (ST:store_ty) :=
 nth n ST <{{ Unit }}>.

(** 假设给定描述存储 [st] 的存储类型 [ST]，
   某项 [t] 将在其中被归约。
   那么我们可以用 [ST] 计算 [t] 结果的类型，
   而从不直接查看 [st]。
   例如，若 [ST] 是 [[Unit, Unit->Unit]]，
   我们可立即推出 [!(loc 1)] 类型为 [Unit->Unit]。
   更一般地，位置的类型规则
   可用存储类型重新表述如下：

                 l < |ST|
          ----------------------------------------------
          Gamma; ST |-- loc l : Ref (store_Tlookup l ST)
*)
(** 也就是说，只要 [l] 是有效位置，
   我们就可通过在 [ST] 中查找来计算 [l] 的类型。
   类型判断再次是四元关系，
   但以存储_类型_而非具体存储为参数。
   其余类型规则类似地用存储类型扩展。 *)

(* ================================================================= *)
(** ** 类型关系 *)

(** 我们现在可以形式化带引用的 STLC 的类型关系。
   下面再次给出我们加入基础 STLC（带数字与 [Unit]）的规则： *)

(**

                l < |ST|
       ----------------------------------------------       (T_Loc)
       Gamma; ST |-- loc l : Ref (store_Tlookup l ST)

             Gamma; ST |-- t1 : T1
           -----------------------------           (T_Ref)
           Gamma; ST |-- ref t1 : Ref T1

           Gamma; ST |-- t1 : Ref T1
           -------------------------            (T_Deref)
            Gamma; ST |-- !t1 : T1

           Gamma; ST |-- t1 : Ref T2
            Gamma; ST |-- t2 : T2
          -----------------------------          (T_Assign)
          Gamma; ST |-- t1 := t2 : Unit
*)

Notation "x '|->' v ';' m " := (update m x v)
 (in custom stlc_tm at level 0, x constr at level 0,
  v custom stlc_ty, right associativity) : stlc_scope.

Notation "x '|->' v " := (update empty x v)
 (in custom stlc_tm at level 0, x constr at level 0, v custom stlc_ty) : stlc_scope.

Notation "'empty'" := empty (in custom stlc_tm) : stlc_scope.

Reserved Notation "<{ Gamma '/' ST '|--' t '\in' T }>"
      (at level 0, Gamma custom stlc_tm at level 200, t custom stlc_tm, T custom stlc_ty).

Inductive has_type (ST : store_ty) : context -> tm -> ty -> Prop :=
 | T_Var : forall Gamma x T1,
   Gamma x = Some T1 ->
   <{ Gamma / ST |-- x \in T1 }>
 | T_Abs : forall Gamma x T1 T2 t1,
   <{ x |-> T2; Gamma / ST |-- t1 \in T1 }> ->
   <{ Gamma / ST |-- \x:T2, t1 \in T2 -> T1 }>
 | T_App : forall T1 T2 Gamma t1 t2,
   <{ Gamma / ST |-- t1 \in T2 -> T1 }> ->
   <{ Gamma / ST |-- t2 \in T2 }> ->
   <{ Gamma / ST |-- t1 t2 \in T1 }>
 | T_Nat : forall Gamma (n : nat),
   <{ Gamma / ST |-- n \in Nat }>
 | T_Succ : forall Gamma t1,
   <{ Gamma / ST |-- t1 \in Nat }> ->
   <{ Gamma / ST |-- succ t1 \in Nat }>
 | T_Pred : forall Gamma t1,
   <{ Gamma / ST |-- t1 \in Nat }> ->
   <{ Gamma / ST |-- pred t1 \in Nat }>
 | T_Mult : forall Gamma t1 t2,
   <{ Gamma / ST |-- t1 \in Nat }> ->
   <{ Gamma / ST |-- t2 \in Nat }> ->
   <{ Gamma / ST |-- t1 * t2 \in Nat }>
 | T_If0 : forall Gamma t1 t2 t3 T0,
   <{ Gamma / ST |-- t1 \in Nat }> ->
   <{ Gamma / ST |-- t2 \in T0 }> ->
   <{ Gamma / ST |-- t3 \in T0 }> ->
   <{ Gamma / ST |-- if0 t1 then t2 else t3 \in T0 }>
 | T_Unit : forall Gamma,
   <{ Gamma / ST |-- unit \in Unit }>
 | T_Loc : forall Gamma l,
   l < length ST ->
   <{ Gamma / ST |-- (loc l) \in Ref $(store_Tlookup l ST) }>
 | T_Ref : forall Gamma t1 T1,
   <{ Gamma / ST |-- t1 \in T1 }> ->
   <{ Gamma / ST |-- (ref t1) \in Ref T1 }>
 | T_Deref : forall Gamma t1 T1,
   <{ Gamma / ST |-- t1 \in Ref T1 }> ->
   <{ Gamma / ST |-- (! t1) \in T1 }>
 | T_Assign : forall Gamma t1 t2 T2,
   <{ Gamma / ST |-- t1 \in Ref T2 }> ->
   <{ Gamma / ST |-- t2 \in T2 }> ->
   <{ Gamma / ST |-- (t1 := t2) \in Unit }>

where "<{ Gamma '/' ST '|--' t '\in' T }>" := (has_type ST Gamma t T).

Hint Constructors has_type : core.

(** 只有当归约使用的具体存储
   符合类型检查时假设的存储类型，
   这些类型规则才能准确预测归约结果。
   这一前提与基础 STLC 中自由变量的情形平行。
   替换引理承诺：若 [Gamma |-- t : T]，
   则可用 [Gamma] 中列出的类型的值
   替换 [t] 中的自由变量，
   得到类型 [T] 的闭项。
   根据类型保持定理，
   若它产生任何结果，
   将归约为类型 [T] 的最终结果。
   下文将看到如何为存储与存储类型
   形式化类似的直观想法。

   但为对程序员真正书写的项做类型检查，
   无需做任何棘手之事去猜存储类型。
   具体位置只出现在作为归约中间结果的项中；
   它们不在程序员书写的语言里。
   因此，我们只需相对于_空_存储类型
   对程序员的项做类型检查。
   随着归约创建新位置，
   只要看新分配单元中初始值的类型，
   就知道如何扩展存储类型。
   这一直观想法将在类型保持定理中形式化。 *)

(* ################################################################# *)
(** * 性质 *)

(** 我们的最后任务是检查标准类型安全性质
   对带引用的 STLC 继续成立。
   前进性定理（「良型项不会卡住」）
   的陈述与证明几乎与 STLC 相同；
   我们只需为新构造在证明中加入几个直接的情形。
   保持性定理更有趣一些，所以先看它。 *)

(* ================================================================= *)
(** ** 良型存储 *)

(** 我们既扩展了归约关系（带初始与最终存储），
   也扩展了类型关系（带存储类型）。
   因此需要改变保持性的陈述，纳入这些参数。
   但不能只加入存储与存储类型
   却不说它们如何相关；下面就是反例： *)

Theorem preservation_wrong : forall ST T t st t' st',
 <{ empty / ST |-- t \in T }> ->
 t / st --> t' / st' ->
 <{ empty / ST |-- t' \in T }>.
Abort.

(** 若相对一组关于存储中值类型的假设做类型检查，
   再对违反这些假设的存储归约，
   结果将是灾难。
   我们说存储 [st] 相对于存储类型 [ST] 是_良型的_，
   若 [st] 中每个位置 [l] 处的项
   具有 [ST] 中位置 [l] 处的类型。
   由于只有闭项 从来会被存入位置（为什么？），
   在空上下文中给它们定类型就足够了。
   下面 [store_well_typed] 的定义将此形式化。 *)


Definition store_well_typed (ST:store_ty) (st:store) :=
 length ST = length st /\
 (forall l, l < length st ->
   <{ empty / ST |-- $(store_lookup l st)
              \in $(store_Tlookup l ST) }>).

(** 非形式地，我们用 [ST |-- st] 表示 [store_well_typed ST st]。 *)

(** 直观地说，存储 [st] 与存储类型 [ST] 一致，
   若存储中每个值都具有存储类型所预测的类型。
   唯一微妙之处在于，给存储中的值定类型时，
   我们向类型关系提供的是同一个存储类型。
   这使我们能够为上面见过的循环存储定类型。 *)

(** **** Exercise: 3 stars, standard (store_not_unique)

    你能找到存储 [st] 与两个不同的存储类型
  [ST1]、[ST2]，
  使得 [ST1 |-- st] 与 [ST2 |-- st] 都成立吗？ *)

(* FILL IN HERE *)

Theorem store_not_unique:
 exists st, exists ST1, exists ST2,
  store_well_typed ST1 st /\
  store_well_typed ST2 st /\
  ST1 <> ST2.
Proof.
 (* FILL IN HERE *) Admitted.
(** [] *)

(** 我们现在可以陈述更接近所需保持性质的东西： *)

Theorem preservation_lesswrong : forall ST T t st t' st',
 <{ empty / ST |-- t \in T }> ->
 t / st --> t' / st' ->
 store_well_typed ST st ->
 <{ empty / ST |-- t' \in T }>.
Abort.

(** 除分配规则 [ST_RefValue] 外，
   该陈述对所有归约规则都成立。
   问题在于该规则给出的存储，
   其定义域比初始存储更大。
   这会证伪上述陈述的结论。
   若 [st'] 含新位置 [l] 的绑定，
   则 [l] 不可能在 [ST] 的定义域中。
   而 [t'] 确实提到 [l]，
   在 [ST] 下将不可定类型。 *)

(** 例如，项 [ref 5] 在空上下文与空存储类型下可定类型，
   但它步进到 [loc 0]，
   而 [loc 0] 在空存储类型下不可定类型。 *)

(* ================================================================= *)
(** ** 扩展存储类型 *)

(** 显然，由于存储可在归约中增大，
   我们需要允许存储_类型_在归约中也增长。
   这促使如下定义。
   我们说存储类型 [ST']_扩展（Extend）_[ST]，
   若 [ST'] 只是是 [ST] 并在末尾加了一些新类型。 *)

Inductive extends : store_ty -> store_ty -> Prop :=
 | extends_nil : forall ST',
   extends ST' nil
 | extends_cons : forall x ST' ST,
   extends ST' ST ->
   extends (x::ST') (x::ST).

(** 例如，含单个类型为 [Nat] 位置的存储类型 [ [Nat] ]
  扩展了空存储类型。 *)

Hint Constructors extends : core.

(** 我们需要一些关于扩展上下文的技术引理。

  首先，在扩展存储类型中查找类型
  与在原存储类型中得到相同结果： *)

Lemma extends_lookup : forall l ST ST',
 l < length ST ->
 extends ST' ST ->
 store_Tlookup l ST' = store_Tlookup l ST.
Proof with auto.
 intros l ST.
 generalize dependent l.
 induction ST as [|a ST2]; intros l ST' Hlen HST'.
 - (* nil *) inversion Hlen.
 - (* cons *) unfold store_Tlookup in *.
  destruct ST'.
  + (* ST' = nil *) inversion HST'.
  + (* ST' = a' :: ST'2 *)
   inversion HST'; subst.
   destruct l as [|l'].
   * (* l = 0 *) auto.
   * (* l = S l' *) simpl. apply IHST2...
    simpl in Hlen; lia.
Qed.

(** 其次，若 [ST'] 扩展 [ST]，
  则 [ST'] 的长度至少与 [ST] 一样长。 *)

Lemma length_extends : forall l ST ST',
 l < length ST ->
 extends ST' ST ->
 l < length ST'.
Proof with eauto.
 intros. generalize dependent l. induction H0; intros l Hlen.
  - inversion Hlen.
  - simpl in *.
   destruct l; try lia.
    apply ->Nat.succ_lt_mono. apply IHextends. lia.
Qed.

(** 最后，[ST ++ T] 扩展 [ST]，且 [extends] 是自反的。 *)

Lemma extends_app : forall ST T,
 extends (ST ++ T) ST.
Proof.
 induction ST; intros T.
 auto.
 simpl. auto.
Qed.

Lemma extends_refl : forall ST,
 extends ST ST.
Proof.
 induction ST; auto.
Qed.

(* ================================================================= *)
(** ** 保持性，终于 *)

(** 我们现在可以给出类型保持性质最终且正确的陈述： *)

Definition preservation_theorem := forall ST t t' T st st',
 <{ empty / ST |-- t \in T }> ->
 store_well_typed ST st ->
 t / st --> t' / st' ->
 exists ST',
   extends ST' ST /\
   <{ empty / ST' |-- t' \in T }> /\
   store_well_typed ST' st'.

(** 保持性定理仅断言存在_某个_
   扩展 [ST] 的存储类型 [ST']，
   使得新项 [t'] 相对于 [ST'] 是良型的。
   这里 [ST'] 在所有旧位置上与 [ST] 一致，
   但定理并未确切告诉我们 [ST'] 是什么。
   直观上，[ST'] 要么是 [ST]，
   要么精确地是 [ST ++ T1::nil]，
   其中 [T1] 是扩展存储 [st ++ v1::nil]
   中值 [v1] 的类型。
   但明确陈述会使定理更复杂，却未必更有用。
   上面较弱的版本已经具有正确形式。
   其结论蕴含其假设，
   可以反复「转曲柄」，
   推出每个_归约序列_保持良型性。
   与前进性性质结合，
   我们得到通常的保证：
   「良型程序绝不出错。」

   为证明这一点，照例需要几条引理。 *)

(* ================================================================= *)
(** ** 替换引理 *)

(** 首先需要标准替换引理的一个简单扩展，
   以及与 STLC 替换引理证明中相同的
   上下文不变性机制。 *)

Lemma weakening : forall Gamma Gamma' ST t T,
   includedin Gamma Gamma' ->
   <{ Gamma / ST |-- t \in T }> ->
   <{ Gamma' / ST |-- t \in T }>.
Proof.
 intros Gamma Gamma' ST t T H Ht.
 generalize dependent Gamma'.
 induction Ht; eauto using includedin_update.
Qed.

Lemma weakening_empty : forall Gamma ST t T,
   <{ empty / ST |-- t \in T }> ->
   <{ Gamma / ST |-- t \in T }>.
Proof.
 intros Gamma ST t T.
 eapply weakening.
 discriminate.
Qed.

Lemma substitution_preserves_typing : forall Gamma ST x U t v T,
 <{ x |-> U; Gamma / ST |-- t \in T }> ->
 <{ empty / ST |-- v \in U }> ->
 <{ Gamma / ST |-- [x:=v]t \in T }>.
Proof.
 intros Gamma ST x U t v T Ht Hv.
 generalize dependent Gamma. generalize dependent T.
 induction t; intros T Gamma H;
 (* in each case, we'll want to get at the derivation of H *)
  inversion H; clear H; subst; simpl; eauto.
 - (* var *)
  rename s into y. destruct (String.eqb_spec x y); subst.
  + (* x=y *)
   rewrite update_eq in H2.
   injection H2 as H2; subst.
   apply weakening_empty. assumption.
  + (* x<>y *)
   apply T_Var. rewrite update_neq in H2; auto.
 - (* abs *)
  rename s into y.
  destruct (String.eqb_spec x y); subst; apply T_Abs.
  + (* x=y *)
   rewrite update_shadow in H5. assumption.
  + (* x<>y *)
   apply IHt.
   rewrite update_permute; auto.
Qed.

(* ================================================================= *)
(** ** 赋值保持存储类型 *)

(** 接下来，我们必须证明，
   用类型适当的新值替换存储中单元的内容
   不会改变存储的整体类型。
   （[ST_Assign] 规则需要这一点。） *)

Lemma assign_pres_store_typing : forall ST st l t,
 l < length st ->
 store_well_typed ST st ->
 <{ empty / ST |-- t \in $(store_Tlookup l ST) }> ->
 store_well_typed ST (replace l t st).
Proof with auto.
 intros ST st l t Hlen HST Ht.
 inversion HST; subst.
 split. rewrite length_replace...
 intros l' Hl'.
 destruct (l' =? l) eqn: Heqll'.
 - (* l' = l *)
  apply eqb_eq in Heqll'; subst.
  rewrite lookup_replace_eq...
 - (* l' <> l *)
  apply eqb_neq in Heqll'.
  rewrite lookup_replace_neq...
  rewrite length_replace in Hl'.
  apply H0...
Qed.

(* ================================================================= *)
(** ** 存储的弱化 *)

(** 最后需要一条关于存储类型的引理：
  若存储类型被新位置扩展，
  扩展后仍允许我们
  给相同的项指派相同的类型。 *)

Lemma store_weakening : forall Gamma ST ST' t T,
 extends ST' ST ->
 <{ Gamma / ST |-- t \in T }> ->
 <{ Gamma / ST' |-- t \in T }>.
Proof with eauto.
 intros. induction H0; eauto.
 - (* T_Loc *)
  rewrite <- (extends_lookup _ _ ST')...
  apply T_Loc.
  eapply length_extends...
Qed.

(** 可用 [store_weakening] 引理证明：
  若存储相对于存储类型是良型的，
  则用 [t] 扩展后的存储，
  相对于用 [t] 的类型扩展后的存储类型，
  仍良型。 *)

Lemma store_well_typed_app : forall ST st t1 T1,
 store_well_typed ST st ->
 <{ empty / ST |-- t1 \in T1 }> ->
 store_well_typed (ST ++ T1::nil) (st ++ t1::nil).
Proof with auto.
 intros.
 unfold store_well_typed in *.
 destruct H as [Hlen Hmatch].
 rewrite app_length, add_comm. simpl.
 rewrite app_length, add_comm. simpl.
 split...
 - (* types match. *)
  intros l Hl.
  unfold store_lookup, store_Tlookup.
  apply le_lt_eq_dec in Hl; destruct Hl as [Hlt | Heq].
  + (* l < length st *)
   apply <-Nat.succ_lt_mono in Hlt.
   rewrite !app_nth1...
   * apply store_weakening with ST. apply extends_app.
    apply Hmatch...
   * rewrite Hlen...
  + (* l = length st *)
   injection Heq as Heq; subst.
   rewrite app_nth2; try lia.
   rewrite <- Hlen.
   rewrite sub_diag. simpl.
   apply store_weakening with ST...
   { apply extends_app. }
   rewrite app_nth2; [|lia].
   rewrite sub_diag. simpl. assumption.
Qed.

(* ================================================================= *)
(** ** 保持性！ *)

(** 既然一切已正确就位，
  保持性的证明实际上相当直接。 *)

(** 先从一条技术引理开始： *)

Lemma nth_eq_last : forall A (l:list A) x d,
 nth (length l) (l ++ x::nil) d = x.
Proof.
 induction l; intros; [ auto | simpl; rewrite IHl; auto ].
Qed.

(** 下面 终于给出保持性定理： *)

Theorem preservation : forall ST t t' T st st',
 <{ empty / ST |-- t \in T }> ->
 store_well_typed ST st ->
 t / st --> t' / st' ->
 exists ST',
   extends ST' ST /\
   <{ empty / ST' |-- t' \in T }> /\
   store_well_typed ST' st'.
Proof with eauto using store_weakening, extends_refl.
 remember empty as Gamma.
 intros ST t t' T st st' Ht.
 generalize dependent t'.
 induction Ht; intros t' HST Hstep;
  subst; try solve_by_invert; inversion Hstep; subst;
  try (eauto using store_weakening, extends_refl).
 (* T_App *)
 - (* ST_AppAbs *) exists ST.
  inversion Ht1; subst.
  split; try split... eapply substitution_preserves_typing...
 - (* ST_App1 *)
  eapply IHHt1 in H0...
  destruct H0 as [ST' [Hext [Hty Hsty]]].
  exists ST'...
 - (* ST_App2 *)
  eapply IHHt2 in H5...
  destruct H5 as [ST' [Hext [Hty Hsty]]].
  exists ST'...
 - (* T_Succ *)
  + (* ST_Succ *)
   eapply IHHt in H0...
   destruct H0 as [ST' [Hext [Hty Hsty]]].
   exists ST'...
 - (* T_Pred *)
  + (* ST_Pred *)
   eapply IHHt in H0...
   destruct H0 as [ST' [Hext [Hty Hsty]]].
   exists ST'...
 (* T_Mult *)
 - (* ST_Mult1 *)
  eapply IHHt1 in H0...
  destruct H0 as [ST' [Hext [Hty Hsty]]].
  exists ST'...
 - (* ST_Mult2 *)
  eapply IHHt2 in H5...
  destruct H5 as [ST' [Hext [Hty Hsty]]].
  exists ST'...
 - (* T_If0 *)
  + (* ST_If0_1 *)
   eapply IHHt1 in H0...
   destruct H0 as [ST' [Hext [Hty Hsty]]].
   exists ST'. split...
 (* T_Ref *)
 - (* ST_RefValue *)
  exists (ST ++ T1::nil).
  inversion HST; subst.
  split.
  { apply extends_app. }
  split.
  { replace <{{ Ref T1 }}>
    with <{{ Ref $(store_Tlookup (length st) (ST ++ T1::nil)) }}>.
   { apply T_Loc.
    rewrite <- H. rewrite app_length, add_comm. simpl. lia. }
   unfold store_Tlookup. rewrite <- H. rewrite nth_eq_last.
   reflexivity. }
  apply store_well_typed_app; assumption.
 - (* ST_Ref *)
  eapply IHHt in H0...
  destruct H0 as [ST' [Hext [Hty Hsty]]].
  exists ST'...
 (* T_Deref *)
 - (* ST_DerefLoc *)
  exists ST. split; try split...
  destruct HST as [_ Hsty].
  replace T1 with (store_Tlookup l ST).
  apply Hsty...
  inversion Ht; subst...
 - (* ST_Deref *)
  eapply IHHt in H0...
  destruct H0 as [ST' [Hext [Hty Hsty]]].
  exists ST'...
 (* T_Assign *)
 - (* ST_Assign *)
  exists ST. split; try split...
  eapply assign_pres_store_typing...
  inversion Ht1; subst...
 - (* ST_Assign1 *)
  eapply IHHt1 in H0...
  destruct H0 as [ST' [Hext [Hty Hsty]]].
  exists ST'...
 - (* ST_Assign2 *)
  eapply IHHt2 in H5...
  destruct H5 as [ST' [Hext [Hty Hsty]]].
  exists ST'...
Qed.

(** **** Exercise: 3 stars, standard, optional (preservation_informal)

    为保持性定理写一份仔细的非形式化证明，
  集中于 [T_App]、[T_Deref]、[T_Assign] 与 [T_Ref]
  情形。

(* FILL IN HERE *)
*)

(* Do not modify the following line: *)
Definition manual_grade_for_preservation_informal : option (nat*string) := None.
(** [] *)

(* ================================================================= *)
(** ** 前进性 *)

(** 如前所述，本系统的前进性相当容易证明；
  证明与 STLC 的前进性证明非常相似，
  只是为新语法构造多了几个情形。 *)

Theorem progress : forall ST t T st,
 <{ empty / ST |-- t \in T }> ->
 store_well_typed ST st ->
 (value t \/ exists t' st', t / st --> t' / st').
Proof with eauto.
 intros ST t T st Ht HST. remember empty as Gamma.
 induction Ht; subst; try solve_by_invert...
 - (* T_App *)
  right. destruct IHHt1 as [Ht1p | Ht1p]...
  + (* t1 is a value *)
   inversion Ht1p; subst; try solve_by_invert.
   destruct IHHt2 as [Ht2p | Ht2p]...
   * (* t2 steps *)
    destruct Ht2p as [t2' [st' Hstep]].
    exists <{ (\ x0 : T0, t0) t2' }>, st'...
  + (* t1 steps *)
   destruct Ht1p as [t1' [st' Hstep]].
   exists <{ t1' t2 }>, st'...
 - (* T_Succ *)
  right. destruct IHHt as [Ht1p | Ht1p]...
  + (* t1 is a value *)
   inversion Ht1p; subst; try solve [ inversion Ht ].
   * (* t1 is a const *)
    exists <{ $(S n) }>, st...
  + (* t1 steps *)
   destruct Ht1p as [t1' [st' Hstep]].
   exists <{ succ t1' }>, st'...
 - (* T_Pred *)
  right. destruct IHHt as [Ht1p | Ht1p]...
  + (* t1 is a value *)
   inversion Ht1p; subst; try solve [inversion Ht ].
   * (* t1 is a const *)
    exists <{ $(n - 1) }>, st...
  + (* t1 steps *)
   destruct Ht1p as [t1' [st' Hstep]].
   exists <{ pred t1' }>, st'...
 - (* T_Mult *)
  right. destruct IHHt1 as [Ht1p | Ht1p]...
  + (* t1 is a value *)
   inversion Ht1p; subst; try solve [inversion Ht1].
   destruct IHHt2 as [Ht2p | Ht2p]...
   * (* t2 is a value *)
    inversion Ht2p; subst; try solve [inversion Ht2].
    exists <{ $(n * n0) }>, st...
   * (* t2 steps *)
    destruct Ht2p as [t2' [st' Hstep]].
    exists <{ n * t2' }>, st'...
  + (* t1 steps *)
   destruct Ht1p as [t1' [st' Hstep]].
   exists <{ t1' * t2 }>, st'...
 - (* T_If0 *)
  right. destruct IHHt1 as [Ht1p | Ht1p]...
  + (* t1 is a value *)
   inversion Ht1p; subst; try solve [inversion Ht1].
   destruct n.
   * (* n = 0 *) exists t2, st...
   * (* n = S n' *) exists t3, st...
  + (* t1 steps *)
   destruct Ht1p as [t1' [st' Hstep]].
   exists <{ if0 t1' then t2 else t3 }>, st'...
 - (* T_Ref *)
  right. destruct IHHt as [Ht1p | Ht1p]...
  + (* t1 steps *)
   destruct Ht1p as [t1' [st' Hstep]].
   exists <{ref t1'}>, st'...
 - (* T_Deref *)
  right. destruct IHHt as [Ht1p | Ht1p]...
  + (* t1 is a value *)
   inversion Ht1p; subst; try solve_by_invert.
   eexists. eexists. apply ST_DerefLoc...
   inversion Ht; subst. inversion HST; subst.
   rewrite <- H...
  + (* t1 steps *)
   destruct Ht1p as [t1' [st' Hstep]].
   exists <{ ! t1' }>, st'...
 - (* T_Assign *)
  right. destruct IHHt1 as [Ht1p|Ht1p]...
  + (* t1 is a value *)
   destruct IHHt2 as [Ht2p|Ht2p]...
   * (* t2 is a value *)
    inversion Ht1p; subst; try solve_by_invert.
    eexists. eexists. apply ST_Assign...
    inversion HST; subst. inversion Ht1; subst.
    rewrite H in H4...
   * (* t2 steps *)
    destruct Ht2p as [t2' [st' Hstep]].
    exists <{ t1 := t2' }>, st'...
  + (* t1 steps *)
   destruct Ht1p as [t1' [st' Hstep]].
   exists <{ t1' := t2 }>, st'...
Qed.

(* ################################################################# *)
(** * 引用与非终止 *)

(** 关于 STLC 的一个重要事实
  （在 [Norm] 一章中证明）
  是它是_可规范化（Normalizing）_的，
  即每个良型项都可在有限步内归约为值。

  那 STLC + 引用呢？
  令人惊讶的是，加入引用会失去规范化性质。
  STLC + 引用中存在良型项，
  它们可以永远归约下去，
  却从未达到规范形式！ *)

(** 我们如何构造这样的项？
  主要想法是让一个函数调用它自己。
  我们先构造一个函数，
  它调用存放在引用单元中的另一个函数；
  诀窍在于我们随后把对它自己的引用走私进去！

  (\r:Ref (Unit -> Unit),
    r := (\x:Unit,(!r) unit); (!r) unit)
  (ref (\x:Unit,unit))
*)

(** 首先，[ref (\x:Unit,unit)]
   创建对类型 [Unit -> Unit] 的单元的引用。
   然后把该引用作为实参传给一个函数。
   该函数把它绑定到名字 [r]，
   并给它赋值 [\x:Unit,(!r) unit]。
   这个函数忽略自己的实参，
   再以 [unit] 调用 [r] 中所存的函数。
   但当然，那个函数就是它自己！
   为启动发散循环，
   我们通过求值 [(!r) unit]
   来执行单元中所存的函数。

  下面是 Rocq 中的发散项： *)

Module ExampleVariables.

Open Scope string_scope.

Definition x := "x".
Definition y := "y".
Definition r := "r".
Definition s := "s".

End ExampleVariables.

Module RefsAndNontermination.
Import ExampleVariables.

Definition loop_fun :=
 <{ \x : Unit, (!r) unit }>.

Definition loop :=
 <{ (\r : Ref (Unit -> Unit),
    (( r := loop_fun );
    ( (! r) unit ) ))
   (ref (\x : Unit, unit)) }> .
(** 该项是良型的： *)

Import ListNotations.

Lemma loop_typeable : exists T, <{ empty / [] |-- loop \in T }>.
Proof with eauto.
 eexists. unfold loop. unfold loop_fun.
 eapply T_App...
 eapply T_Abs...
 eapply T_App...
  eapply T_Abs. eapply T_App. eapply T_Deref. eapply T_Var.
  rewrite update_neq; [|intros; discriminate].
  rewrite update_eq. reflexivity. auto.
 eapply T_Assign.
  eapply T_Var. rewrite update_eq. reflexivity.
 eapply T_Abs.
  eapply T_App...
   eapply T_Deref. eapply T_Var. reflexivity.
Qed.

(** 为形式地证明该项发散，
  我们首先定义单步归约关系的 [step_closure]，
  记作 [-->+]。
  它类似单步归约的自反步闭包
  （我们一直写作 [-->*]），
  只是并非自反：
  [t -->+ t'] 意味着 [t] 可通过_一步或多步_
  归约到达 [t']。 *)

Inductive step_closure {X:Type} (R: relation X) : X -> X -> Prop :=
 | sc_one : forall (x y : X),
        R x y -> step_closure R x y
 | sc_step : forall (x y z : X),
        R x y ->
        step_closure R y z ->
        step_closure R x z.

Definition multistep1 := (step_closure step).
Notation "t1 '/' st '-->+' t2 '/' st'" :=
    (multistep1 (t1,st) (t2,st'))
    (at level 40, st at level 39, t2 at level 39).

(** 现在，我们可以证明表达式 [loop] 归约为
  表达式 [!(loc 0) unit]
  与大小为一的存储 [[r:=(loc 0)]loop_fun]。 *)

(** 为方便起见，引入 [normalize] 策略的一个轻微变体，
  称为 [reduce]。
  它在每一步尝试用 [multi_refl] 解目标，
  而非等到目标不能再归约。
  要点正是 [loop] 不规范化，
  旧的 [normalize] 策略
  会永远归约它，陷入无穷循环！ *)

Ltac print_goal := match goal with |- ?x => idtac x end.
Ltac reduce :=
  repeat (print_goal; eapply multi_step ;
      [ (eauto 10; fail) | compute];
      try solve [apply multi_refl]).

(** 接下来，我们用 [reduce] 证明
  [loop] 从空存储步进到 [!(loc 0) unit]。 *)

Lemma loop_steps_to_loop_fun :
 loop / nil -->*
 <{ (! (loc 0)) unit }> / cons <{ [r := loc 0] loop_fun }> nil.
Proof.
 unfold loop.
 reduce.
Qed.

(** 最后，我们证明后一表达式
  在两步内归约为它自己！ *)

Lemma loop_fun_step_self :
 <{ (! (loc 0)) unit }> / cons <{ [r := loc 0] loop_fun }> nil -->+
 <{ (! (loc 0)) unit }> / cons <{ [r := loc 0] loop_fun }> nil.
Proof with eauto.
 unfold loop_fun; simpl.
 eapply sc_step. apply ST_App1...
 eapply sc_one. compute. apply ST_AppAbs...
Qed.

(** **** Exercise: 4 stars, standard (factorial_ref)

    用上述思想在带引用的 STLC 中实现阶乘函数。
  （无需形式化证明它确实表现得像阶乘。
  只需取消下面示例的注释，
  确保它作用于实参 [4] 时给出正确结果即可。） *)

Definition factorial : tm
 (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Lemma factorial_type : <{ empty / nil |-- factorial \in (Nat -> Nat) }>.
Proof with eauto.
 (* FILL IN HERE *) Admitted.

(** 若你的定义正确，
  你应能直接取消下面示例的注释；
  证明用 [reduce] 策略应能完全自动完成。 *)

(*
Lemma factorial_4 : exists st,
 <{ factorial 4 }> / nil -->* tm_const 24 / st.
Proof.
 eexists. unfold factorial. reduce.
Qed.
*)
(** [] *)

(* ################################################################# *)
(** * 附加习题 *)

(** **** Exercise: 5 stars, standard, optional (garbage_collector)

    挑战题：修改我们的形式化，纳入垃圾回收的说明，
  并证明它满足你能想到的任何良好性质。

    [] *)

End RefsAndNontermination.
End STLCRef.

(* 2026-11-26 07:19 *)
