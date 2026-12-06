(** * Verif_strlib: 字符串函数 *)

(**  本章展示如何证明使用空字符结尾字符串的 C 程序的正确性。

 以下是几个来自 C 标准库的函数（[strlib.c]）：

    #include <stddef.h>

    size_t strlen(const char *str) {
      size_t i;
      for (i=0; ; i++)
        if (str[i]==0) return i;
    }

    char *strcpy(char *dest, const char *src) {
      size_t i;
      for(i = 0;; i++){
        char d = src[i];
        dest[i] = d;
        if(d == 0) return dest;
      }
    }

    int strcmp(const char *str1, const char *str2) {
      size_t i;
      for(i = 0;; i++){
        char d1 = str1[i];
        char d2 = str2[i];
        if(d1 == 0 && d2 == 0) return 0;
        else if(d1 < d2) return -1;
        else if(d1 > d2) return 1;
      }
    }
*)

(* ################################################################# *)
(** * 标准样板 *)

Require VC.Preface. (* 检查 VST 版本是否正确 *)
Require Import VST.floyd.proofauto.
Require Import VC.strlib.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.
Require Import VC.hints.  (* 为本教程导入特殊提示。 *)
Require Import Stdlib.Strings.Ascii.

(* ################################################################# *)
(** * 空字符结尾字符串的表示 *)

(** Rocq 将字符串表示为类似列表的 Ascii 字符【归纳类型|Inductive】： *)
Locate string.  (* Coq.Strings.String.string *)
Print string.
(* Inductive string : Set :=
    EmptyString : string | String : Ascii.ascii -> string -> string *)

(** C 编程语言将【字符|Character】表示为单个字节，
   即 8 位有符号或无符号整数。
   在 Rocq 中，我们用 [byte] 类型表示 8 位整数。 *)
Print byte.  (* Notation byte := Byte.int

    CompCert 的 [Byte] 模块是 n 位整数的 8 位实例，
   正如 [Int] 模块是 32 位实例一样。

   这里我们可以查看 [Byte] 中关于 8 位模整数理论有哪些定理： *)

Search byte. (* 定理列表太长，此处略去！ *)

(** 我们可以把 Rocq 字符串转换为字节列表： *)

Fixpoint string_to_list_byte (s: string) : list byte :=
  match s with
  | EmptyString => nil
  | String a s' => Byte.repr (Z.of_N (Ascii.N_of_ascii a))
                                      :: string_to_list_byte s'
  end.

Definition Hello := "Hello"%string.
Definition Hello' := string_to_list_byte Hello.

Eval simpl in string_to_list_byte Hello.
 (* = [Byte.repr 72; Byte.repr 101; Byte.repr 108;
      Byte.repr 108; Byte.repr 111]   :   list byte *)

Section StringDemo.

  Variable p : val.  (* 假设我们在内存中有一个地址 *)

(** 要描述内存中的单个字节，可将 [data_at] 与有符号字符类型配合使用： *)
Print tschar.  (* = Tint I8 Signed noattr : type *)
Check (data_at Tsh tschar (Vint (Int.repr 72)) p).  (* : mpred *)

(** [data_at Tsh tschar (Vint (Int.repr 72)) p] 是一个 [mpred]，
 即分离逻辑中的【内存谓词|Memory Predicate】。
 它表示：内存地址 [p] 处存有一段长度与类型 [tschar] 相符的字节序列，
 此处即一个字节，其内容表示整数 72。
 地址 [p] 处内存的【所有权份额|Ownership Share】
 （即访问权限）为「最大份额」[Tsh]。 *)

Check (data_at Tsh tschar (Vbyte (Byte.repr 72))).
(** 我们可以用 [Vbyte (Byte.repr 72)] 表达相同的含义。
 实际上，[Vbyte] 并非 CompCert 的原始值，而是一个定义： *)
Print Vbyte. (* = fun c : byte => Vint (Int.repr (Byte.signed c))
     : byte -> val *)

Goal Vbyte (Byte.repr 72) = Vint (Int.repr 72).
Proof. reflexivity. Qed.

Goal Vbyte (Byte.repr 72) = Vint (Int.repr 72).
Proof.
  unfold Vbyte.
  rewrite Byte.signed_repr.
  auto.
  rep_lia.
Qed.

(** C 语言将长度为 [k] 的字符串表示为非空字符（字节）数组，
   末尾以空字符结束。
   在分离逻辑中，我们用 [cstring] 内存谓词来表示它： *)

Locate cstring. (* VST.floyd.entailer.cstring *)
Print cstring. (* =
  fun {CS : compspecs} (sh : Share.t) (s : list byte) (p : val) =>
  !! (~ In Byte.zero s) &&
  data_at sh (tarray tschar (Zlength s + 1)) (map Vbyte (s++[Byte.zero])) p *)

(** 下面是一个 [cstring] 谓词示例，
 表示地址 [p] 处存有一个表示「Hello」的空字符结尾字符串： *)

Check (cstring Tsh Hello' p). (* : mpred *)

(** 展开 [cstring] 的定义后，这等价于： *)

Check (
  !! (~ In Byte.zero Hello') &&
  data_at Tsh (tarray tschar (5 + 1)) (map Vbyte (Hello'++[Byte.zero])) p ).

(** 它断言列表 [Hello'] 中不含等于 [Byte.zero] 的元素，
 且内存地址 [p] 处存有一个 6 字节数组，
 内容为 [Hello'] 末尾追加一个 [Byte.zero]。

 有时我们知道，长度为 [n] 的数组内存有一个空字符结尾字符串。
 它由三部分组成：先是 [k] 个非空字符（其中 [k<n]），
 接着一个空字符，
 最后是 [n-(k+1)] 个未初始化（或不必关心）的字符。
 我们用 [cstringn] 谓词来表示这种情况。 *)
Print cstringn. (* =
 fun {CS : compspecs} (sh : Share.t) (s : list byte) (n : Z) (p : val) =>
 !! (~ In Byte.zero s) &&
 data_at sh (tarray tschar n)
  (map Vbyte (s ++ [Byte.zero]) ++
   Zrepeat Vundef (n - (Zlength s + 1))) p *)

Check (cstringn Tsh Hello' 10 p). (* : mpred *)

End StringDemo.

(* ################################################################# *)
(** * 关于 C 字符串内容的推理 *)

(** 在关于 C 字符串的分离逻辑证明中，
  常会遇到与下列引理类似的证明目标： *)
Lemma demonstrate_cstring1:
 forall i contents
   (H:  ~ In Byte.zero contents)
   (H0: Znth i (contents ++ [Byte.zero]) <> Byte.zero)
   (H1: 0 <= i <= Zlength contents),
   0 <= i + 1 < Zlength (contents ++ [Byte.zero]).
Proof.
intros.
(**
   空字符结尾字符串是包含三部分的字符数组：
   - 字符串的内容，其中不含 '\0' 字符；
   - 空终止字符，等于 Byte.zero；
   - 空字符之后数组中剩余的无效数据。
   处理字符串时，横线上方应维持三类假设：
   - 假设 [H] 说明内容中不含空字符；
   - 假设 [H0] 通常来自循环测试 [s[i]!=0]；
   - [H1] 通常来自循环不变式：循环迭代变量
   [_i]（取值 [i]）正在遍历数组。
   我们希望循环行至空字符为止，不再越过它，
   即最多到达内容末尾之后的一个位置。

   [cstring] 策略会综合处理这三条假设，
   从而得出 [i < Zlength contents]。 *)
assert (H7: i < Zlength contents) by cstring.

(** 实际上，[cstring] 策略能证明由此经 rep_lia 推导出的
   任何推论。例如： *)
clear H7.
autorewrite with sublist.
cstring.
Qed.

(** 再看一个例子。当遍历字符串内容的循环走到末尾时，
   循环测试 [s[i]!=0] 为假，因此 [s[i]=0]。 *)
Lemma demonstrate_cstring2:
 forall i contents
   (H: ~ In Byte.zero contents)
   (H0: Znth i (contents ++ [Byte.zero]) = Byte.zero)
   (H1: 0 <= i <= Zlength contents),
   i = Zlength contents.
Proof.
intros.
(** 假设 [H0] 表示循环测试判定 [s[i]=0]，
   据此 [cstring] 即可证明 [i = Zlength contents]。 *)
cstring.
Qed.

(* ################################################################# *)
(** * 函数规约 *)

(** [strlen(s)] 返回字符串 [s] 的长度。 *)
Definition strlen_spec :=
 DECLARE _strlen
  WITH sh: share, s : list byte, str: val
  PRE [ tptr tschar ]
    PROP (readable_share sh)
    PARAMS (str)
    SEP (cstring sh s str)
  POST [ size_t ]
    PROP ()
    RETURN (Vptrofs (Ptrofs.repr (Zlength s)))
    SEP (cstring sh s str).

(* ================================================================= *)
(** ** 关于 size_t 的题外话

    Vptrofs？Ptrofs.repr？这是什么？

  编写可同时移植到 64 位与 32 位平台的 C 程序时，
  程序员会使用 [size_t]。该 typedef 表示
  与指针等宽的无符号（long）整数类型。
  在可验证 C 中，size_t 对应的 C 无符号类型为： *)
Print size_t.
(*   = if Archi.ptr64
         then Tlong Unsigned noattr
         else Tint I32 Unsigned noattr

    因此，在 RETURN 子句中，我们不返回
    [Vlong (Int64.repr (Zlength s))] 或 [Vint (Int.repr (Zlength s))]
   这类不可移植的值，而是使用 Vptrofs，它视平台情况表示 Vlong 或 Vint： *)
Print Vptrofs.
(*  =  fun n : ptrofs =>
          if Archi.ptr64
          then Vlong (Ptrofs.to_int64 n)
          else Vint (Ptrofs.to_int n)

    拗口的「ptrofs」是「pointer offset」（指针偏移）的缩写，
    这是 CompCert 的命名习惯，不必深究。
    Vptrofs 的实参类型为 [ptrofs]，即 [Ptrofs.int]。
    在 64 位配置下，Ptrofs 模块与 Int64 同构；
    在 32 位配置下，则与 Int 同构。两者虽同构却不相同，
    不过有专门的引理将它们联系起来： *)
Search Ptrofs.int Int64.int.
Search Ptrofs.int Int.int.
(**  VST-Floyd 提供的证明自动化策略会在合适之处
      自动应用这些引理。例如在本章的证明中，
      你不必为 Vptrofs 做太多特殊处理。 *)

(* ----------------------------------------------------------------- *)
(** *** 关于 size_t 的题外话结束 *)

(** [strcpy(dest,src)] 将字符串 [src] 复制到数组 [dest] 中。 *)
Definition strcpy_spec :=
 DECLARE _strcpy
  WITH wsh: share, rsh: share, dest : val, n : Z, src : val, s : list byte
  PRE [ tptr tschar, tptr tschar ]
    PROP (writable_share wsh; readable_share rsh; Zlength s < n)
    PARAMS (dest; src)
    SEP (data_at_ wsh (tarray tschar n) dest; cstring rsh s src)
  POST [ tptr tschar ]
    PROP ()
    RETURN (dest)
    SEP (cstringn wsh s n dest; cstring rsh s src).

(** [strcmp(s1,s2)] 按【字典序|Lexicographic Order】
  比较字符串 s1 与 s2。该函数规约对实际行为存在
  【规约不足|Underspecification】，因为它只规约了相等性测试。 *)
Definition strcmp_spec :=
 DECLARE _strcmp
  WITH sh1: share, sh2: share, str1 : val, s1 : list byte, str2 : val,
       s2 : list byte
  PRE [ tptr tschar, tptr tschar ]
    PROP (readable_share sh1; readable_share sh2)
    PARAMS (str1; str2)
    SEP (cstring sh1 s1 str1; cstring sh2 s2 str2)
  POST [ tint ]
   EX i : int,
    PROP (if Int.eq_dec i Int.zero then s1 = s2 else s1 <> s2)
    RETURN (Vint i)
    SEP (cstring sh1 s1 str1; cstring sh2 s2 str2).

Definition Gprog : funspecs := [ strlen_spec; strcpy_spec; strcmp_spec ].

(* ################################################################# *)
(** * [strlen] 函数的证明 *)

(** **** 练习： 2 stars，标准 (body_strlen) *)
Lemma body_strlen: semax_body Vprog Gprog f_strlen strlen_spec.
Proof.
start_function.
(** 看横线下方的证明目标。断言是

  PROP ( )  LOCAL (temp _str str)  SEP (cstring sh s str))

 证明字符串处理函数时，首先要决定一件事：
  该函数是【抽象地】处理字符串，
  还是通过下标访问数组、逐个查看字符？
  - 若是抽象处理，我们【不】应展开 [cstring] 的定义。
  - 若直接通过下标访问数组，则【必须】展开 [cstring]。
  由于 [strlen] 函数确实会访问数组内容，
  我们先展开 [cstring]。*)
unfold cstring in *.
(** 现在断言的 [SEP] 子句中有一个 [Prop] 命题
    [~ In Byte.zero s]，可用 [Intros] 将它移到横线上方。 *)
Intros.
forward. (* i=0; *)

(** 现在遇到了一个 for 循环。与简单的 while 循环不同，for 循环可能包含：
 - [break;]（提前终止整个循环）
 - [continue;]（提前结束本轮循环体，跳至自增步骤）
 因此，简单的霍尔逻辑 _while_ 规则并不总是适用。
 可验证 C 中循环策略的一般形式为：

  forward_loop Inv1  continue: Inv2 break: Inv3

 其中 [Inv1] 是循环测试前成立的不变式，
 [Inv2] 是自增步骤前成立的不变式，
 [Inv3] 是循环的后置条件。

 [continue: Inv2] 和 [break: Inv3] 均可选。
 许多情况下，[forward_loop] 策略能自行判断：
 若循环中不含 [continue] 语句，则不需要 [continue:] 不变式；
 若不含 [break] 语句，或循环之后没有其他命令，
 则不需要 [break:] 后置条件。

  下面我们先试着用单个循环不变式来处理这个循环： *)
forward_loop  (EX i : Z,
  PROP (0 <= i < Zlength s + 1)
  LOCAL (temp _str str; temp _i (Vptrofs (Ptrofs.repr i)))
  SEP (data_at sh (tarray tschar (Zlength s + 1))
          (map Vbyte (s ++ [Byte.zero])) str)).
(** 注意将 [temp _i] 绑定到值 [Vptrofs (Ptrofs.repr i)] 的 [LOCAL] 子句。
   这是什么？原来，在推理 C 程序时，我们需要：
  - 8 位整数，[Byte.int] 或简写 [byte]
  - 32 位整数，[Int.int] 或简写 [int]
  - 64 位整数，[Int64.int]
  此外，C 语言中还有一个写作 [size_t] 的概念，
  即【与指针同位数的整数类型】。
  它可能与 32 位 int 相同，也可能与 64 位 int 相同。

  因此，正如 CompCert 提供了用于推理 32 位整数的 [Int] 模块
  和 64 位整数的 Int64 模块一样，它也提供了用于推理【指针偏移】
  的 [Ptrofs] 模块。[Ptrofs] 与 [Int64] 或 [Int] 之一同构
  （但不相同），取决于布尔值 [Archi.ptr64]。 *)

Compute Archi.ptr64. (* = false : bool *)

(** 若计算结果为 [false]，则说明当前安装的可验证 C 配置为 32 位指针；
 若为 [true]，则配置为 64 位。无论哪种配置，我们都使用 [Vptrofs]
 将 [Ptrofs.int] 转换为 CompCert [val]。正如使用 [size_t] 可以写出
 兼容 32 位与 64 位指针的 C 程序一样，使用 [Ptrofs] 也能写出
 可移植的证明脚本。 *)
Print Vptrofs. (* =
 fun n : ptrofs =>
   if Archi.ptr64 then Vlong (Ptrofs.to_int64 n)
                  else Vint (Ptrofs.to_int n)
     : ptrofs -> val

    因此，[_i] 是 [size_t] 类型的 C 变量，[i] 是 [Z] 类型的 Rocq 变量，
  而 [Vptrofs (Ptrofs.repr i)] 则是将 [i] 【表示】为 [val] 的 CompCert 值。 *)

assert (Example: Archi.ptr64=false ->
          forall n, Vptrofs (Ptrofs.repr n) = Vint (Int.repr n)). {
 intro Hx; try discriminate Hx. (* 以防 Archi.ptr64 = true *)
  (* 在 32 位 C 系统中： *)
all:  intros.
all:  hint.
all:  autorewrite with norm.
all:  auto.
} clear Example.

(** 现在来证明 [forward_loop] 的所有子目标。 *)
* (* 证明前置条件蕴含循环不变式 *)
(* 在这里填写 *) admit.
* (* 证明循环体保持不变式 *)
(* 在这里填写 *) admit.
(* 在这里填写 *) Admitted.
(** [] *)

(* ################################################################# *)
(** * [strcpy] 函数的证明 *)

(** **** 练习： 2 stars，标准 (strcpy_then_clause)

    下一条引理（或其变体）将在 [strcpy] 函数的证明中用到
 （位于 _if_ 语句的 _then_ 子句中）。 *)
Lemma strcpy_then_clause:
  forall (wsh: share) (dest: val) (n: Z) (s: list byte),
  Zlength s < n ->
  ~ In Byte.zero s ->
    data_at wsh (tarray tschar n)
      (map Vbyte (sublist 0 (Zlength s) s) ++
       upd_Znth 0 (Zrepeat Vundef (n - Zlength s))
         (Vint (Int.repr (Byte.signed (Znth (Zlength s) (s ++ [Byte.zero]))))))
      dest
  |-- data_at wsh (tarray tschar n)
        (map Vbyte (s ++ [Byte.zero]) ++
             Zrepeat Vundef (n - (Zlength s + 1)))
        dest.
Proof.
intros.
apply derives_refl'.
f_equal.
Check Zrepeat_app.  (* 提示：这条引理会用到。 *)
Check upd_Znth_app1.     (* 提示：这条引理会用到。 *)
Check app_Znth2.         (* 提示：这条引理会用到。 *)
Check Znth_0_cons.       (* 提示：这条引理会用到。 *)
(* 其他有用的引理有 map_app、app_assoc *)
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 2 stars，标准 (strcpy_else_clause) *)
Lemma strcpy_else_clause: forall wsh dest n s i,
  Zlength s < n ->
  ~ In Byte.zero s ->
  0 <= i < Zlength s + 1 ->
  Znth i (s ++ [Byte.zero]) <> Byte.zero ->
     data_at wsh (tarray tschar n)
      (upd_Znth i (map Vbyte (sublist 0 i s)
                       ++ Zrepeat Vundef (n - i))
             (Vint (Int.repr (Byte.signed (Znth i (s ++ [Byte.zero])))))) dest
  |-- data_at wsh (tarray tschar n)
      (map Vbyte (sublist 0 (i + 1) s)
           ++ Zrepeat Vundef (n - (i + 1))) dest.
Proof.
intros.
apply derives_refl'.
f_equal.
(** 这里有用的引理有：upd_Znth_app2、sublist_split、
repeat_app'、app_Znth1、map_app、app_assoc、sublist_len_1。 *)
(* 在这里填写 *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** data_at 并非单射！

    [Vundef] 值表示【未初始化】、【未定义】，
   或【已定义但不关心】。考虑这条引理： *)
Lemma data_at_Vundef_example:
  forall i n sh p,
    0 <= i < n ->
  data_at sh (tarray tschar n)
          (Zrepeat (Vbyte Byte.zero) (i+1)
             ++ Zrepeat Vundef (n-(i+1))) p
 |--
  data_at sh (tarray tschar n)
          (Zrepeat (Vbyte Byte.zero) i
             ++ Zrepeat Vundef (n-i)) p.
Proof.
intros.

(** 该证明目标的含义是：若单元 [0 <= j < i+1] 全为零且单元
   [i+1 <= j < n] 不必关心，则可推出一个较弱的陈述，
   即单元 [0 <= j < i] 全为零且单元 [i <= j < n] 不必关心。

   现在，我们试着用与 [strcpy_then_clause] 相同的方法来证明它： *)
apply derives_refl'.
f_equal.
rewrite <- Zrepeat_app by lia.
replace (n-i) with (1 + (n-(i+1))) by lia.
rewrite <- Zrepeat_app by lia.
rewrite !app_assoc.
f_equal.
f_equal.
(** 哎呀！当前的证明目标是 False！
 问题在于我们不应应用 [derives_refl']。 *)
Abort.

Lemma data_at_Vundef_example:
  forall i n sh p,
    0 <= i < n ->
  data_at sh (tarray tschar n)
          (Zrepeat (Vbyte Byte.zero) (i+1)
             ++ Zrepeat Vundef (n-(i+1))) p
 |--
  data_at sh (tarray tschar n)
          (Zrepeat (Vbyte Byte.zero) i
             ++ Zrepeat Vundef (n-i) ) p.
Proof.
intros.
rewrite <- Zrepeat_app by lia.
replace (n-i) with (1 + (n-(i+1))) by lia.
rewrite <- Zrepeat_app by lia.
rewrite <- !app_assoc.
Check split2_data_at_Tarray_app.
(*  forall (cs : compspecs) (mid n : Z) (sh : Share.t)
    (t : type) (v1 v2 : list (reptype t)) (p : val),
  Zlength v1 = mid ->
  Zlength v2 = n - mid ->
  data_at sh (tarray t n) (v1 ++ v2) p =
  data_at sh (tarray t mid) v1 p *
  data_at sh (tarray t (n - mid)) v2
    (field_address0 (tarray t n) [ArraySubsc mid] p)
*)
rewrite (split2_data_at_Tarray_app i) by list_solve.
rewrite (split2_data_at_Tarray_app 1) by list_solve.
rewrite (split2_data_at_Tarray_app i) by list_solve.
rewrite (split2_data_at_Tarray_app 1) by list_solve.
cancel.
Qed.

(** 为什么这样行得通？我们来看一个更简单的例子。 *)

Lemma cancel_example:
 forall sh i j p q,
   data_at sh tint (Vint i) p * data_at sh tint (Vint j) q
 |-- data_at sh tint (Vint i) p * data_at sh tint (Vundef) q.
Proof.
intros.
(** 取消下面这行的注释，注意它能直接解决目标。 *)
(* cancel.

    [cancel] 将目标拆分为两个子目标： *)
apply sepcon_derives.
-
(** 在第一个子目标中，我们利用 |-- 的自反性。 *)
apply derives_refl.
-
(** 在第二个子目标中，我们利用这一性质：【任何】值都蕴含 Vundef；
  更一般地，对任意 CompCert 类型 t，【任何】值都蕴含 [default_val t]。 *)
apply stronger_default_val.
Qed.

(** 这个例子说明：要证明

   data_at sh t a p |-- data_at sh t b p

   当 (a=b) 时，可以用下列方式简化目标

   apply derives_refl'; f_equal.

   但若 a 在定义程度上严格高于 b，则 derives_refl' 就不适用了。 *)

(** **** 练习： 3 stars，标准 (body_strcpy) *)
Lemma body_strcpy: semax_body Vprog Gprog f_strcpy strcpy_spec.
Proof.
start_function.
(** 由于该函数通过下标访问字符串，并非【抽象地】处理字符串，
  因此我们必须展开 [cstring] 与 [cstringn]。 *)
unfold cstring,cstringn in *.
forward.
Intros.
forward_loop (EX i : Z,
  PROP (0 <= i < Zlength s + 1)
  LOCAL (temp _i (Vptrofs (Ptrofs.repr i)); temp _dest dest; temp _src src)
  SEP (data_at wsh (tarray tschar n)
        (map Vbyte (sublist 0 i s) ++ Zrepeat Vundef (n - i)) dest;
       data_at rsh (tarray tschar (Zlength s + 1)) (map Vbyte (s ++ [Byte.zero])) src)).
+ (* 证明前置条件蕴含循环不变式 *)
(* 在这里填写 *) admit.
+ (* 证明循环体

    在本证明的 [then] 子句中，你可能会遇到与引理 strcpy_then_clause
  相似但并不完全相同的证明目标。此时可沿用该练习中的证明技巧。
  else 子句同理，对应 strcpy_else_clause。 *)
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 3 stars，标准 (example_call_strcpy)

    证明一个调用 [strcpy] 的函数的正确性。

  int example_call_strcpy(void) {
    char buf[10];
    strcpy(buf,"Hello");
    return buf[0];
  }
*)

Definition stringlit_1_contents := Hello' ++ [Byte.zero].

Definition example_call_strcpy_spec :=
 DECLARE _example_call_strcpy
  WITH gv: globals
  PRE [  ]
    PROP ()
    PARAMS() GLOBALS (gv)
    SEP (cstring Ews Hello' (gv ___stringlit_1))
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (Z.of_N (Ascii.N_of_ascii "H"%char))))
    SEP (cstring Ews Hello' (gv ___stringlit_1)).

Lemma body_example_call_strcpy: semax_body Vprog Gprog
         f_example_call_strcpy example_call_strcpy_spec.
Proof.
start_function.
(** 这个证明相当直接。首先，弄清应向 forward_call 传入什么 WITH 见证。
 提示：查看 strcpy_spec 前置条件的 SEP 子句，观察 [data_at]
 与 [cstring] 合取项如何与当前断言相匹配。

 其次，调用之后别忘了展开 [cstringn]；这是必须的，
 因为调用之后我们要直接通过下标访问 [_buf] 数组。 *)
(* 在这里填写 *) Admitted.
(** [] *)

(** **** 练习： 4 stars，标准，可选 (body_strcmp) *)
Lemma body_strcmp: semax_body Vprog Gprog f_strcmp strcmp_spec.
(* 在这里填写 *) Admitted.
(** [] *)

(* 2026-12-06 05:50 *)
