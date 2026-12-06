(** * Spec_triang: Triang 模块的 VSU 规约 *)

(** 现在我们来编写 [triang2] 模块的 ASI（抽象规约接口）。 *)

(* ----------------------------------------------------------------- *)
(** *** triang2.h

#include <stddef.h>
int triang (int n);

这个头文件表明 [triang] 模块只导出一个函数：
它计算输入的【三角数|Triangular Number】，即 1+2+...+n。
*)

(* ----------------------------------------------------------------- *)
(** *** triang2.c

#include <stddef.h>
#include "stdlib.h"
#include "stack2.h"
#include "triang2.h"

void push_increasing (struct stack *st, int n) {
  int i=0;
  while (i<n) { i++; push(st,i); }
}

int pop_and_add (struct stack *st, int n) {
  int i=0;
  int t, s=0;
  while (i<n) { t=pop(st); s += t; i++; }
  return s;
}

int triang(int n) {
  struct stack *st;
  int i,t,s;
  st = newstack();
  push_increasing(st, n);
  s = pop_and_add(st, n);
  return s;
}

在文件 [triang2.c] 中，函数 [push_increasing] 和 [pop_and_add] 与
[Verif_stack] 中的完全相同。它们是模块的【内部】函数，不对外导出。
在典型的 C 程序中，通常会把这些函数声明为 _static_ 以限制可见性。
但这里我们不这样做，原因有二：
 - 我们将使用 VSU 的规约机制，在证明中强制保证局部性；
 - [triang] 模块也可能由多个 .c 文件构成，
   其中不同的 .c 文件相互引用「内部」函数。
   在这种情况下，C 的 _static_ 不起作用，
   但我们的 VSU 仍能规约这种模块结构。
*)

(* ################################################################# *)
(** * 来验证吧！ *)

Require Import VST.floyd.proofauto.
Require Import VC.triang2.
Require Import VC.Spec_stdlib.
Require Import VC.Spec_stack.

(* ================================================================= *)
(** ** 抽象谓词声明（APD） *)

(** 本模块的外部接口不使用任何抽象数据类型。
  [int triang (int n)] 中用到的唯一类型是 [int]。
  因此本模块根本不需要任何 APD。

  反过来，若模块的 API 用到多个抽象数据类型，
  则它可能有多个 APD。
  APD 与 ASI 之间不存在一一对应关系。 *)

(* ================================================================= *)
(** ** 抽象规约接口（ASI） *)

(** 与通常一样，我们用 Section 引入 APD 参数。 *)

Section TriangASI.

(** 我们需要提及 MallocFreeAPD，因为 [triang] 函数
  在前置与后置条件中使用了 [mem_mgr]。 *)
Variable M: MallocFreeAPD.

(** 尽管本模块的【实现】使用了 StackAPD，
  但这纯属内部使用，无需在外部接口规约中提及。 *)

(** **** 练习： 2 stars，标准 (triang_spec)

    调整这个函数规约，直到它能恰当地规约 triang 函数。
   建议：前置条件的 PROP 子句可以合理地把输入大小
   限制在最大整数的平方根左右，以免三角数溢出。 *)
Definition triang_spec : ident * funspec :=
 DECLARE _triang
 WITH gv: globals (*... 更多 WITH 变量 ...*)
(* 在这里填写 *)
 PRE [
(* 在这里填写 *)
       ]
    PROP (
(* 在这里填写 *)
     )
    PARAMS(
(* 在这里填写 *)
     )
    GLOBALS(gv)
    SEP (mem_mgr M gv)
 POST [ tint ]
    (* 建议：这个后置条件不需要 EX，但若有需要也可添加。 *)
    PROP (
(* 在这里填写 *)
    )
    RETURN (
(* 在这里填写 *)
    )
    SEP (mem_mgr M gv).

(** 若没写对，你会在证明 [VSU_triang]（验证 [triang.c]）
  或 [VSU_main]（验证客户端）时发现。
  届时回到此处调整函数规约即可。 *)

(** [] *)

(** 函数 [push_increasing] 和 [pop_and_add] 不会从模块中导出，
  仅供 [triang] 内部使用，因此它们的函数规约无需在此提及。 *)

(* ----------------------------------------------------------------- *)
(** *** 完成 Triang ASI *)

(** 现在，「Triang 抽象规约接口」只是所导出函数规约的列表。 *)

Definition TriangASI : funspecs := [  triang_spec ].

End TriangASI.

(** 还要记住，TriangASI 由该 Section 中的 Variable 参数化： *)
Check TriangASI.  (*   : MallocFreeAPD -> funspecs *)

(* ================================================================= *)
(** ** 下一章：[Spec_stdlib] *)

(* 2026-12-06 05:50 *)
