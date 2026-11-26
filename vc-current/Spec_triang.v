(** * Spec_triang: Triang 模块的 VSU 规约 *)

(** 现在我们来写出 [triang2] 模块的
  ASI（抽象规约接口）。 *)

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

在文件 [triang2.c] 中，函数 [push_increasing] 与
[pop_and_add] 与 [Verif_stack] 中的完全相同。
它们是模块的【内部】函数，不导出。
在典型的 C 程序中，通常会把这些函数声明为 _static_
以限制可见性。但这里我们不这样做，原因有二：
 - 我们将使用 VSU 的规约设施在证明中强制局部性；
 - [triang] 模块也可能由多个 .c 文件构成，
   其中不同的 .c 文件相互引用「内部」函数。
   这种情况下 C 的 _static_ 不起作用，
   但 VSU 仍能规约该模块结构。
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

  反过来，API 用到多个抽象数据类型的模块，
  可能有多个 APD。
  APD 与 ASI 之间没有一一对应关系。 *)

(* ================================================================= *)
(** ** 抽象规约接口（ASI） *)

(** 与通常一样，我们用一个 Section 引入 APD 参数 *)

Section TriangASI.

(** 我们需要提到 MallocFreeAPD，
  因为 [triang] 函数在其前置与后置条件中
  使用了 [mem_mgr]。 *)
Variable M: MallocFreeAPD.

(** 尽管本模块的【实现】使用了 StackAPD，
  那种使用完全是内部的，
  不必在外层接口规约中提及。 *)

(** **** Exercise: 2 stars, standard (triang_spec)

    调整这个函数规约，直到它恰当地规约 triang 函数。
   建议：前置条件的 PROP 子句可以
   把输入大小限制在最大整数的平方根左右，
   这样三角数就不会溢出。 *)
Definition triang_spec : ident * funspec :=
 DECLARE _triang
 WITH gv: globals (*... more WITH variables... *)
(* FILL IN HERE *)
 PRE [
(* FILL IN HERE *)
       ]
    PROP (
(* FILL IN HERE *)
     )
    PARAMS(
(* FILL IN HERE *)
     )
    GLOBALS(gv)
    SEP (mem_mgr M gv)
 POST [ tint ]
    (* 建议：这个后置条件不需要 EX，但如果你想加也可以。 *)
    PROP (
(* FILL IN HERE *)
    )
    RETURN (
(* FILL IN HERE *)
    )
    SEP (mem_mgr M gv).

(** 如果没写对，你会在证明 [VSU_triang]
  （[triang.c] 的验证）或 [VSU_main]
  （客户端的验证）时发现。到那时，
  回到这里调整函数规约即可。 *)

(** [] *)

(** 函数 [push_increasing] 与 [pop_and_add]
  不从模块导出，仅供 [triang] 内部使用。
  因此它们的函数规约无需在此提及。 *)

(* ----------------------------------------------------------------- *)
(** *** 完成 Triang ASI *)

(** 现在「Triang 抽象规约接口」
    只是导出函数规约的列表 *)

Definition TriangASI : funspecs := [  triang_spec ].

End TriangASI.

(** 还要记住，TriangASI 被 Section 的 Variable 参数化： *)
Check TriangASI.  (*   : MallocFreeAPD -> funspecs *)

(* ================================================================= *)
(** ** 下一章：[Spec_stdlib] *)

(* 2026-11-26 15:15 *)
