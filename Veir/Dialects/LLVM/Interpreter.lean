module

public import Veir.Interpreter.RuntimeValue
public import Veir.Interpreter.Memory
public import Veir.Interpreter.VariableState
public import Veir.Interpreter.CTree
public import Veir.DataLayout.RISCV64
public import Veir.Dialects.LLVM.OpInfo

public section

open CTree
open Veir.Data
/-!
  # CTree-based LLVM Interpreter

  This file contains relevant effects and
  a simple CTree interpreter for a subset of LLVM operations.
-/

namespace Veir

/--
Whether a NaN result of `opType` has a nondeterministic sign and payload
(LangRef, "Behavior of Floating-Point NaN values"). Bitwise operations such as
`fneg`, `fabs`, `bitcast`, `select`, `load` and `store` preserve NaN bits instead.
-/
def Llvm.producesNondetNaN : Veir.Llvm → Bool
  | .fadd | .fsub | .fmul | .intr__fmuladd | .fpext => true
  | _ => false

/--
Replace a NaN float by an arbitrary quiet NaN; leave other values unchanged.
This over-approximates LangRef, which also permits some target-specific NaNs:
it assumes every such NaN is quiet.
-/
def Llvm.chooseNaN {EIn : Type} {E : EIn → Type} (v : RuntimeValue) :
    CTree E FreezeC RuntimeValue :=
  match v with
  | .float ty x =>
    if LLVM.Float.isNaN x then do
      let (bits : FreezeC (.mk ty.format.mantissa)) ←
        CTree.choose (FreezeCIn.mk ty.format.mantissa)
      return .float ty (LLVM.Float.quietNaNOfBits ty.format bits)
    else
      return v
  | _ => return v

/--
Interprets an LLVM operation using CTrees.
Fallback to the `Interp` based interpreter for operations that do not rely on non-determinism.
-/
def Llvm.interpretOpCTree {EIn : Type} {E : EIn → Type}
    [CallE -< E] [ErrorE -< E] [UBE -< E] (opType : Veir.Llvm) (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (blockOperands : Array BlockPtr)
    (mem : MemoryState) (layout : DataLayout := .riscv64)
    : CTree E FreezeC (((Array RuntimeValue) × MemoryState × Option ControlFlowAction)) :=
  match opType with
  | .freeze => do
    let [val] := operands.toList | fail
    match val with
    | .int w val =>
        if let .val _ := val then
          return (#[.int w val], mem, none)
        else
          let (bv : FreezeC (.mk w)) ← CTree.choose (FreezeCIn.mk w)
          return (#[.int w (LLVM.Int.val bv)], mem, none)
    | .byte w val =>
        let bv : FreezeC (.mk w) ← CTree.choose (FreezeCIn.mk w)
        return (#[.byte w (.fromBitVec (val.fillPoison bv))], mem, none)
    | .addr .poison =>
        let address : FreezeC (.mk 64) ← CTree.choose (FreezeCIn.mk 64)
        return (#[.addr (.val ⟨UInt64.ofBitVec address⟩)], mem, none)
    | .addr (.val p) => return (#[.addr (.val p)], mem, none)
    | _ => fail
  | .call => interpretCall Llvm.callInterface properties operands mem
  | .intr__fmuladd => do
    -- LangRef lets `llvm.fmuladd` either fuse or round the product separately.
    if !Llvm.noFastMath properties.attr then fail
    let some ⟨ty, a, b, c⟩ := Llvm.floatOperands3 operands | fail
    let (fused : FreezeC (.mk 1)) ← CTree.choose (FreezeCIn.mk 1)
    let r := if fused = 1#1 then LLVM.Float.fmaFused a b c else LLVM.Float.fmaUnfused a b c
    return (#[← Llvm.chooseNaN (.float ty r)], mem, none)
  | other => do
    let (results, mem, cf) ←
      monadLift (Llvm.interpretOp' other properties resultTypes operands blockOperands mem layout)
    if Llvm.producesNondetNaN other then
      return (← results.mapM Llvm.chooseNaN, mem, cf)
    return (results, mem, cf)

end Veir
