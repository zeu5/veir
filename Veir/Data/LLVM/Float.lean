module

public import Veir.Data.Float.Basic
public import Veir.Data.FP.PackedFloat
public import Veir.Data.LLVM.Int.Basic
public import Veir.Data.LLVM.FloatPred

/-!
# LLVM floating-point operations

Semantics of LLVM floating-point instructions in the default floating-point
environment (round to nearest even, no exceptions observed), following LLVM
LangRef, "Floating-Point Semantics" and "Behavior of Floating-Point NaN values".

Values are computed with `Veir.Data.FP.PackedFloat`, which rounds the exact
result once.

## NaN results

LangRef makes the bit pattern of a NaN produced by an arithmetic operation a
nondeterministic choice. These deterministic functions return
`canonicalNaN` instead and report through `producesNaN` that a choice is due;
the CTree interpreter replaces such results with an arbitrary quiet NaN.
Operations that LangRef defines bitwise (`fneg`, `fabs`, `bitcast`, `select`,
`load`, `store`) preserve the NaN bits and never introduce a choice.

## Scope

Only IEEE-754 interchange formats (`FloatFormat.isIEEE`) are supported.
`fdiv` and `frem` are not modeled.
-/

namespace Veir.Data.LLVM.Float

open Veir.Data.Float (FloatFormat FloatValue)
open Veir.Data.FP (PackedFloat RoundingMode EDyadic)

public section

/-- Whether `format` is an IEEE-754 interchange format that `PackedFloat` models exactly. -/
@[expose]
def isIEEE (format : FloatFormat) : Bool :=
  format.hasInf && format.hasNaN && format.hasNegZero && !format.explicitLeadingBit &&
    2 ≤ format.exponent && 1 ≤ format.mantissa &&
    format.bias = 2 ^ (format.exponent - 1) - 1

/-- Decode a value into its sign, biased exponent and trailing significand. -/
@[expose]
def toPacked {format : FloatFormat} (v : FloatValue format) :
    PackedFloat format.exponent format.mantissa :=
  PackedFloat.ofBits v.toBits

/-- Encode a `PackedFloat` as a value of `format`. -/
@[expose]
def ofPacked {format : FloatFormat} (p : PackedFloat format.exponent format.mantissa) :
    FloatValue format :=
  .ofBits p.toBits

/-- Whether `v` encodes a NaN. -/
@[expose]
def isNaN {format : FloatFormat} (v : FloatValue format) : Bool :=
  (toPacked v).isNaN

/--
The NaN returned in place of a nondeterministic NaN result: positive sign,
quiet bit set, zero payload. It is one of the NaNs LangRef permits for every
operation.
-/
@[expose]
def canonicalNaN (format : FloatFormat) : FloatValue format :=
  ofPacked { sign := false, ex := BitVec.allOnes _,
             sig := BitVec.ofNat _ (2 ^ (format.mantissa - 1)) }

/--
A quiet NaN with the given sign and payload. `bits` supplies the sign (bit
`mantissa - 1`) and the payload below the quiet bit (bits `mantissa - 2 .. 0`).
-/
@[expose]
def quietNaNOfBits (format : FloatFormat) (bits : BitVec format.mantissa) : FloatValue format :=
  let quiet : Nat := 2 ^ (format.mantissa - 1)
  ofPacked { sign := bits.getMsbD 0, ex := BitVec.allOnes _,
             sig := BitVec.ofNat _ (quiet ||| (bits.toNat % quiet)) }

/-- Replace any NaN produced by `PackedFloat` arithmetic with `canonicalNaN`. -/
@[expose]
def canonicalize {format : FloatFormat} (p : PackedFloat format.exponent format.mantissa) :
    FloatValue format :=
  if p.isNaN then canonicalNaN format else ofPacked p

@[expose]
def fadd {format : FloatFormat} (a b : FloatValue format) : FloatValue format :=
  canonicalize (PackedFloat.add .RNE (toPacked a) (toPacked b))

@[expose]
def fsub {format : FloatFormat} (a b : FloatValue format) : FloatValue format :=
  canonicalize (PackedFloat.sub .RNE (toPacked a) (toPacked b))

@[expose]
def fmul {format : FloatFormat} (a b : FloatValue format) : FloatValue format :=
  canonicalize (PackedFloat.mul .RNE (toPacked a) (toPacked b))

/-- `a * b + c` rounded once. -/
@[expose]
def fmaFused {format : FloatFormat} (a b c : FloatValue format) : FloatValue format :=
  canonicalize (PackedFloat.fma .RNE (toPacked a) (toPacked b) (toPacked c))

/-- `llvm.fmuladd` when the backend does not fuse: `(a * b) + c`, rounded twice. -/
@[expose]
def fmaUnfused {format : FloatFormat} (a b c : FloatValue format) : FloatValue format :=
  fadd (fmul a b) c

/-- `fneg`: flip the sign bit. Bitwise, so NaN bits are preserved. -/
@[expose]
def fneg {format : FloatFormat} (a : FloatValue format) : FloatValue format :=
  let p := toPacked a
  ofPacked { p with sign := !p.sign }

/-- `llvm.fabs`: clear the sign bit. Bitwise, so NaN bits are preserved. -/
@[expose]
def fabs {format : FloatFormat} (a : FloatValue format) : FloatValue format :=
  let p := toPacked a
  ofPacked { p with sign := false }

/-- Order of two non-NaN values; `±0` compare equal. -/
@[expose]
def cmpNonNaN : EDyadic → EDyadic → Ordering
  | .infinity sa, .infinity sb => if sa = sb then .eq else if sa then .lt else .gt
  | .infinity sa, _ => if sa then .lt else .gt
  | _, .infinity sb => if sb then .gt else .lt
  | a, b =>
    let x := toRat a
    let y := toRat b
    if x < y then .lt else if x = y then .eq else .gt
where
  toRat : EDyadic → Rat
    | .nonzeroFinite d _ => d.toRat
    | _ => 0

/-- `fcmp pred a b` as an `i1`. -/
@[expose]
def fcmp {format : FloatFormat} (pred : FloatPred) (a b : FloatValue format) : BitVec 1 :=
  let unordered := isNaN a || isNaN b
  let ord := cmpNonNaN (toPacked a).toEDyadic (toPacked b).toEDyadic
  let r : Bool := match pred with
    | ._false => false
    | ._true => true
    | .ord => !unordered
    | .uno => unordered
    | .oeq => !unordered && ord == .eq
    | .ogt => !unordered && ord == .gt
    | .oge => !unordered && ord != .lt
    | .olt => !unordered && ord == .lt
    | .ole => !unordered && ord != .gt
    | .one => !unordered && ord != .eq
    | .ueq => unordered || ord == .eq
    | .ugt => unordered || ord == .gt
    | .uge => unordered || ord != .lt
    | .ult => unordered || ord == .lt
    | .ule => unordered || ord != .gt
    | .une => unordered || ord != .eq
  BitVec.ofBool r

/-- Round the exact integer `i` into `format` (`sitofp` / `uitofp`). -/
@[expose]
def ofInt (format : FloatFormat) (i : _root_.Int) : FloatValue format :=
  ofPacked (EDyadic.pack _ _
    (EDyadic.roundExact .RNE format.exponent format.mantissa false (Dyadic.ofIntWithPrec i 0)))

@[expose]
def sitofp {w : Nat} (format : FloatFormat) : LLVM.Int w → Option (FloatValue format)
  | .val x => some (ofInt format x.toInt)
  | .poison => none

@[expose]
def uitofp {w : Nat} (format : FloatFormat) : LLVM.Int w → Option (FloatValue format)
  | .val x => some (ofInt format x.toNat)
  | .poison => none

/-- The value of a finite `v` truncated toward zero, or `none` for NaN and infinities. -/
@[expose]
def truncToInt {format : FloatFormat} (v : FloatValue format) : Option _root_.Int :=
  match (toPacked v).toEDyadic with
  | .zero _ => some 0
  | .nonzeroFinite (.ofOdd n k _) _ =>
      if k ≤ 0 then some (n * 2 ^ (-k).toNat) else some (n.tdiv (2 ^ k.toNat))
  | _ => none

/-- `fptosi`: poison when the truncated value is not representable in `w` bits. -/
@[expose]
def fptosi {format : FloatFormat} (w : Nat) (v : FloatValue format) : LLVM.Int w :=
  match truncToInt v with
  | some t => if -(2 ^ (w - 1) : _root_.Int) ≤ t ∧ t < 2 ^ (w - 1) then .val (BitVec.ofInt w t) else .poison
  | none => .poison

/-- `fptoui`: poison when the truncated value is not representable in `w` bits. -/
@[expose]
def fptoui {format : FloatFormat} (w : Nat) (v : FloatValue format) : LLVM.Int w :=
  match truncToInt v with
  | some t => if 0 ≤ t ∧ t < 2 ^ w then .val (BitVec.ofInt w t) else .poison
  | none => .poison

/-- `fpext`: exact conversion to a format at least as wide; NaN results are canonical. -/
@[expose]
def fpext {format : FloatFormat} (target : FloatFormat) (v : FloatValue format) :
    FloatValue target :=
  canonicalize (PackedFloat.round .RNE target.exponent target.mantissa (toPacked v))

end

end Veir.Data.LLVM.Float
