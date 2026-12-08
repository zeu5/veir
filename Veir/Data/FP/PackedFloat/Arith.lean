module

public import Veir.Data.FP.PackedFloat.ToEDyadic
public import Veir.Data.FP.EDyadic.Pack
public import Veir.Data.FP.EDyadic.Round

/-!
# IEEE-754 arithmetic on `PackedFloat`

Correctly rounded addition, subtraction and multiplication, defined as
"compute the exact result, then round once" (IEEE 754-2019, Section 4.3).
Operands are converted to their exact `EDyadic` values, combined exactly,
and the result is rounded with `Dyadic.round` and re-packed.

NaN results are returned as `EDyadic.nan`, which `EDyadic.pack` encodes as
`PackedFloat.mkNaN`. IEEE-754 does not fix the NaN bit pattern, and neither
do these functions: callers that need a specific NaN encoding (LLVM
nondeterminism, x86 QNaN indefinite) must handle the `.nan` case themselves.
-/

namespace Veir.Data.FP

public section

namespace EDyadic

/--
Round an exact nonzero dyadic result, or produce `zero zeroSign` when the exact
result is zero. `zeroSign` follows IEEE 754-2019, Section 6.3.
-/
def roundExact (mode : RoundingMode) (e s : Nat) (zeroSign : Bool) : Dyadic → EDyadic
  | .zero => .zero zeroSign
  | .ofOdd n k hn => Dyadic.round mode (.ofOdd n k hn) e s Dyadic.of_ne_zero

/-- Sign of an exact zero sum of operands with different signs (IEEE 754-2019, Section 6.3). -/
def exactZeroSumSign (mode : RoundingMode) : Bool :=
  mode = .RTN

/-- Correctly rounded `a + b` in format `(e, s)`. -/
def add (mode : RoundingMode) (e s : Nat) : EDyadic → EDyadic → EDyadic
  | .nan, _ | _, .nan => .nan
  | .infinity sa, .infinity sb => if sa = sb then .infinity sa else .nan
  | .infinity sa, _ => .infinity sa
  | _, .infinity sb => .infinity sb
  | .zero sa, .zero sb => .zero (if sa = sb then sa else exactZeroSumSign mode)
  | .zero _, .nonzeroFinite b hb => Dyadic.round mode b e s hb
  | .nonzeroFinite a ha, .zero _ => Dyadic.round mode a e s ha
  | .nonzeroFinite a _, .nonzeroFinite b _ => roundExact mode e s (exactZeroSumSign mode) (a + b)

/-- Correctly rounded `a * b` in format `(e, s)`. -/
def mul (mode : RoundingMode) (e s : Nat) : EDyadic → EDyadic → EDyadic
  | .nan, _ | _, .nan => .nan
  | .infinity _, .zero _ | .zero _, .infinity _ => .nan
  | .infinity sa, .infinity sb => .infinity (sa != sb)
  | .infinity sa, .nonzeroFinite b _ => .infinity (sa != decide (b < 0))
  | .nonzeroFinite a _, .infinity sb => .infinity (decide (a < 0) != sb)
  | .zero sa, .zero sb => .zero (sa != sb)
  | .zero sa, .nonzeroFinite b _ => .zero (sa != decide (b < 0))
  | .nonzeroFinite a _, .zero sb => .zero (decide (a < 0) != sb)
  -- The product of two nonzero dyadics is nonzero, so the zero sign is unused.
  | .nonzeroFinite a _, .nonzeroFinite b _ => roundExact mode e s false (a * b)

/-- Exact (unrounded) `a * b`; used by `fma`. -/
def mulExact : EDyadic → EDyadic → EDyadic
  | .nan, _ | _, .nan => .nan
  | .infinity _, .zero _ | .zero _, .infinity _ => .nan
  | .infinity sa, .infinity sb => .infinity (sa != sb)
  | .infinity sa, .nonzeroFinite b _ => .infinity (sa != decide (b < 0))
  | .nonzeroFinite a _, .infinity sb => .infinity (decide (a < 0) != sb)
  | .zero sa, .zero sb => .zero (sa != sb)
  | .zero sa, .nonzeroFinite b _ => .zero (sa != decide (b < 0))
  | .nonzeroFinite a _, .zero sb => .zero (decide (a < 0) != sb)
  | .nonzeroFinite a _, .nonzeroFinite b _ => ofDyadic false (a * b)

/--
Correctly rounded fused `a * b + c` (IEEE 754-2019, Section 5.4.1): the exact
product is added to `c` and the sum is rounded once.
-/
def fma (mode : RoundingMode) (e s : Nat) (a b c : EDyadic) : EDyadic :=
  add mode e s (mulExact a b) c

end EDyadic

namespace PackedFloat

/-- Correctly rounded IEEE-754 `addition`. -/
def add {e s : Nat} (mode : RoundingMode) (a b : PackedFloat e s) : PackedFloat e s :=
  EDyadic.pack e s (EDyadic.add mode e s a.toEDyadic b.toEDyadic)

/-- Correctly rounded IEEE-754 `subtraction`: `a + (-b)`. -/
def sub {e s : Nat} (mode : RoundingMode) (a b : PackedFloat e s) : PackedFloat e s :=
  EDyadic.pack e s (EDyadic.add mode e s a.toEDyadic (-b.toEDyadic))

/-- Correctly rounded IEEE-754 `multiplication`. -/
def mul {e s : Nat} (mode : RoundingMode) (a b : PackedFloat e s) : PackedFloat e s :=
  EDyadic.pack e s (EDyadic.mul mode e s a.toEDyadic b.toEDyadic)

/-- Correctly rounded IEEE-754 fused multiply-add `a * b + c`. -/
def fma {e s : Nat} (mode : RoundingMode) (a b c : PackedFloat e s) : PackedFloat e s :=
  EDyadic.pack e s (EDyadic.fma mode e s a.toEDyadic b.toEDyadic c.toEDyadic)

/-- True when `pf` encodes a NaN (all-ones exponent, nonzero significand). -/
def isNaN {e s : Nat} (pf : PackedFloat e s) : Bool :=
  pf.ex = BitVec.allOnes e && pf.sig != 0#s

/-- Encode as the IEEE-754 interchange bit pattern `sign ++ ex ++ sig`. -/
def toBits {e s : Nat} (pf : PackedFloat e s) : BitVec (1 + e + s) :=
  (BitVec.ofBool pf.sign ++ pf.ex) ++ pf.sig

/-- Decode an IEEE-754 interchange bit pattern `sign ++ ex ++ sig`. -/
def ofBits {e s : Nat} (bits : BitVec (1 + e + s)) : PackedFloat e s :=
  { sign := bits.getMsbD 0
    ex := bits.extractLsb' s e
    sig := bits.extractLsb' 0 s }

end PackedFloat

end

end Veir.Data.FP
