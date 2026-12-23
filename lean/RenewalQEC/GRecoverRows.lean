import RenewalQEC.GColumnChannel
import Mathlib.Algebra.Ring.BooleanRing

/-! # G.5. Recovering every row parity from the oriented record -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def rows (o : Out m) : Axis m → ℝ :=
  Fin.induction (paritySign o.2)
    (fun i a => a * ∏ k, paritySign (o.1 (i,k) none))

theorem rows_exact (s : Trial m) (i : Axis m) : rows (outcome s) i = rowSign s i := by
  induction i using Fin.induction with
  | zero => exact label_exact s
  | succ j ih =>
    unfold rows at *
    rw [Fin.induction_succ,ih]
    simp only [observed_exact,checkSign,prod_mul_distrib,pieces]
    rw [← mul_assoc,← sq,row_unit,one_mul]

abbrev Rem (m : ℕ) := Gate m → Bool

def rest (o : Out m) : Rem m :=
  fun g => if bucket g.1 (center m) = g.2 then false else o.1 g none

def extract (o : Out m) : Obs m :=
  (fun i => encode (rows o i),fun i a => o.1 (contact i) (some a))

theorem extract_row (s : Trial m) (i : Axis m) :
    paritySign ((extract (outcome s)).1 i) = rowSign s i := by
  simp only [extract,rows_exact,decode (row_unit s i)]

def empty (m : ℕ) : Obs m := (fun _ => false,fun _ _ => false)
def core (z : Ext m) (x : Obs m) := base (shifted z.2 x) z.1
def delta (z : Ext m) := extract (view z (empty m))
def fixed (z : Ext m) := rest (view z (empty m))

theorem core_center (z : Ext m) (x : Obs m) (i : Axis m) :
    lastBits (core z x) (i,center m) = (x.1 i ^^ z.2 i) := by
  simp only [lastBits,core,base,mid_site,shifted]

theorem core_else (z : Ext m) (x : Obs m) (i j : Axis m) (h : j ≠ center m) :
    (core z x).1 (i,j) = (core z (empty m)).1 (i,j) := by
  simp only [core,base,other_site _ _ _ (i,j) h]

theorem row_shift (z : Ext m) (x : Obs m) (i : Axis m) :
    rowSign (core z x) i = paritySign (x.1 i)*rowSign (core z (empty m)) i := by
  have he (j : Axis m) : paritySign (lastBits (core z x) (i,j)) =
      (if j = center m then paritySign (x.1 i) else 1)*paritySign (lastBits (core z (empty m)) (i,j)) := by
    by_cases hj : j = center m
    · subst j; simp only [core_center,ite_true,empty,Bool.false_xor,paritySign_xor]
    simp only [lastBits,core_else z x i j hj,if_neg hj,one_mul]
  simp only [rowSign,he,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]

theorem shift_rows (z : Ext m) (x : Obs m) (i : Axis m) :
    (extract (view z x)).1 i = (x + delta z).1 i := by
  apply sign_inj
  change paritySign ((extract (outcome (core z x))).1 i) =
    paritySign (x.1 i ^^ (extract (outcome (core z (empty m)))).1 i)
  rw [extract_row,paritySign_xor,extract_row,row_shift]

end
end RenewalQEC.Distance.Surface.Square.Column
