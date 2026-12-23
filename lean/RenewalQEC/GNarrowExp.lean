import RenewalQEC.GNarrowBox
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # G.2. Exact rational enclosures for logarithms and exponentials -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

def mid (x : ℝ) := ∑ j ∈ range 8, (x/32)^j/(j.factorial:ℝ)
def rem (x : ℝ) := (x/32)^8*((9:ℝ)/(40320*8))
def upper (x : ℝ) := (mid x + rem x)^32
def lower (x : ℝ) := (mid x - rem x)^32

theorem taylor (h : |x/32| ≤ 1) : B (lower x) (upper x) (exp x) := by
  have he := Real.exp_bound h (by decide : 0 < 8)
  rw [Even.pow_abs (by decide : Even 8)] at he
  have hl : |exp (x/32)-mid x| ≤ rem x := by
    norm_num [Nat.factorial] at he
    unfold mid rem
    linarith only [he]
  have ha : 0 ≤ mid x - rem x := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 8
    rw [Even.pow_abs (by decide : Even 8)] at hs
    have hx : 0 ≤ x/32 + 1 := by linarith [(abs_le.mp h).1]
    have hu : 1 ≤ exp (x/32) * exp 1 := by rw [← exp_add];exact one_le_exp_iff.mpr hx
    have ht := mul_le_mul_of_nonneg_left exp_one_lt_d9.le (exp_pos (x/32)).le
    unfold rem at *
    linarith only [hu,ht,(abs_le.mp hl).2,hs]
  rw [show exp x = exp (x/32)^32 by rw [← exp_nat_mul]; norm_num; ring]
  exact ⟨pow_le_pow_left₀ ha (by linarith [(abs_le.mp hl).1]) _,
    pow_le_pow_left₀ (exp_pos _).le (by linarith [(abs_le.mp hl).2]) _⟩

theorem B.exp (hx : B a b x) (ha : |a/32| ≤ 1) (hb : |b/32| ≤ 1)
    (hl : c ≤ lower a) (hu : upper b ≤ d) : B c d (Real.exp x) :=
  ⟨hl.trans ((taylor ha).1.trans (exp_le_exp.mpr hx.1)),
    (exp_le_exp.mpr hx.2).trans ((taylor hb).2.trans hu)⟩

theorem B.log (hx : B a b x) (hc : |c/32| ≤ 1) (hd : |d/32| ≤ 1)
    (hl : upper c ≤ a) (hu : b ≤ lower d) : B c d (Real.log x) := by
  have he := (taylor hc).2.trans (hl.trans hx.1)
  have hp := (exp_pos _).trans_le he
  exact ⟨(le_log_iff_exp_le hp).mpr he,
    (log_le_iff_le_exp hp).mpr (hx.2.trans (hu.trans (taylor hd).1))⟩

end
end RenewalQEC.Distance.Narrow
