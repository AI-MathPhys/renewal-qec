import RenewalQEC.GPairedLower

/-! # G.1. A high precision rational Taylor enclosure for the crossing -/
namespace RenewalQEC.Distance.OneRecord.Numerical
noncomputable section
open Real Finset Interval SuppG
open Narrow (B)
variable {x y a b c d e f v w : ℝ}

def mid (x : ℝ) := ∑ j ∈ range 12, (x/16)^j/(j.factorial:ℝ)
def rem (x : ℝ) := (x/16)^12*((13:ℝ)/(479001600*12))
def upper (x : ℝ) := (mid x + rem x)^16
def lower (x : ℝ) := (mid x - rem x)^16

theorem taylor (h : |x/16| ≤ 1) : B (lower x) (upper x) (exp x) := by
  have he := Real.exp_bound h (by decide : 0 < 12)
  rw [Even.pow_abs (by decide : Even 12)] at he
  have hl : |exp (x/16)-mid x| ≤ rem x := by
    norm_num [Nat.factorial] at he
    unfold mid rem
    linarith only [he]
  have ha : 0 ≤ mid x - rem x := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 12
    rw [Even.pow_abs (by decide : Even 12)] at hs
    have hx : 0 ≤ x/16 + 1 := by linarith [(abs_le.mp h).1]
    have hu : 1 ≤ exp (x/16) * exp 1 := by rw [← exp_add];exact one_le_exp_iff.mpr hx
    have ht := mul_le_mul_of_nonneg_left exp_one_lt_d9.le (exp_pos (x/16)).le
    unfold rem at *
    linarith only [hu,ht,(abs_le.mp hl).2,hs]
  rw [show exp x = exp (x/16)^16 by rw [← exp_nat_mul]; norm_num; ring]
  exact ⟨pow_le_pow_left₀ ha (by linarith [(abs_le.mp hl).1]) _,
    pow_le_pow_left₀ (exp_pos _).le (by linarith [(abs_le.mp hl).2]) _⟩


def tol : ℝ := 0.00000000000005

def Score (a p x : ℝ) := a*exp (x-tol) ≤ p ∧ p ≤ a*exp (x+tol)

theorem score_check {p h : ℝ} (hh : B b c h) (hu : 0 < b) (ha : 0 ≤ a)
    (hx : |(x-tol)/16| ≤ 1) (hy : |(x+tol)/16| ≤ 1)
    (hl : a*upper (x-tol)*c ≤ p) (hr : p ≤ a*lower (x+tol)*b) :
    Score a (p/h) x := by
  have hp := hu.trans_le hh.1
  rw [Score,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (taylor hx).2 ha)
      hp.le).trans ((mul_le_mul_of_nonneg_left hh.2
        (mul_nonneg ha ((exp_pos _).le.trans (taylor hx).2))).trans hl)
  exact hr.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (taylor hy).1 ha)
    hu.le).trans (mul_le_mul_of_nonneg_left hh.1 (by positivity)))

end
end RenewalQEC.Distance.OneRecord.Numerical
