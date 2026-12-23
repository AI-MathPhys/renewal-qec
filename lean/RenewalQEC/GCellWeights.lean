import RenewalQEC.GGridCrossings

/-! # G.4. Endpoint distances and rationalized powered fractions -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
noncomputable section
open Real Finset
variable {a b c d e f x y z u v w : ℝ}

def fraction (l r : ℝ) (j : Bool) := (if j then l else r)/(l+r)
def endpt (x y : ℝ) (j : Bool) := if j then y else x

structure Between (l r x y z : ℝ) : Prop where
  lo : 0 ≤ l
  hi : 0 ≤ r
  pos : 0 < l+r
  mean : ∑ j, fraction l r j*endpt x y j = z

theorem Between.nn (h : Between a b x y z) (j) : 0 ≤ fraction a b j :=
  div_nonneg (by split; exact h.lo; exact h.hi) h.pos.le

theorem Between.unit (h : Between a b x y z) : ∑ j, fraction a b j = 1 := by
  simp only [fraction,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,← add_div]
  exact div_self h.pos.ne'

theorem interpolate (hc : 0 < c) (hx : x ≤ z) (hz : z ≤ y) (hy : x < y) :
    Between (c*(z-x)) (c*(y-z)) x y z := by
  have hp : 0 < c*(z-x)+c*(y-z) := by rw [← mul_add]; exact mul_pos hc (by linarith)
  refine ⟨mul_nonneg hc.le (sub_nonneg.mpr hx),mul_nonneg hc.le (sub_nonneg.mpr hz),hp,?_⟩
  simp only [Fintype.sum_bool,fraction,endpt,if_true,Bool.false_eq_true,if_false]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hp.ne']
  ring

theorem ordinary (hb : 0 < b) (hn : 0 < u)
    (h0 : b*x ≤ a*u) (h1 : a*u ≤ b*y) (h2 : x < y) :
    Between (a*u-b*x) (b*y-a*u) (x/u) (y/u) (a/b) := by
  have hl : x/u ≤ a/b := (div_le_div_iff₀ hn hb).mpr (by linarith)
  have hr : a/b ≤ y/u := (div_le_div_iff₀ hb hn).mpr (by linarith)
  have he := interpolate (mul_pos hb hn) hl hr ((div_lt_div_iff_of_pos_right hn).mpr h2)
  rw [show b*u*(a/b-x/u) = a*u-b*x by field_simp,
    show b*u*(y/u-a/b) = b*y-a*u by field_simp] at he
  exact he

theorem rationalize (hx : 0 < x) (hy : 0 ≤ y) (a : ℝ) :
    a*(x-y)/(√x+√y) = a*(√x-√y) := by
  have hp : 0 < √x+√y := by positivity
  rw [div_eq_iff hp.ne',mul_assoc,mul_comm (√x-√y),← sq_sub_sq,sq_sqrt hx.le,sq_sqrt hy]

theorem powered (ha : 0 < a) (hb : 0 < b) (hn : 0 < u)
    (hx : 0 ≤ x) (h0 : b*x ≤ a*u) (h1 : a*u ≤ b*y) (h2 : x < y) :
    Between ((a*u-b*x)/(√(a/b)*√u+√x)) ((b*y-a*u)/(√(a/b)*√u+√y))
      (√(x/u)) (√(y/u)) (√(a/b)) := by
  have hy := hx.trans h2.le
  have hp := div_pos ha hb
  have hl := sqrt_le_sqrt ((div_le_div_iff₀ hn hb).mpr (show x*b ≤ a*u by linarith))
  have hr := sqrt_le_sqrt ((div_le_div_iff₀ hb hn).mpr (show a*u ≤ y*b by linarith))
  have he := interpolate (mul_pos hb (sqrt_pos.mpr hn)) hl hr
    (sqrt_lt_sqrt (div_nonneg hx hn.le) ((div_lt_div_iff_of_pos_right hn).mpr h2))
  have hf (z : ℝ) (hz : 0 ≤ z) :
      (a*u-b*z)/(√(a/b)*√u+√z) = b*√u*(√(a/b)-√(z/u)) := by
    rw [← sqrt_mul hp.le,show a*u-b*z = b*(a/b*u-z) by field_simp,
      rationalize (mul_pos hp hn) hz,sqrt_mul hp.le,sqrt_div hz]
    have := sqrt_pos.mpr hn
    field_simp
  rw [hf x hx,show (b*y-a*u)/(√(a/b)*√u+√y) = b*√u*(√(y/u)-√(a/b)) by
    rw [← neg_sub,neg_div,hf y hy]; ring]
  exact he

end
end RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
