import RenewalQEC.GLogErrors

/-! # G.4. Roundoff budget for positive row sums under the stated operation model -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
noncomputable section
open Real Finset
variable {a b c d e f x y z u v w : ℝ}


def unit : ℝ := 1/2^51

theorem unit_pos : 0 < unit := by unfold unit; positivity

structure Rounded where
  op : ℝ → ℝ
  round : ∀ {x}, 0 ≤ x → Within unit (op x) x

variable (R : Rounded)

def accum (R : Rounded) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => R.op (accum R a n+a n)

theorem sum_error (A B : ℕ → ℝ) (he : 0 ≤ e) (n : ℕ)
    (h : ∀ i < n, Within e (A i) (B i)) :
    Within (e+n*unit) (accum R A n) (∑ i ∈ range n, B i) := by
  induction n with
  | zero =>
    rw [accum,sum_range_zero]
    exact (Within.exact le_rfl).widen (by simpa)
  | succ n ih =>
    have hu := unit_pos
    have ha := ih fun i hi => h i (by omega)
    have hb := (h n (by omega)).widen (show e ≤ e+n*unit from le_add_of_nonneg_right (by positivity))
    have hc := ha.add hb
    rw [accum,sum_range_succ]
    exact ((R.round hc.left).trans hc).widen (by push_cast; linarith)

theorem row_error (A B Z : ℕ → ℝ) {n : ℕ} (hn : n ≤ 128)
    (h : ∀ i < n, Within (600*unit) (A i) (B i))
    (hz : ∀ i < n, 0 ≤ Z i) (hd : 0 < d) :
    Within (730*unit) (R.op (accum R (fun i => R.op (A i*Z i)) n / d))
      ((∑ i ∈ range n, B i*Z i)/d) := by
  have hu := unit_pos
  have hh (i) (hi : i < n) : Within (601*unit) (R.op (A i*Z i)) (B i*Z i) := by
    have ht := (h i hi).mul (Within.exact (hz i hi))
    exact ((R.round ht.left).trans ht).widen (by linarith)
  have ht := sum_error R _ (fun i => B i*Z i) (by positivity : 0 ≤ 601*unit) n hh
  have hx := ht.div (Within.exact hd.le) hd
  have hl : (n:ℝ) ≤ 128 := by exact_mod_cast hn
  exact ((R.round hx.left).trans hx).widen
    (by linarith [mul_le_mul_of_nonneg_right hl hu.le])

theorem padded (h : Within (1000*unit) x y) :
    x*(1-0.000000001) ≤ y ∧ y ≤ x*(1+0.000000001) := by
  have h0 := h.left
  have hu : exp (1000*unit) ≤ 1+0.000000001 := by
    have hl := add_one_le_exp (-(1000*unit))
    rw [exp_neg,inv_eq_one_div,le_div_iff₀ (exp_pos _)] at hl
    unfold unit at *
    linarith [exp_pos (1000*((1:ℝ)/2^51))]
  refine ⟨?_,h.lower.trans (mul_le_mul_of_nonneg_left hu h0)⟩
  have hx := h.upper.trans (mul_le_mul_of_nonneg_left hu h.right)
  linarith [h.right]

theorem log_budget : 730*unit < 1000*unit ∧ 1000*unit < 0.00000000001 := by
  norm_num [unit]

end
end RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
