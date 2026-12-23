import RenewalQEC.GGridCrossings

/-! # G.4. Multiplicative error calculus for positive computations including exact zeros -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
noncomputable section
open Real Finset
variable {a b c d e f x y z u v w : ℝ}


structure Within (e x y : ℝ) : Prop where
  left : 0 ≤ x
  right : 0 ≤ y
  upper : x ≤ y*exp e
  lower : y ≤ x*exp e

theorem Within.exact (hx : 0 ≤ x) : Within 0 x x :=
  ⟨hx,hx,by simp,by simp⟩

theorem Within.positive (h : Within e x y) (hy : 0 < y) : 0 < x := by
  by_contra! he
  exact (not_lt_of_ge (h.lower.trans (mul_nonpos_of_nonpos_of_nonneg he (exp_pos _).le))) hy

theorem Within.zero (h : Within e x y) : x = 0 ↔ y = 0 := by
  have ha := h.left
  have hb := h.right
  constructor
  · intro he; have := h.lower; rw [he,zero_mul] at this; exact le_antisymm this hb
  · intro he; have := h.upper; rw [he,zero_mul] at this; exact le_antisymm this ha

theorem Within.widen (h : Within e x y) (he : e ≤ f) : Within f x y :=
  ⟨h.left,h.right,h.upper.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) h.right),
    h.lower.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) h.left)⟩

theorem Within.trans (h : Within e x y) (g : Within f y z) : Within (e+f) x z := by
  refine ⟨h.left,g.right,h.upper.trans ?_,g.lower.trans ?_⟩
  · rw [exp_add,mul_comm (exp e),← mul_assoc]
    exact mul_le_mul_of_nonneg_right g.upper (exp_pos _).le
  · rw [exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.lower (exp_pos _).le

theorem Within.mul (h : Within e x y) (g : Within f u v) : Within (e+f) (x*u) (y*v) := by
  refine ⟨mul_nonneg h.left g.left,mul_nonneg h.right g.right,?_,?_⟩
  · rw [exp_add,mul_mul_mul_comm y v]
    exact mul_le_mul h.upper g.upper g.left (mul_nonneg h.right (exp_pos _).le)
  · rw [exp_add,mul_mul_mul_comm x u]
    exact mul_le_mul h.lower g.lower g.right (mul_nonneg h.left (exp_pos _).le)

theorem Within.add (h : Within e x y) (g : Within e u v) : Within e (x+u) (y+v) :=
  ⟨add_nonneg h.left g.left,add_nonneg h.right g.right,
    by rw [add_mul];exact add_le_add h.upper g.upper,
    by rw [add_mul];exact add_le_add h.lower g.lower⟩

theorem Within.sqrt (h : Within e x y) : Within (e/2) (√x) (√y) := by
  have he : √(exp e) = exp (e/2) := by rw [sqrt_eq_rpow,← exp_mul];congr 1;ring
  exact ⟨sqrt_nonneg _,sqrt_nonneg _,
    (sqrt_le_sqrt h.upper).trans_eq (by rw [sqrt_mul h.right,he]),
    (sqrt_le_sqrt h.lower).trans_eq (by rw [sqrt_mul h.left,he])⟩

theorem Within.inv (h : Within e x y) (hy : 0 < y) : Within e x⁻¹ y⁻¹ := by
  have hx := h.positive hy
  refine ⟨by positivity,by positivity,?_,?_⟩
  · rw [inv_eq_one_div,inv_mul_eq_div,div_le_div_iff₀ hx hy,one_mul,mul_comm]
    exact h.lower
  · rw [inv_eq_one_div,inv_mul_eq_div,div_le_div_iff₀ hy hx,one_mul,mul_comm]
    exact h.upper

theorem Within.div (h : Within e x y) (g : Within f u v) (hv : 0 < v) :
    Within (e+f) (x/u) (y/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (g.inv hv)

end
end RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
