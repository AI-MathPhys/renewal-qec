import RenewalQEC.GCompact

/-! # G.2. Quadratic control for errors of either sign -/
namespace RenewalQEC.Distance
noncomputable section
open Real Finset Interval
variable {K m : ℕ} {p e v w : ℝ}

namespace Box
def quadCost (p e : ℝ) := 4*p^2/e^4
def scaleCost (p e : ℝ) := 2*quadCost p e/e

theorem gap_bound {a b c d t : ℝ} (he : 0 < e) (_he' : e ≤ 1)
    (ha : e ≤ a) (hb : e ≤ b) (hc : e ≤ c) (hd : e ≤ d)
    (hc' : c ≤ 1) (hd' : d ≤ 1)
    (h : a*d-b*c = p*t*(c+d)) :
    gap a b c d ≤ quadCost p e*t^2 := by
  have ha' := he.trans_le ha
  have hb' := he.trans_le hb
  have hc0 := he.trans_le hc
  have hd0 := he.trans_le hd
  let x := √(a*d)
  let y := √(b*c)
  have heq : (x-y)*(x+y) = p*t*(c+d) := by
    rw [mul_comm,← sq_sub_sq]
    unfold x y
    rw [sq_sqrt (by positivity),sq_sqrt (by positivity),h]
  have hxy : e^2 ≤ (x+y)^2 := by
    have h1 : e^2 ≤ x^2 := by
      unfold x
      rw [sq_sqrt (by positivity),sq]
      exact mul_le_mul ha hd he.le ha'.le
    exact h1.trans (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_right (sqrt_nonneg _)) 2)
  have hu := mul_le_mul_of_nonneg_left hxy (sq_nonneg (x-y))
  rw [← mul_pow (x-y) (x+y),heq,mul_pow,mul_pow] at hu
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ c+d) (by linarith : c+d ≤ 2) 2
  have hl (u : ℝ) (l : e ≤ u) (u' : u ≤ 1) : e ≤ √u :=
    l.trans ((le_sqrt (he.le.trans l) (he.le.trans l)).mpr (by nlinarith [he.trans_le l]))
  have hn := mul_le_mul (hl c hc hc') (hl d hd hd') he.le (sqrt_nonneg _)
  have ht := mul_le_mul_of_nonneg_left hn (gap_nn ha'.le hb'.le hc0 hd0)
  rw [gap_id ha'.le hb'.le hc0 hd0] at ht
  change gap a b c d * (e*e) ≤ (x-y)^2 at ht
  rw [quadCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hu,mul_le_mul_of_nonneg_right ht (sq_nonneg e),
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ p^2*t^2)]

variable {P Q : Law K m p}

theorem gap_both (h : Box e P) (k : Box e Q) {t : ℝ}
    (ha : P.a = Q.a+p*t) (hb : P.b = Q.b-p*t) (hc : P.c = Q.c+p*t) :
    P.tiltSum Q - P.aff ≤ 2*quadCost p e*t^2 := by
  rw [P.single_gap Q,two_mul,add_mul]
  exact add_le_add (gap_bound h.eps h.unit h.bounds.1.1 h.bounds.2.1.1
    k.bounds.1.1 k.bounds.2.1.1 k.bounds.1.2 k.bounds.2.1.2 (by rw [ha,hb]; ring))
    (gap_bound h.eps h.unit h.bounds.2.2.1 h.bounds.2.1.1
    k.bounds.2.2.1 k.bounds.2.1.1 k.bounds.2.2.2 k.bounds.2.1.2 (by rw [hc,hb]; ring))

theorem pow_bound (h : Box e P) {t : ℝ}
    (hu : P.tiltSum Q - P.aff ≤ 2*quadCost p e*t^2) (n : ℕ) :
    (P.tiltSum Q)^n ≤ exp (scaleCost p e*n*t^2)*P.aff^n := by
  have he := h.eps
  have hs : 0 ≤ scaleCost p e := by unfold scaleCost quadCost; positivity
  have hl : scaleCost p e*e=2*quadCost p e := div_mul_cancel₀ _ he.ne'
  rw [show scaleCost p e*n*t^2 = (n:ℝ)*(scaleCost p e*t^2) by ring,exp_nat_mul,← mul_pow]
  apply pow_le_pow_left₀ (P.tilt_pos Q).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) P.aff_pos.le)
  rw [← hl] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left h.aff_lo
    (by positivity : 0 ≤ scaleCost p e*t^2)]

theorem gap_power {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hle : y ≤ x) (n : ℕ) :
    x*(x^(n+1)-y^(n+1)) ≤ (x-y)*((n:ℝ)+1)*x^(n+1) := by
  have hu := abs_pow_sub_pow_le x y (n+1)
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy.le hle _)),
    abs_of_nonneg (sub_nonneg.mpr hle),abs_of_pos hx,abs_of_pos hy,max_eq_left hle,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hu
  exact (mul_le_mul_of_nonneg_left hu hx.le).trans_eq (by rw [pow_succ x]; ring)

end Box
end
end RenewalQEC.Distance
