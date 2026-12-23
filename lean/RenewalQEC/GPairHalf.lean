import RenewalQEC.GPairUnique
import RenewalQEC.GExampleCrossing

/-! # G.1. The quantitative half-tilt bound -/
namespace RenewalQEC.Distance.Law.Physical
noncomputable section
open Real Finset SuppG
variable {K m : ℕ} {p h : ℝ} {P Q : Law K m p}

theorem half_numerator (u : P.Physical h) (v : Q.Physical h) :
    √(P.a*Q.b) + √(P.b*Q.a) + √(P.b*Q.c) + √(P.c*Q.b) ≤ 2*√(h*p)+p := by
  have hp := P.hp
  have hh : 0 < h := by linarith [u.large]
  have aux {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 2*√(x*y) ≤ x+y := by
    have he := sq_sqrt (mul_nonneg hx hy)
    nlinarith [sq_nonneg (x-y)]
  have hl := sqrt_le_sqrt (mul_le_mul (show P.a ≤ h by linarith [u.ab,P.hb]) Q.hb' Q.hb.le hh.le)
  have hr := sqrt_le_sqrt (mul_le_mul P.hb' (show Q.a ≤ h by linarith [v.ab,Q.hb]) Q.posA.le hp.le)
  rw [mul_comm p h] at hr
  linarith [aux P.hb.le Q.hc.le,aux P.hc.le Q.hb.le,u.bc,v.bc]

theorem half_denominator (u : P.Physical h) (v : Q.Physical h) :
    2*√(p*(h-p)) ≤ √(P.base*Q.base) := by
  have hp := P.hp
  have aux {R : Law K m p} (r : R.Physical h) : 2*√(p*(h-p)) ≤ R.base :=
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (show h-p ≤ R.a by linarith [r.ab,R.hb']) hp.le)) (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_max_left _ _)
  rw [le_sqrt (by positivity) (mul_pos P.base_pos Q.base_pos).le,sq]
  exact mul_le_mul (aux u) (aux v) (by positivity) P.base_pos.le

theorem half_ratio (hp : 0 < p) (hh : 17*p ≤ h) :
    2*√(h*p)+p < 1.2*(2*√(p*(h-p))) := by
  have ha : 0 < h-p := by linarith
  have hb : 0 < h := by linarith
  have hl : 4*p ≤ √(p*(h-p)) := by
    rw [le_sqrt (by positivity) (by positivity)]
    nlinarith
  have hu : 2*√(h*p) ≤ 2.1*√(p*(h-p)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hh hp.le]
  linarith

theorem half_bound (u : P.Physical h) (v : Q.Physical h) (s : Bool) :
    moment P.scaled (Q.scaled ∘ toggle s) (1/2) < 1.2 := by
  have he : moment P.scaled (Q.scaled ∘ toggle s) (1/2) =
      (√(P.a*Q.b) + √(P.b*Q.a) + √(P.b*Q.c) + √(P.c*Q.b))/√(P.base*Q.base) := by
    unfold moment
    simp only [show (1:ℝ)-1/2=1/2 by norm_num,← sqrt_eq_rpow]
    simp_rw [← sqrt_mul (P.scaled_pos _).le]
    have hp (i j : Boundary) : √(P.scaled i*Q.scaled j) =
        √(P.atoms i*Q.atoms j)/√(P.base*Q.base) := by
      have ha : 0 ≤ P.atoms i := by
        rcases i with ⟨_|_,_|_⟩ <;> first | exact P.posA.le | exact P.hb.le | exact P.hc.le
      have hb : 0 ≤ Q.atoms j := by
        rcases j with ⟨_|_,_|_⟩ <;> first | exact Q.posA.le | exact Q.hb.le | exact Q.hc.le
      rw [scaled,scaled,div_mul_div_comm,sqrt_div (mul_nonneg ha hb)]
    simp only [Function.comp_apply,hp]
    cases s <;> simp [Fintype.sum_prod_type,atoms,toggle,edgePair] <;> ring
  rw [he,div_lt_iff₀ (sqrt_pos_of_pos (mul_pos P.base_pos Q.base_pos))]
  exact (half_numerator u v).trans_lt ((half_ratio P.hp u.large).trans_le
    (mul_le_mul_of_nonneg_left (half_denominator u v) (by norm_num)))

end
end RenewalQEC.Distance.Law.Physical
