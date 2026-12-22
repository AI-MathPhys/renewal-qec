import RenewalQEC.GPaths

/-! # G.5. Sparse cuts via exponential weights on the two bulk histories

The two histories may be dependent. An edge disagreement implies at
least one nonzero word. Multiplying opposite likelihood factors on the
two histories gives a pointwise bound without selecting a majority. -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset SuppG
variable {X Y : Type} [Fintype X] [Fintype Y] {a C t : ℝ} {n : ℕ}

def boost (a : ℝ) (b : Bool) := if b then √(1-a)/√a else √a/√(1-a)
def score (a : ℝ) (z : Fin n → Bool) := ∏ i, boost a (z i)

theorem boost_mean (ha : 0 < a) (hh : a < 1/2) :
    ∑ b, bern a b*boost a b = 2*√(a*(1-a)) := by
  have hb : 0 < 1-a := by linarith
  simp only [Fintype.sum_bool,boost,bern,Bool.false_eq_true,if_false,if_true,sqrt_mul ha.le]
  have h1 := sqrt_pos.mpr ha
  have h2 := sqrt_pos.mpr hb
  field_simp
  rw [sq_sqrt ha.le,sq_sqrt hb.le]
  ring

theorem score_mean (ha : 0 < a) (hh : a < 1/2) (n : ℕ) :
    ∑ z : Fin n → Bool, iidMass (bern a) z * score a z = (2*√(a*(1-a)))^n := by
  simp only [iidMass,score,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun b => bern a b*boost a b)]
  simp only [boost_mean ha hh,prod_const,card_univ,Fintype.card_fin]

theorem boost_pos (ha : 0 < a) (hh : a < 1/2) (b : Bool) : 0 < boost a b := by
  have hb : 0 < 1-a := by linarith
  unfold boost; split <;> positivity

theorem either_nonzero (ha : 0 < a) (hh : a < 1/2) {z w : Fin n → Bool}
    (h : ∀ i, z i = true ∨ w i = true) : 1 ≤ score a z + score a w := by
  have hb : 0 < 1-a := by linarith
  have h1 := sqrt_pos.mpr ha
  have h2 := sqrt_pos.mpr hb
  have hx : 1 ≤ √(1-a)/√a := (one_le_div h1).mpr (sqrt_le_sqrt (by linarith))
  have he (i) : 1 ≤ boost a (z i)*boost a (w i) := by
    rcases h i with hi|hi
    · rw [hi]; cases w i
      · simp only [boost,Bool.false_eq_true,if_true,if_false]
        exact le_of_eq (by field_simp)
      · exact one_le_mul_of_one_le_of_one_le hx hx
    · rw [hi]; cases z i
      · simp only [boost,Bool.false_eq_true,if_true,if_false]
        exact le_of_eq (by field_simp)
      · exact one_le_mul_of_one_le_of_one_le hx hx
  have hp (x : Fin n → Bool) : 0 ≤ score a x :=
    prod_nonneg (fun _ _ => (boost_pos ha hh _).le)
  have hu : 1 ≤ score a z*score a w := by
    rw [score,score,← prod_mul_distrib]; exact one_le_prod fun i _ => he i
  by_cases hz : 1 ≤ score a z
  · exact hz.trans (le_add_of_nonneg_right (hp w))
  exact hu.trans ((mul_le_of_le_one_left (hp w) (le_of_not_ge hz)).trans
    (le_add_of_nonneg_left (hp z)))

/-- The exponential comparison is only needed on the observed support. -/
theorem tilt_cap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ C)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (h : y ≤ exp C*x) : weight t x y ≤ exp C*x := by
  have hu : x ≤ exp C*x := le_mul_of_one_le_left hx (one_le_exp hc)
  exact (between ht hx hy).2.trans (by
    linarith [mul_le_mul_of_nonneg_left hu ht.1,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2)])

theorem tilted_mean {P Q : Y → ℝ} (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y)
    (hc : 0 ≤ C) (ht : t ∈ Set.Icc (0:ℝ) 1) (h : ∀ y, Q y ≤ exp C*P y)
    (hl : exp (-C) ≤ moment P Q t) (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ y, weight t (P y) (Q y)*f y)/moment P Q t ≤ exp (2*C)*∑ y, P y*f y := by
  have hs : 0 ≤ ∑ y, P y*f y := sum_nonneg fun _ _ => mul_nonneg (hp _) (hf _)
  rw [div_le_iff₀ ((exp_pos _).trans_le hl)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [mul_right_comm,← exp_add,show 2*C + -C=C by ring,mul_sum]
  exact sum_le_sum fun y _ => (mul_le_mul_of_nonneg_right (tilt_cap (hp y) (hq y)
    hc ht (h y)) (hf y)).trans_eq (mul_assoc _ _ _)

end
end RenewalQEC.Distance.Surface
