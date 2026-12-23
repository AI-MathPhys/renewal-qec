import RenewalQEC.GFourth

/-! # C.4. Change of deployment law on the error event of the other oracle -/
namespace RenewalQEC.Distance.TwoRecords.Words
noncomputable section
open Real Finset Interval
open scoped Classical
variable {v w : ℝ} {m k : ℕ}


theorem cauchy {X : Type} [Fintype X] (P Q : X → ℝ) (hp : ∀ i, 0 ≤ P i)
    (hq : ∀ i, 0 ≤ Q i) (hs : ∀ i, Q i = 0 → P i = 0) :
    (∑ i, P i)^2 ≤ (∑ i, (P i)^2/Q i) * ∑ i, Q i := by
  have he i : √(P i^2/Q i)*√(Q i) = P i := by
    by_cases h : Q i = 0
    · simp [h,hs i h]
    rw [← sqrt_mul (div_nonneg (sq_nonneg _) (hq i)),div_mul_cancel₀ _ h,sqrt_sq (hp i)]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => √(P i^2/Q i)) (fun i => √(Q i))
  simpa only [he,sq_sqrt (hq _),sq_sqrt (div_nonneg (sq_nonneg _) (hq _))] using h

theorem holder {X : Type} [Fintype X] (P Q : X → ℝ) (hp : ∀ i, 0 ≤ P i)
    (hq : ∀ i, 0 ≤ Q i) (hs : ∀ i, Q i = 0 → P i = 0) :
    (∑ i, P i)^4 ≤ (∑ i, fourth (P i) (Q i)) * (∑ i, Q i)^3 := by
  have h1 := pow_le_pow_left₀ (sq_nonneg _) (cauchy P Q hp hq hs) 2
  have h2 := cauchy (fun i => (P i)^2/Q i) Q
    (fun i => div_nonneg (sq_nonneg _) (hq i)) hq (fun i h => by simp [h])
  have he i : (P i^2/Q i)^2/Q i = fourth (P i) (Q i) := by
    unfold fourth; rw [div_pow,div_div]; ring
  simp only [he] at h2
  rw [mul_pow,← pow_mul] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq (by ring))

theorem iid_support (hv : v ∈ J) (hw : w ∈ J) {d : ℕ} (x : Fin d → Site 2)
    (h : iidMass (law w) x = 0) : iidMass (law v) x = 0 := by
  obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp h
  exact prod_eq_zero hi (common_support hv hw _ he)

def other (m : ℕ) (v w : ℝ) := risk (table 2 m 0.03 v) (design 2 m 0.03 w)

theorem transfer (hv : v ∈ J) (hw : w ∈ J) (m : ℕ) :
    other m v w ^4 ≤ 1.14^(2*m+1) * optRisk m w ^3 := by
  let g := mapZero (table 2 m 0.03 w)
  let f (u : ℝ) (x : Pattern 2 m) :=
    if g (clean x) = label x then (0:ℝ) else iidMass (law u) x
  have e (u) : other m u w = ∑ x, f u x := decision_sum (law u) (2*m) g
  have nnf {u} (hu : u ∈ J) (x) : 0 ≤ f u x := by
    unfold f
    split
    · exact le_rfl
    exact prod_nonneg fun _ _ => nn hu _
  have hs x : f w x = 0 → f v x = 0 := by
    unfold f
    split
    · exact id
    exact iid_support hv hw _
  have ht := holder (f v) (f w) (nnf hv) (nnf hw) hs
  have he : optRisk m w = ∑ x, f w x := (optimal_zero (table 2 m 0.03 w)).symm.trans (e w)
  rw [e,he]
  refine ht.trans (mul_le_mul_of_nonneg_right (le_trans (sum_le_sum fun i _ => ?_)
    (fourth_product hv hw (2*m+1))) (pow_nonneg (sum_nonneg fun i _ => nnf hw i) _))
  unfold f
  split
  · have h : 0 ≤ iidMass (law w) i := prod_nonneg fun _ _ => nn hw _
    exact (show fourth 0 0 ≤ 0 by norm_num [fourth]).trans
      (div_nonneg (by positivity) (pow_nonneg h _))
  exact le_rfl

end
end RenewalQEC.Distance.TwoRecords.Words
