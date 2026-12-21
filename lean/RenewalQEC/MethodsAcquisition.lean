import RenewalQEC.MathlibExt.BayesDecision

/-! # C.4. Exact disagreement filtering and uninformative calibration

Ties are allowed. A single common optimizer for all supported laws
is necessary and sufficient for a zero contribution at a record.
-/
namespace RenewalQEC.Methods
noncomputable section
namespace Acquisition

variable {Θ Y L Z : Type*} [Fintype Θ] [Fintype L] [Nonempty L]

def meanMass (π : Θ → ℝ) (W : Θ → Y → L → ℝ) (y : Y) (l : L) :=
  ∑ i, π i * W i y l

def row (π : Θ → ℝ) (W : Θ → Y → L → ℝ) (y : Y) :=
  (∑ i, π i * maxClassMass (W i) y) - maxClassMass (meanMass π W) y

def agree (π : Θ → ℝ) (W : Θ → Y → L → ℝ) (y : Y) :=
  ∃ l, ∀ i, 0 < π i → W i y l = maxClassMass (W i) y

theorem row_test (π : Θ → ℝ) (hp : ∀ i, 0 ≤ π i) (W : Θ → Y → L → ℝ) (y : Y) :
    0 ≤ row π W y ∧ (row π W y = 0 ↔ agree π W y) := by
  obtain ⟨k,hk⟩ := exists_eq_maxClassMass (meanMass π W) y
  have h (i : Θ) := mul_nonneg (hp i) (sub_nonneg.mpr (le_maxClassMass (W i) y k))
  have e : row π W y = ∑ i, π i * (maxClassMass (W i) y - W i y k) := by
    simp only [row,← hk,meanMass,mul_sub,Finset.sum_sub_distrib]
  have hn : 0 ≤ row π W y := e.symm ▸ Finset.sum_nonneg fun i _ => h i
  refine ⟨hn,?_,?_⟩
  · intro hz
    rw [e,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)] at hz
    exact ⟨k,fun i hi => (sub_eq_zero.mp
      ((mul_eq_zero.mp (hz i (Finset.mem_univ _))).resolve_left hi.ne')).symm⟩
  · rintro ⟨l,hl⟩
    refine le_antisymm (sub_nonpos.mpr ?_) hn
    refine le_trans (b := meanMass π W y l) ?_ (le_maxClassMass _ _ _)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rcases (hp i).eq_or_lt with he | he
    · simp [← he]
    · rw [hl i he]

variable [Fintype Y]

def regret (π : Θ → ℝ) (W : Θ → Y → L → ℝ) := ∑ y, row π W y

theorem filter_disagreement (π : Θ → ℝ) (hp : ∀ i, 0 ≤ π i) (W : Θ → Y → L → ℝ)
    (s : Finset Y) (hs : ∀ y, y ∉ s → agree π W y) :
    regret π W = ∑ y ∈ s, row π W y := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  exact fun y _ hy => (row_test π hp W y).2.mpr (hs y hy)

theorem zero_iff (π : Θ → ℝ) (hp : ∀ i, 0 ≤ π i) (W : Θ → Y → L → ℝ) :
    regret π W = 0 ↔ ∀ y, agree π W y := by
  rw [regret, Finset.sum_eq_zero_iff_of_nonneg (fun y _ => (row_test π hp W y).1)]
  simp only [Finset.mem_univ, forall_const, (row_test π hp W _).2]

def evidence (π : Θ → ℝ) (P : Θ → Z → ℝ) (z : Z) := ∑ i, π i * P i z

def posterior (π : Θ → ℝ) (P : Θ → Z → ℝ) (z : Z) (i : Θ) :=
  π i * P i z / evidence π P z

omit [Fintype L] [Nonempty L] [Fintype Y] in
theorem unchanged (π : Θ → ℝ) (hp : ∀ i, 0 ≤ π i) (hn : ∑ i, π i = 1)
    (P : Θ → Z → ℝ) (Q : Z → ℝ) (same : ∀ i, 0 < π i → P i = Q) (z : Z) :
    evidence π P z = Q z ∧ (Q z ≠ 0 → posterior π P z = π) := by
  have he (i : Θ) : π i*P i z = π i*Q z := by
    rcases (hp i).eq_or_lt with h | h
    · simp [← h]
    · rw [same i h]
  have eq : evidence π P z = Q z := by simp_rw [evidence,he,← Finset.sum_mul,hn,one_mul]
  exact ⟨eq,fun h => funext fun i => by rw [posterior,he,eq,mul_div_cancel_right₀ _ h]⟩

theorem no_gain [Fintype Z] (π : Θ → ℝ) (hp : ∀ i, 0 ≤ π i) (hn : ∑ i, π i = 1)
    (P : Θ → Z → ℝ) (Q : Z → ℝ) (same : ∀ i, 0 < π i → P i = Q) (hq : ∑ z, Q z = 1)
    (W : Θ → Y → L → ℝ) :
    regret π W - ∑ z, evidence π P z * regret (posterior π P z) W = 0 := by
  have ht (z : Z) : evidence π P z * regret (posterior π P z) W = Q z * regret π W := by
    obtain ⟨h,e⟩ := unchanged π hp hn P Q same z
    rw [h]
    by_cases hz : Q z = 0
    · simp [hz]
    · rw [e hz]
  simp_rw [ht,← Finset.sum_mul,hq,one_mul,sub_self]

end Acquisition

end
end RenewalQEC.Methods
