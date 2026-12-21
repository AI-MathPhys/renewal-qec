import RenewalQEC.DistanceEndpoints

/-! # Supplement C.2. Binary population minimax linear program

The normalization always uses the *global* oracle risk, even for a subset
of records. The same randomized decision variables serve both laws.
-/
namespace RenewalQEC.Methods
noncomputable section
open Distance
namespace LP

variable {Y : Type*} [Fintype Y]

def loss (W : Y → Bool → ℝ) (t : Y → ℝ) (y : Y) :=
  max (W y false) (W y true) - ((1-t y)*W y false + t y*W y true)

def feasible (A B : Y → Bool → ℝ) (s : Finset Y) (z : ℝ) :=
  ∃ t : Y → ℝ, (∀ y, t y ∈ Set.Icc (0:ℝ) 1) ∧
    ∑ y ∈ s, loss A t y ≤ z * bayesRisk A ∧
    ∑ y ∈ s, loss B t y ≤ z * bayesRisk B

def coin (t : Y → ℝ) (ht : ∀ y, t y ∈ Set.Icc (0:ℝ) 1) : RandomizedDecoder Y Bool where
  prob y b := if b then t y else 1-t y
  nonneg y b := by cases b; exact sub_nonneg.mpr (ht y).2; exact (ht y).1
  sum_one y := by simp

omit [Fintype Y] in
theorem complement (δ : RandomizedDecoder Y Bool) (y : Y) :
    δ.prob y false = 1 - δ.prob y true := by
  have h := δ.sum_one y
  rw [Fintype.sum_bool] at h
  linarith

omit [Fintype Y] in
theorem bounds (δ : RandomizedDecoder Y Bool) (y : Y) :
    δ.prob y true ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨δ.nonneg _ _, ?_⟩
  have h := δ.nonneg y false
  rw [complement] at h
  linarith

omit [Fintype Y] in
theorem binary_loss (W : Y → Bool → ℝ) (δ : RandomizedDecoder Y Bool) (y : Y) :
    recordExcessRisk W δ y = loss W (fun a => δ.prob a true) y := by
  rw [recordExcessRisk, Fintype.sum_bool, maxClassMass_bool, complement, loss]
  ring

theorem total (W : Y → Bool → ℝ) (δ : RandomizedDecoder Y Bool) :
    risk W δ - bayesRisk W = ∑ y, loss W (fun a => δ.prob a true) y := by
  simp_rw [excessRisk_eq_sum, binary_loss]

theorem iff_decoder (A B : Y → Bool → ℝ) (ha : 0 < bayesRisk A) (hb : 0 < bayesRisk B)
    (z : ℝ) : feasible A B Finset.univ z ↔
      ∃ δ : RandomizedDecoder Y Bool, relative A B δ ≤ z := by
  constructor
  · rintro ⟨t,ht,hA,hB⟩
    refine ⟨coin t ht, ?_⟩
    rw [relative, max_le_iff, div_le_iff₀ ha, div_le_iff₀ hb, total, total]
    exact ⟨hA,hB⟩
  · rintro ⟨δ,h⟩
    rw [relative, max_le_iff, div_le_iff₀ ha, div_le_iff₀ hb, total, total] at h
    exact ⟨_, bounds δ, h⟩

theorem optimal (A B : Y → Bool → ℝ) (ha : 0 < bayesRisk A) (hb : 0 < bayesRisk B)
    (z : ℝ) : feasible A B Finset.univ z ↔ minimax A B ≤ z := by
  rw [iff_decoder A B ha hb]
  constructor
  · rintro ⟨δ,h⟩
    exact (minimax_le A B δ ha.le).2.trans h
  · intro h
    obtain ⟨δ,hδ⟩ := minimax_attained A B
    exact ⟨δ,hδ.le.trans h⟩

theorem restrict {A B : Y → Bool → ℝ} {s r : Finset Y} (hs : s ⊆ r)
    {z : ℝ} (h : feasible A B r z) : feasible A B s z := by
  obtain ⟨t,ht,hA,hB⟩ := h
  have hl (W : Y → Bool → ℝ) : ∑ y ∈ s, loss W t y ≤ ∑ y ∈ r, loss W t y := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hs
    intro y _ _
    have e := recordExcessRisk_nonneg W (coin t ht) y
    rw [binary_loss] at e
    exact e
  exact ⟨t,ht,(hl A).trans hA,(hl B).trans hB⟩

theorem subset_bound (A B : Y → Bool → ℝ) (ha : 0 < bayesRisk A) (hb : 0 < bayesRisk B)
    (s : Finset Y) : feasible A B s (minimax A B) :=
  restrict (Finset.subset_univ _) ((optimal A B ha hb _).mpr le_rfl)

/-- Two normalized joint laws with the large gaps on different records.
Each individual record costs 3/8 in the restricted problem. The two costs
can be assigned to different laws for a total cost of only 1/2. -/
def leftLaw (y b : Bool) : ℝ := if b then 1/8 else if y then 2/8 else 4/8
def rightLaw (y b : Bool) := leftLaw (!y) (!b)

theorem nonadditive :
    (∀ y b, 0 ≤ leftLaw y b ∧ 0 ≤ rightLaw y b) ∧
    (∑ y, ∑ b, leftLaw y b) = 1 ∧ (∑ y, ∑ b, rightLaw y b) = 1 ∧
    (∀ y z, feasible leftLaw rightLaw {y} z ↔ 3/8 ≤ z) ∧
    minimax leftLaw rightLaw = 1/2 := by
  have ha : bayesRisk leftLaw = 1/4 := by
    norm_num [bayesRisk, maxClassMass_bool, leftLaw]
  have hb : bayesRisk rightLaw = 1/4 := by
    norm_num [bayesRisk, maxClassMass_bool, rightLaw, leftLaw]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y b
    cases y <;> cases b <;> norm_num [rightLaw, leftLaw]
  · norm_num [leftLaw]
  · norm_num [rightLaw,leftLaw]
  · intro y z
    constructor
    · rintro ⟨t,_,h₁,h₂⟩
      cases y <;> norm_num [ha, hb, loss, rightLaw, leftLaw] at h₁ h₂ <;> linarith
    · intro hz
      refine ⟨fun _ => if y then 3/4 else 1/4, ?_, ?_, ?_⟩
      · intro a; cases y <;> norm_num
      all_goals cases y <;> norm_num [ha,hb,loss,rightLaw,leftLaw] <;> linarith
  · have hopt := optimal leftLaw rightLaw (by rw [ha]; norm_num) (by rw [hb]; norm_num)
    apply le_antisymm
    · apply (hopt _).mp
      refine ⟨fun y => if y then 1 else 0, ?_, ?_, ?_⟩
      · intro y; cases y <;> norm_num
      all_goals norm_num [ha,hb,loss,rightLaw,leftLaw]
    · obtain ⟨t,ht,h₁,h₂⟩ := (hopt _).mpr le_rfl
      norm_num [ha,hb,loss,rightLaw,leftLaw] at h₁ h₂
      linarith [(ht true).2, (ht false).1]

end LP

end
end RenewalQEC.Methods
