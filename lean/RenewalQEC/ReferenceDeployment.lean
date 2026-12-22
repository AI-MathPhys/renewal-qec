import RenewalQEC.SequentialValidation

/-! # Proposition S5 for general deployment spaces

The record and label spaces need not be finite. Work conditionally on the
two frozen rules. A fresh sample of records suffices for validation. -/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory Counts

variable {Y L Ω : Type} [MeasurableSpace Y] [MeasurableSpace L] [MeasurableSpace Ω]
  {P : Measure (Y × L)} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]

def deploymentRisk (P : Measure (Y × L)) (f : Y → L) :=
  P.real {z | f z.1 ≠ z.2}

def disagreement (P : Measure (Y × L)) (f₀ f₁ : Y → L) :=
  P.real {z | f₁ z.1 ≠ f₀ z.1}

theorem disagreement_bound (P : Measure (Y × L)) [IsProbabilityMeasure P] (f₀ f₁ : Y → L) :
    deploymentRisk P f₁ - deploymentRisk P f₀ ≤ disagreement P f₀ f₁ := by
  rw [sub_le_iff_le_add]
  have h : {z : Y × L | f₁ z.1 ≠ z.2} ⊆
      {z | f₁ z.1 ≠ f₀ z.1} ∪ {z | f₀ z.1 ≠ z.2} := by
    rintro z hz
    by_cases he : f₁ z.1 = f₀ z.1
    · exact Or.inr (fun h => hz (he.trans h))
    exact Or.inl he
  exact (measureReal_mono h).trans (measureReal_union_le _ _)

variable [MeasurableEq L] [DecidableEq L]

def differs (f₀ f₁ : Y → L) (y : Y) : Bool := if f₁ y = f₀ y then false else true

/-- Assume only independent draws from the record marginal. The label
of a validation shot is never used. -/
theorem reference_guard {n : ℕ} {α ε : ℝ} (ha : 0 ≤ α)
    {f₀ f₁ : Y → L} (h₀ : Measurable f₀) (h₁ : Measurable f₁)
    (X : Fin n → Ω → Y) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i, ∀ A : Set Y, MeasurableSet A → μ.real (X i ⁻¹' A) = P.real (Prod.fst ⁻¹' A)) :
    μ.real {ω | upper n α (count (fun i => differs f₀ f₁ ∘ X i) ω) ≤ ε ∧
      ε < deploymentRisk P f₁ - deploymentRisk P f₀} ≤ α := by
  have hd : Measurable (differs f₀ f₁) :=
    Measurable.ite (measurableSet_eq_fun h₁ h₀) measurable_const measurable_const
  have hp (i : Fin n) : μ.real {ω | (differs f₀ f₁ ∘ X i) ω = true} = disagreement P f₀ f₁ := by
    have hu := hl i _ (hd (measurableSet_singleton true))
    simpa [Set.preimage,disagreement,differs] using hu
  have hv : disagreement P f₀ f₁ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨measureReal_nonneg,(measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  exact validation _ (fun i => hd.comp (hm i)) (hi.comp (fun _ => differs f₀ f₁)
    (fun _ => hd)) hp hv ha (disagreement_bound P f₀ f₁)

end
end RenewalQEC.Sequential
