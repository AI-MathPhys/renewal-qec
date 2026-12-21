import RenewalQEC.SequentialIntervals

/-! # Supplement B.6. Deployment after validation on fresh data -/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory Counts

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {p α ε : ℝ}

/-- Conditional on the frozen rules, the deployment guarantee only needs
an upper bound on their risk difference by the disagreement probability. -/
theorem validation (D : Fin n → Ω → Bool) (hD : ∀ i, Measurable (D i))
    (ind : iIndepFun D μ) (hp : ∀ i, μ.real {ω | D i ω = true} = p)
    (h : p ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ α) {Δ : ℝ} (hΔ : Δ ≤ p) :
    μ.real {ω | upper n α (count D ω) ≤ ε ∧ ε < Δ} ≤ α := by
  have hc := iid D hD ind hp h
  exact (measureReal_mono (fun ω hω =>
    lt_of_le_of_lt hω.1 (lt_of_lt_of_le hω.2 hΔ))).trans (hc.upper_valid ha)

/-- Full proposition for the finite joint table of records and logical labels.
The same theorem applies after conditioning on any previously made selection. -/
theorem S4_deployment {Y L : Type} [Fintype Y] [Fintype L] [DecidableEq L]
    (W : Y → L → ℝ) (hW : ∀ y l, 0 ≤ W y l) (norm : ∑ y, ∑ l, W y l = 1)
    (f₀ f₁ : Y → L)
    (D : Fin n → Ω → Bool) (hD : ∀ i, Measurable (D i)) (ind : iIndepFun D μ)
    (hp : ∀ i, μ.real {ω | D i ω = true} =
      ∑ y, if f₁ y ≠ f₀ y then ∑ l, W y l else 0) (ha : 0 ≤ α) :
    μ.real {ω | upper n α (count D ω) ≤ ε ∧
      ε < risk W (deterministicDecoder f₁) - risk W (deterministicDecoder f₀)} ≤ α := by
  apply validation D hD ind hp _ ha (prop_S4_reference_disagreement_bound W hW f₀ f₁)
  have hm (y : Y) : 0 ≤ ∑ l, W y l := Finset.sum_nonneg fun l _ => hW y l
  constructor
  · apply Finset.sum_nonneg
    intro y _
    split
    · exact hm y
    · exact le_rfl
  · refine le_trans ?_ norm.le
    apply Finset.sum_le_sum
    intro y _
    split
    · exact le_rfl
    · exact hm y

end
end RenewalQEC.Sequential
