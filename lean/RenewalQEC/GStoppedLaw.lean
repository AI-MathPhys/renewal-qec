import RenewalQEC.GPrefixLaw

/-! # C.4. Density on the full stopped transcript from its prefix laws -/
namespace RenewalQEC.Sequential.Transcript
noncomputable section
open Filter Topology Real MeasureTheory InformationTheory
open scoped ENNReal Classical

variable {S Z A : Type*} [MeasurableSpace S] [MeasurableSpace Z] [Fintype A]

variable {P Q : A → Measure Z} {μ ν : Measure S}

variable (T : Plan S Z A)

def stoppedWeight (P Q : A → Measure Z) (x : S) := weight T P Q (T.τ x) x

theorem fixed {n : ℕ} {x : S} (h : x ∈ done T n) :
    weight T P Q n x = stoppedWeight T P Q x := by
  change T.τ x ≤ n at h
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [weight,Finset.prod_range_succ,step_done T (show x ∈ done T n from hn),mul_one]
    exact ih

omit [Fintype A] in
theorem union_done (f : S → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) = ⨆ n, ∫⁻ x in done T n, f x ∂μ := by
  have d : Directed (· ⊆ ·) (done T) := fun i j =>
    ⟨max i j, fun _ h => Nat.le_trans h (le_max_left _ _),
      fun _ h => Nat.le_trans h (le_max_right _ _)⟩
  have e : (⋃ n, done T n) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨T.τ x,Nat.le_refl _⟩
  rw [← setLIntegral_iUnion_of_directed f d,e,Measure.restrict_univ]

theorem stopped_meas : Measurable (stoppedWeight T P Q) := by
  have e : stoppedWeight T P Q =
      fun x => ⨆ n, (done T n).indicator (weight T P Q n) x := by
    ext x
    apply le_antisymm
    · exact le_iSup_of_le (T.τ x) (by rw [Set.indicator_of_mem
        (show x ∈ done T (T.τ x) from Nat.le_refl _)];exact le_rfl)
    apply iSup_le
    intro n
    by_cases h : x ∈ done T n
    · rw [Set.indicator_of_mem h,fixed T h]
    rw [Set.indicator_of_notMem h]; exact bot_le
  rw [e]
  exact .iSup fun n => (weight_meas T n).indicator (done_meas T n)

theorem density (h : ∀ n, Prefix T P Q μ ν n) :
    ν.withDensity (stoppedWeight T P Q) = μ := by
  ext s hs
  rw [withDensity_apply _ hs,← lintegral_indicator hs,
    ← lintegral_indicator_one hs,union_done T (μ := ν),union_done T (μ := μ)]
  apply iSup_congr
  intro n
  convert restrict_prefix T (h n) _ (done_meas T n) (done_past T n)
      (s.indicator fun _ => 1) (measurable_const.indicator hs) using 1 <;>
    apply setLIntegral_congr_fun (done_meas T n) <;> intro x hx <;> dsimp only
  · rw [T.completed n x hx,fixed T hx]
    simp only [Set.indicator]
    split <;> simp
  rw [T.completed n x hx]
  rfl

variable [IsProbabilityMeasure ν]

theorem derivative (h : ∀ n, Prefix T P Q μ ν n) :
    μ ≪ ν ∧ μ.rnDeriv ν =ᵐ[μ] stoppedWeight T P Q := by
  have he := density T h
  have ha : μ ≪ ν := he ▸ withDensity_absolutelyContinuous ν (stoppedWeight T P Q)
  refine ⟨ha,ha.ae_le ?_⟩
  rw [← he]
  exact Measure.rnDeriv_withDensity ν (stopped_meas T)

end
end RenewalQEC.Sequential.Transcript
