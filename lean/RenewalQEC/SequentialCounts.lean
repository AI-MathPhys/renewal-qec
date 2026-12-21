import RenewalQEC.SequentialUncertain
import RenewalQEC.DistanceDecision
import Mathlib.Probability.Independence.Basic

/-! # Supplements B.5–6. The exact sampling law for Bernoulli counts

Use the finite Bernoulli product directly for binomial probabilities.
No factorial formula or asymptotic approximation is required.
-/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory Distance
namespace Counts
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

def ones (x : Fin n → Bool) := (Finset.univ.filter fun i => x i = true).card

def tail (n : ℕ) (p : ℝ) (f : ℕ → Prop) : ℝ := by
  classical
  exact ∑ x : Fin n → Bool, if f (ones x) then trials n p x else 0

/-- Only the marginal binomial count law is used by interval inversion.
Different counts computed from the same shots may be dependent. -/
structure BinCount (μ : Measure Ω) (n : ℕ) (p : ℝ) (X : Ω → ℕ) : Prop where
  rate : p ∈ Set.Icc (0:ℝ) 1
  bounded : ∀ ω, X ω ≤ n
  law : ∀ f : ℕ → Prop, μ.real {ω | f (X ω)} = tail n p f

def count (D : Fin n → Ω → Bool) (ω : Ω) := ones (fun i => D i ω)

variable (D : Fin n → Ω → Bool) (hD : ∀ i, Measurable (D i))
  (ind : iIndepFun D μ) {p : ℝ} (hp : ∀ i, μ.real {ω | D i ω = true} = p)

include hD ind hp in
theorem atom (x : Fin n → Bool) :
    μ.real {ω | (fun i => D i ω) = x} = trials n p x := by
  have he : {ω | (fun i => D i ω) = x} =
      ⋂ i ∈ Finset.univ, D i ⁻¹' {x i} := by
    ext ω
    simp [funext_iff]
  rw [he, Measure.real, ind.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun i => {x i}) (fun i _ => measurableSet_singleton _), ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  change μ.real (D i ⁻¹' {x i}) = bern p (x i)
  cases x i
  · have h : D i ⁻¹' {false} = (D i ⁻¹' {true})ᶜ := by
      ext ω
      simp
    rw [h, measureReal_compl (hD i (measurableSet_singleton _)), probReal_univ]
    exact congrArg (fun z => 1-z) (hp i)
  · exact hp i

include hD ind hp in
theorem iid (h : p ∈ Set.Icc (0:ℝ) 1) : BinCount μ n p (count D) := by
  classical
  refine ⟨h, fun ω => ?_, fun f => ?_⟩
  · unfold count ones
    apply le_trans (Finset.card_filter_le _ _)
    simp
  · let S := Finset.univ.filter fun x : Fin n → Bool => f (ones x)
    let E := fun x : Fin n → Bool => {ω | (fun i => D i ω) = x}
    have he : {ω | f (count D ω)} = ⋃ x ∈ S, E x := by
      ext ω
      simp [S,E,count]
    have hm : ∀ x ∈ S, MeasurableSet (E x) := by
      intro x _
      exact (measurable_pi_lambda _ hD) (measurableSet_singleton x)
    have hd : Set.PairwiseDisjoint (↑S) E := by
      intro x _ y _ hxy
      exact Set.disjoint_left.mpr (fun _ hx hy => hxy (Eq.trans (Eq.symm hx) hy))
    rw [he, measureReal_biUnion_finset hd hm, tail, ← Finset.sum_filter]
    exact Finset.sum_congr rfl (fun x _ => atom D hD ind hp x)

end Counts

end
end RenewalQEC.Sequential
