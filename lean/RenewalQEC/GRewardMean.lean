import RenewalQEC.GRewards

/-! # C.4. Integrability and Wald's identity for signed rewards -/
namespace RenewalQEC.Sequential.Transcript
noncomputable section
open Filter Topology Real MeasureTheory InformationTheory
open scoped ENNReal Classical

variable {S Z A : Type*} [MeasurableSpace S] [MeasurableSpace Z] [Fintype A]

variable {P Q : A → Measure Z} {μ ν : Measure S}
variable (T : Plan S Z A)


variable [∀ a, IsProbabilityMeasure (P a)]
omit [Fintype A] in
theorem signed (p : Draws T μ P) (a : A) (hc : counts T μ a ≠ ∞)
    {g : Z → ℝ} (hg : Measurable g) (hi : Integrable g (P a)) :
    Integrable (fun x => ∑ i ∈ visits T a x, g (T.obs i x)) μ ∧
      (∫ x, ∑ i ∈ visits T a x, g (T.obs i x) ∂μ) =
        (counts T μ a).toReal * ∫ z, g z ∂P a := by
  let u := fun z => max (g z) 0
  let v := fun z => max (-g z) 0
  have hu : Integrable u (P a) := hi.sup (integrable_const 0)
  have hv : Integrable v (P a) := hi.neg.sup (integrable_const 0)
  obtain ⟨iu,eu⟩ := real_paid T p a hc (hg.max measurable_const) hu (fun _ => le_max_right _ _)
  obtain ⟨iv,ev⟩ := real_paid T p a hc (hg.neg.max measurable_const) hv (fun _ => le_max_right _ _)
  have eq : g = fun z => u z - v z := by
    ext z
    unfold u v
    cases le_total (g z) 0 <;> simp [max_def] <;> split_ifs <;> linarith
  rw [eq]
  simp only [Finset.sum_sub_distrib]
  refine ⟨iu.sub iv,?_⟩
  rw [integral_sub iu iv,integral_sub hu hv,eu,ev,mul_sub]

theorem mean_reward (p : Draws T μ P) (hc : ∀ a, counts T μ a ≠ ∞)
    {g : A → Z → ℝ} (hg : ∀ a, Measurable (g a)) (hi : ∀ a, Integrable (g a) (P a)) :
    Integrable (earned T g) μ ∧
      (∫ x, earned T g x ∂μ) = ∑ a, (counts T μ a).toReal * ∫ z, g a z ∂P a := by
  have h (a) := signed T p a (hc a) (hg a) (hi a)
  have hh := fun a (_ : a ∈ Finset.univ) => (h a).1
  unfold earned
  refine ⟨integrable_finsetSum _ hh,?_⟩
  rw [integral_finsetSum _ hh]
  exact Finset.sum_congr rfl fun a _ => (h a).2

end
end RenewalQEC.Sequential.Transcript
