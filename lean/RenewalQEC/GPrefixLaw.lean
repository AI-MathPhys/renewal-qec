import RenewalQEC.GActions

/-! # C.4. The common policy cancels in the finite-prefix likelihood ratio -/
namespace RenewalQEC.Sequential.Transcript
noncomputable section
open Filter Topology Real MeasureTheory InformationTheory
open scoped ENNReal Classical

variable {S Z A : Type*} [MeasurableSpace S] [MeasurableSpace Z] [Fintype A]

variable {P Q : A → Measure Z} {μ ν : Measure S}
variable (T : Plan S Z A) [∀ a, IsProbabilityMeasure (P a)] [∀ a, IsProbabilityMeasure (Q a)]


def Prefix (P Q : A → Measure Z) (μ ν : Measure S) (n : ℕ) :=
  ∀ f : S → ℝ≥0∞, Measurable f →
    (∫⁻ x, weight T P Q n x * f (T.past n x) ∂ν) = ∫⁻ x, f (T.past n x) ∂μ

omit [∀ a, IsProbabilityMeasure (P a)] [∀ a, IsProbabilityMeasure (Q a)] in
theorem restrict_prefix {n : ℕ} (h : Prefix T P Q μ ν n) (s : Set S) (hs : MeasurableSet s)
    (hp : ∀ x, T.past n x ∈ s ↔ x ∈ s) (f : S → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in s, weight T P Q n x * f (T.past n x) ∂ν) = ∫⁻ x in s, f (T.past n x) ∂μ := by
  rw [← lintegral_indicator hs,← lintegral_indicator hs]
  convert h (s.indicator f) (hf.indicator hs) using 1 <;>
    apply lintegral_congr
  all_goals
    intro x
    simp only [Set.indicator,hp]
    all_goals split <;> simp

variable (p : Draws T μ P) (q : Draws T ν Q) (ac : ∀ a, P a ≪ Q a)

include p q ac in
theorem take_prefix {n : ℕ} (h : Prefix T P Q μ ν n) (a : A)
    (f : S → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in T.take n a, weight T P Q (n+1) x * f (T.past (n+1) x) ∂ν) =
      ∫⁻ x in T.take n a, f (T.past (n+1) x) ∂μ := by
  let g := f ∘ T.next n a
  have mg := hf.comp (T.updates n a)
  let d := (P a).rnDeriv (Q a)
  let b := fun y : S × Z => weight T P Q n y.1 * (d y.2 * g y)
  have mb : Measurable b := ((weight_meas T n).comp measurable_fst).mul
    ((((P a).measurable_rnDeriv (Q a)).comp measurable_snd).mul mg)
  calc
    _ = ∫⁻ x in T.take n a, b (T.past n x,T.obs n x) ∂ν := by
      apply setLIntegral_congr_fun (T.chooses n a)
      intro x hx
      simp only [b,d,g,Function.comp_apply,weight_past]
      rw [T.append n a x hx,weight,Finset.prod_range_succ,step_take T hx,mul_assoc]
      rfl
    _ = ∫⁻ x in T.take n a, weight T P Q n x *
        (∫⁻ z, g (T.past n x,z) ∂P a) ∂ν := by
      rw [q n a b mb]
      apply lintegral_congr
      intro x
      have m : Measurable (fun z => g (T.past n x,z)) :=
        mg.comp (measurable_const.prodMk measurable_id)
      simp only [b,weight_past]
      rw [lintegral_const_mul _ (((P a).measurable_rnDeriv (Q a)).mul m),
        lintegral_rnDeriv_mul (ac a) m.aemeasurable]
    _ = ∫⁻ x in T.take n a, ∫⁻ z, g (T.past n x,z) ∂P a ∂μ :=
      restrict_prefix T h _ (T.chooses n a) (T.predictable n a) _
        (Measurable.lintegral_prod_right' mg)
    _ = _ := by
      rw [← p n a g mg]
      apply setLIntegral_congr_fun (T.chooses n a)
      intro x hx
      dsimp only
      rw [T.append n a x hx]
      rfl

include p q ac in
theorem prefixes (seed : ∀ f : S → ℝ≥0∞, Measurable f →
    (∫⁻ x, f (T.past 0 x) ∂ν) = ∫⁻ x, f (T.past 0 x) ∂μ)
    (n : ℕ) : Prefix T P Q μ ν n := by
  induction n with
  | zero =>
    intro f hf
    simpa only [weight,Finset.range_zero,Finset.prod_empty,one_mul] using seed f hf
  | succ n ih =>
    intro f hf
    rw [partition T (μ := ν) n,partition T (μ := μ) n]
    congr 1
    · convert restrict_prefix T ih _ (done_meas T n) (done_past T n) f hf using 1 <;>
        apply setLIntegral_congr_fun (done_meas T n) <;> intro x hx <;> dsimp only
      · have he : weight T P Q (n+1) x = weight T P Q n x := by
          rw [weight,Finset.prod_range_succ,step_done T hx,mul_one];rfl
        rw [he,T.completed n x hx,T.completed _ x (Nat.le_succ_of_le hx)]
      rw [T.completed n x hx,T.completed _ x (Nat.le_succ_of_le hx)]
    exact Finset.sum_congr rfl fun a _ => take_prefix T p q ac ih a f hf

end
end RenewalQEC.Sequential.Transcript
