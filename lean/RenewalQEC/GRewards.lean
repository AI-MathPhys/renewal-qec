import RenewalQEC.GStoppedLaw

/-! # C.4. Nonnegative rewards up to an unbounded stopping time -/
namespace RenewalQEC.Sequential.Transcript
noncomputable section
open Filter Topology Real MeasureTheory InformationTheory
open scoped ENNReal Classical

variable {S Z A : Type*} [MeasurableSpace S] [MeasurableSpace Z] [Fintype A]

variable {P Q : A → Measure Z} {μ ν : Measure S}
variable (T : Plan S Z A)


def count (a : A) (x : S) := ∑' i, (T.take i a).indicator (fun _ => (1 : ℝ≥0∞)) x
def counts (μ : Measure S) (a : A) := ∫⁻ x, count T a x ∂μ
def visits (a : A) (x : S) := (Finset.range (T.τ x)).filter (fun i => x ∈ T.take i a)
def paid (a : A) (g : Z → ℝ≥0∞) (x : S) :=
  ∑' i, (T.take i a).indicator (fun y => g (T.obs i y)) x

omit [Fintype A] in
theorem paid_fin (a : A) (g : Z → ℝ≥0∞) (x : S) :
    paid T a g x = ∑ i ∈ visits T a x, g (T.obs i x) := by
  rw [paid,visits,Finset.sum_filter,tsum_eq_sum (s := Finset.range (T.τ x))]
  · rfl
  intro i hi
  exact Set.indicator_of_notMem (fun hx => hi (Finset.mem_range.mpr
    ((T.live i x).mpr ⟨a,hx⟩))) _

omit [Fintype A] in
theorem actual_count (a : A) (x : S) :
    count T a x = ((visits T a x).card : ℝ≥0∞) := by
  change paid T a (fun _ => 1) x = _
  rw [paid_fin]
  simp

omit [Fintype A] in
theorem paid_meas (a : A) {g : Z → ℝ≥0∞} (hg : Measurable g) :
    Measurable (paid T a g) :=
  .tsum fun i => (hg.comp (T.reads i)).indicator (T.chooses i a)

omit [Fintype A] in
theorem wald (p : Draws T μ P) (a : A) {g : Z → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, paid T a g x ∂μ) = counts T μ a * ∫⁻ z, g z ∂P a := by
  unfold paid counts count
  rw [lintegral_tsum (f := fun i => (T.take i a).indicator (fun y => g (T.obs i y))) (fun i =>
    ((hg.comp (T.reads i)).indicator (T.chooses i a)).aemeasurable),
    lintegral_tsum (f := fun i => (T.take i a).indicator (fun _ => (1:ℝ≥0∞))) (fun i => (measurable_const.indicator
      (T.chooses i a)).aemeasurable),← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro i
  rw [lintegral_indicator (T.chooses i a),lintegral_indicator (T.chooses i a)]
  have h := p i a (g ∘ Prod.snd) (hg.comp measurable_snd)
  simp only [Function.comp_apply] at h
  rw [h,lintegral_const,lintegral_const,one_mul,mul_comm]

def earned (g : A → Z → ℝ) (x : S) :=
  ∑ a, ∑ i ∈ visits T a x, g a (T.obs i x)

omit [Fintype A] in
theorem real_paid (p : Draws T μ P) (a : A) (hc : counts T μ a ≠ ∞)
    {g : Z → ℝ} (hg : Measurable g) (hi : Integrable g (P a)) (hn : ∀ z, 0 ≤ g z) :
    Integrable (fun x => ∑ i ∈ visits T a x, g (T.obs i x)) μ ∧
      (∫ x, ∑ i ∈ visits T a x, g (T.obs i x) ∂μ) =
        (counts T μ a).toReal * ∫ z, g z ∂P a := by
  let b := fun z => ENNReal.ofReal (g z)
  have hm := paid_meas T a hg.ennreal_ofReal
  have he (x) : (paid T a b x).toReal = ∑ i ∈ visits T a x, g (T.obs i x) := by
    rw [paid_fin,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (hn _)
  have h := wald T p a hg.ennreal_ofReal
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)] at h
  have hf : (∫⁻ x, paid T a b x ∂μ) ≠ ∞ := h ▸ ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  simp_rw [← he]
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,?_⟩
  have hb (x) : paid T a b x ≠ ∞ := by
    rw [paid_fin]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  rw [integral_toReal hm.aemeasurable (Eventually.of_forall fun x => (hb x).lt_top),h,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg hn)]

end
end RenewalQEC.Sequential.Transcript
