import RenewalQEC.MethodsTight

/-! # B.2. A single constrained maximum likelihood rule for both sources

Restrict to parameters assigning positive mass to every cell. On full
empirical tables every excluded zero likelihood loses to an interior
positive model. Both full support and attainment have probability tending
to one. Ties may be resolved by any fixed selection from the maximizers.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit

open MeasureTheory ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {b : Bool} {R : ℕ → Ω → Record}

def logLik (P : Table) (a : Param) := ∑ y, P y * Real.log (cells a y)
def maximizes (P : Table) (a : Param) :=
  admissible a ∧ ∀ z, admissible z → logLik P z ≤ logLik P a

theorem relative (b : Bool) (P : Table) {a : Param} (ha : admissible a) :
    contrast b P a = -2 * (logLik P a - logLik P (center b)) := by
  unfold contrast logLik
  rw [← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Real.log_div (ha.2 y).ne' (positive b y).ne',mul_sub]

theorem optimal_iff (b : Bool) (P : Table) (a : Param) :
    optimal b P a ↔ maximizes P a := by
  unfold optimal maximizes
  refine and_congr_right fun ha => forall_congr' fun z => forall_congr' fun hz => ?_
  rw [relative b P ha,relative b P hz]
  constructor <;> intro h <;> linarith only [h]

def selects (g : Table → Param) :=
  ∀ P, (∃ a, maximizes P a) → maximizes P (g P)

def mle (P : Table) : Param := by
  classical
  exact if h : ∃ a, maximizes P a then h.choose else center false

theorem mle_selects : selects mle := by
  intro P h
  rw [mle,dif_pos h]
  exact h.choose_spec

omit [IsProbabilityMeasure μ] in
theorem Shots.measurable_fit (hs : Shots μ b R) (g : Table → Param) (n : ℕ) :
    AEMeasurable (fun ω => g (observed R n ω)) μ := by
  let obs := fun ω (i : Fin n) => R i.val ω
  let F := fun (x : Fin n → Record) => g ((n:ℝ)⁻¹ • ∑ i, indicator (x i))
  have ho : AEMeasurable obs μ := aemeasurable_pi_lambda _ fun i => (hs.same i).aemeasurable_fst
  have he : (fun ω => g (observed R n ω)) = F ∘ obs := by
    funext ω
    simp only [observed,F,obs,Function.comp_apply]
    rw [Finset.sum_range]
  rw [he]
  exact (measurable_of_finite F).comp_aemeasurable ho

theorem Shots.transfer (hs : Shots μ b R) (A : ℕ → Set Ω)
    (h : ∀ M > 0, ∀ᶠ n in atTop, ∀ ω, ‖fluctuation b R n ω‖ ≤ M → ω ∉ A n) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨M,hm,ht⟩ := hs.tight he
  filter_upwards [h M hm,eventually_gt_atTop 0] with n hn hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact lt_of_le_of_lt (measureReal_mono fun ω hω hw => hn ω hw hω) (ht n hp)

theorem Shots.attainment (hs : Shots μ b R) :
    Tendsto (fun n => μ.real {ω | ¬ (full (observed R n ω) ∧
      ∃ a, maximizes (observed R n ω) a)}) atTop (𝓝 0) := by
  refine hs.transfer _ fun M _ => ?_
  filter_upwards [step_limit.eventually (attained b M),step_limit.eventually (full_frequencies b M),
    eventually_gt_atTop 0] with n ha hp hn
  intro ω hw hf
  apply hf
  rw [observed_eq b R hn]
  obtain ⟨a,h⟩ := ha _ hw
  exact ⟨hp _ hw,a,(optimal_iff _ _ _).mp h⟩

def estimate (g : Table → Param) (b : Bool) (R : ℕ → Ω → Record) (n : ℕ) (ω : Ω) : Param :=
  √(n:ℝ) • (g (observed R n ω) - center b)

theorem Shots.approximation (hs : Shots μ b R) {g : Table → Param} (hg : selects g) :
    TendstoInMeasure μ (estimate g b R - fun n => (exactMetric b).project ∘ coords ∘
      score (fun i => vector b ∘ R i) n) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε he
  refine hs.transfer _ fun M _ => ?_
  filter_upwards [step_limit.eventually (attained b M),step_limit.eventually (optimal_close b M he),
    eventually_gt_atTop 0] with n ha hc hn
  intro ω hw
  obtain ⟨a,h⟩ := ha _ hw
  have ht := (optimal_iff b _ _).mpr (hg _ ⟨a,(optimal_iff b _ _).mp h⟩)
  have hu := hc _ hw _ ht
  rw [← observed_eq b R hn,projected,fluctuation_score,scaled,step,inv_inv] at hu
  simp only [Pi.sub_apply,Pi.zero_apply,sub_zero,Function.comp_apply]
  exact not_le.mpr hu

end Fit
end
end RenewalQEC.Methods
