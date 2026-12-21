import RenewalQEC.MethodsFrequencies

/-! # B.2. Tightness of the full empirical fluctuation by Chebyshev -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit

open MeasureTheory ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {b : Bool} {R : ℕ → Ω → Record}

def entry (b : Bool) (R : ℕ → Ω → Record) (y : Record) (i : ℕ) :=
  (fun r => deviation b r y) ∘ R i

theorem Shots.entry_mean (hs : Shots μ b R) (y : Record) (i : ℕ) :
    ∫ ω, entry b R y i ω ∂μ = 0 := by
  let f := fun r => deviation b r y
  refine ((hs.same i).comp (measurable_of_finite f)).integral_eq.trans
    ((hs.integral f).trans ?_)
  simp only [f,deviation,indicator,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,normalized]
  simp

theorem Shots.entry_lp (hs : Shots μ b R) (y : Record) (i : ℕ) :
    MemLp (entry b R y i) 2 μ := by
  let f := fun r => deviation b r y
  have h := (hs.same i).comp (measurable_of_finite f)
  refine MemLp.of_bound h.aemeasurable_fst.aestronglyMeasurable (∑ r, ‖f r‖) ?_
  exact Eventually.of_forall fun ω =>
    Finset.single_le_sum (fun z _ => norm_nonneg (f z)) (Finset.mem_univ (R i ω))

theorem Shots.chebyshev (hs : Shots μ b R) (y : Record) {n : ℕ} (hn : 0 < n)
    {M : ℝ} (hm : 0 < M) :
    μ.real {ω | M ≤ |fluctuation b R n ω y|} ≤ variance (entry b R y 0) μ / M^2 := by
  let X := entry b R y
  let S := ∑ i ∈ Finset.range n, X i
  have hl : MemLp S 2 μ := memLp_finsetSum' _ fun i _ => hs.entry_lp y i
  have he : (∫ ω, S ω ∂μ) = 0 := by
    simp only [S,Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hs.entry_lp y i).integrable (by norm_num)]
    simp [hs.entry_mean]
  have hv : variance S μ = n * variance (X 0) μ := by
    have hi := hs.indep.comp (fun _ => fun r => deviation b r y)
      (fun _ => measurable_of_finite _)
    have hv (i : ℕ) : variance (X i) μ = variance (X 0) μ :=
      ((hs.same i).comp (measurable_of_finite (fun r => deviation b r y))).variance_eq
    rw [IndepFun.variance_sum (X := X) (s := Finset.range n) (fun i _ => hs.entry_lp y i)
      (fun _ _ _ _ hij => hi.indepFun hij)]
    simp [hv]
  have h := meas_ge_le_variance_div_sq (hl.const_mul (step n)) hm
  rw [integral_const_mul,he,mul_zero,variance_const_mul,hv,step,inv_pow,
    Real.sq_sqrt (by positivity),inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)] at h
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at ht
  simpa only [Measure.real,fluctuation,step,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    S,X,entry,Function.comp_apply,sub_zero] using ht

theorem Shots.tight (hs : Shots μ b R) {ε : ℝ} (he : 0 < ε) :
    ∃ M > 0, ∀ n : ℕ, 0 < n → μ.real {ω | ¬ ‖fluctuation b R n ω‖ ≤ M} < ε := by
  let V := ∑ y, variance (entry b R y 0) μ
  have hv : 0 ≤ V := Finset.sum_nonneg fun _ _ => (variance_nonneg _ _)
  let M := √(V/ε + 1)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M,hm,fun n hn => ?_⟩
  let E := fun y => {ω | M ≤ |fluctuation b R n ω y|}
  have sub : {ω | ¬ ‖fluctuation b R n ω‖ ≤ M} ⊆ ⋃ y, E y := by
    intro ω hω
    by_contra hf
    apply hω
    rw [pi_norm_le_iff_of_nonneg hm.le]
    exact fun y => (not_le.mp (fun h => hf (Set.mem_iUnion.mpr ⟨y,
      show ω ∈ E y from by rwa [Real.norm_eq_abs] at h⟩))).le
  refine lt_of_le_of_lt ((measureReal_mono sub).trans
    ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun y _ => hs.chebyshev y hn hm))) ?_
  rw [← Finset.sum_div,div_lt_iff₀ (sq_pos_of_pos hm)]
  change V < ε * M^2
  rw [show M^2 = V/ε+1 from Real.sq_sqrt (by positivity),mul_add,mul_div_cancel₀ _ he.ne']
  linarith

end Fit
end
end RenewalQEC.Methods
