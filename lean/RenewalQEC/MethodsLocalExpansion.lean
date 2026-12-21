import RenewalQEC.MethodsInfluence

/-! # B.2. Local expansion of one outcome of the likelihood

The direction may move with sample size. A second-order expansion of
the logarithm suffices because the first-order mass changes sum to zero.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit

variable {ι : Type} {l : Filter ι} {t : ι → ℝ} {x : ι → Param} {v : Param}

def delta (b : Bool) (y : Record) (s : ℝ) (u : Param) :=
  (cells (center b + s • u) y - cells (center b) y) / cells (center b) y

theorem derivative_path (f : Param → ℝ) (a : Param) (hf : DifferentiableAt ℝ f a)
    (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto x l (𝓝 v)) :
    Tendsto (fun i => (f (a+t i • x i) - f a) / t i) l (𝓝 (fderiv ℝ f a v)) := by
  have h0 := ht.mono_right nhdsWithin_le_nhds
  have hs := h0.smul hx
  rw [zero_smul] at hs
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt).comp_tendsto hs
  have hb : Asymptotics.IsBigO l (fun i => t i • x i) t := by
    refine Asymptotics.IsBigO.of_bound (‖v‖+1) ?_
    filter_upwards [hx.norm.eventually_lt_const (show ‖v‖ < ‖v‖+1 by linarith)] with i hi
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)
  have he := (ho.trans_isBigO hb).tendsto_div_nhds_zero
  have h := he.add (((fderiv ℝ f a).continuous.tendsto v).comp hx)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
  have hp : 0 < t i := hi
  simp only [Function.comp_apply,map_smul,smul_eq_mul]
  field_simp
  ring

theorem delta_path (b : Bool) (y : Record)
    (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto x l (𝓝 v)) :
    Tendsto (fun i => delta b y (t i) (x i)/t i) l (𝓝 (gradient b y v)) := by
  have h := (derivative_path _ _ ((smooth_cell y).differentiable (by norm_num) (center b))
    ht hx).div_const (cells (center b) y)
  rw [cell_deriv,← score_value] at h
  exact h.congr fun i => div_right_comm _ _ _

theorem log_path {d : ι → ℝ} {g : ℝ} (ht : Tendsto t l (𝓝[>] 0))
    (hd : Tendsto (fun i => d i/t i) l (𝓝 g)) :
    Tendsto (fun i => (d i-Real.log (1+d i))/t i^2) l (𝓝 (g^2/2)) ∧
    Tendsto (fun i => Real.log (1+d i)/t i) l (𝓝 g) := by
  have h0 := ht.mono_right nhdsWithin_le_nhds
  have hz : Tendsto d l (𝓝 0) := by
    have h := hd.mul h0
    rw [mul_zero] at h
    exact h.congr' ((ht.eventually self_mem_nhdsWithin).mono fun i hi =>
      div_mul_cancel₀ _ (show 0 < t i from hi).ne')
  have hq := (((hd.pow 2).mul hz.abs).div (hz.abs.const_sub 1) (by norm_num))
  rw [abs_zero,mul_zero,zero_div] at hq
  have he : Tendsto (fun i => (d i-Real.log (1+d i))/t i^2 - (d i/t i)^2/2) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (f := fun i => |(d i-Real.log (1+d i))/t i^2 - (d i/t i)^2/2|)
      (Eventually.of_forall fun _ => abs_nonneg _) ?_ hq
    filter_upwards [hz.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 1),
      ht.eventually self_mem_nhdsWithin] with i hi hti
    have hp : 0 < t i := hti
    have ha := Real.abs_log_sub_add_sum_range_le (x := -d i) (by rwa [abs_neg]) 2
    norm_num [Finset.sum_range_succ,sub_neg_eq_add] at ha
    have h1 := div_le_div_of_nonneg_right ha (sq_nonneg (t i))
    rw [← abs_of_nonneg (sq_nonneg (t i))] at h1
    rw [← abs_div] at h1
    refine le_trans (le_of_eq ?_) (le_trans h1 (le_of_eq ?_))
    · rw [← abs_neg]
      congr 1
      ring
    · rw [abs_of_nonneg (sq_nonneg (t i))]
      simp only [Pi.div_apply,div_pow]
      rw [show |d i|^3 = d i^2 * |d i| by rw [pow_succ,sq_abs]]
      ring
  have hl := he.add ((hd.pow 2).div_const 2)
  rw [zero_add] at hl
  have h2 := hl.congr (f₂ := fun i => (d i-Real.log (1+d i))/t i^2) (fun _ => sub_add_cancel _ _)
  refine ⟨h2,?_⟩
  have hs := hd.sub (h2.mul h0)
  rw [mul_zero,sub_zero] at hs
  refine hs.congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
  have hp : 0 < t i := hi
  field_simp
  ring

end Fit
end
end RenewalQEC.Methods
