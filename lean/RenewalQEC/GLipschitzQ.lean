import RenewalQEC.GUniformNoise
import Mathlib.Analysis.Calculus.MeanValue

/-! # G.5. Local Lipschitz estimates uniform in distance and tilt -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Filter Topology
variable {p v w r a b : ℝ}

theorem uniform_q (hp : valid p 0.03) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hl : r ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) (ha : 0 < a) (hb : b < 1/2) :
    ∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        |normLog m p v w r t y - normLog m p v w r t x| ≤ D*|y-x| := by
  obtain ⟨C,hC⟩ := uniform_mean hp hv hw hl hh hr
  have hb' : 0 < 1-b := by linarith
  let D := 4*((C:ℝ)+1)/(a*(1-b))
  refine ⟨D,by unfold D; positivity,fun m t ht x hx y hy => ?_⟩
  have h0 (q) (h : q ∈ Set.Icc a b) : Params p v q r :=
    ⟨hp,hv,⟨ha.le.trans h.1,by linarith [h.2]⟩,hl⟩
  have h1 (q) (h : q ∈ Set.Icc a b) : 0 < q := ha.trans_le h.1
  have h2 (q) (h : q ∈ Set.Icc a b) : 0 < 1-2*q := by linarith [h.2]
  have hd : 0 < (side m:ℝ) := by unfold side; positivity
  have he (q) (hq : q ∈ Set.Icc a b) : ‖deriv (normLog m p v w r t) q‖ ≤ D := by
    unfold normLog
    rw [Real.norm_eq_abs,deriv_div_const,abs_div,abs_of_pos hd]
    refine (physical_slope (h0 q hq) hw (h1 q hq) (h2 q hq) ht m).trans ?_
    have hx' := h1 q hq
    have hy' : 0 < 1-q := by linarith [hq.2]
    have hu := hC m q (h0 q hq).early t ht
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num :
      (0:ℝ) ≤ 4)) (by positivity)).trans ?_
    rw [show 4*(((C:ℝ)+1)*side m) / ((side m:ℝ)*q*(1-q)) =
        4*((C:ℝ)+1)/(q*(1-q)) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul hq.1 (sub_le_sub_left hq.2 _) hb'.le hx'.le)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun q hq => differentiable_q (h0 q hq) hw (h1 q hq) (h2 q hq) t m) he hx hy

theorem limit_q (hp : valid p 0.03) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hl : r ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) (ha : 0 < a) (hb : b < 1/2)
    (f : ℝ → ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ q ∈ Set.Icc a b,
      Tendsto (fun m => normLog m p v w r t q) atTop (𝓝 (f t q))) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |f t y-f t x| ≤ D*|y-x| := by
  obtain ⟨D,hD,he⟩ := uniform_q hp hv hw hl hh hr ha hb
  exact ⟨D,hD,fun t ht x hx y hy =>
    le_of_tendsto ((hf t ht y hy).sub (hf t ht x hx)).abs
      (Eventually.of_forall fun m => he m t ht x hx y hy)⟩

end
end RenewalQEC.Distance.Surface.Square
