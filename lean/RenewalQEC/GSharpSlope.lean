import RenewalQEC.GExactCoordinates

/-! # G.3. The increasing ratio and endpoint certificate -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real

variable {v w : ℝ}


def slopeFactor (x : ℝ) := (coefA+coefB*x)^2/(4*(1+2*x^2))

theorem coef_range : 0 < coefA ∧ coefA ≤ 1.049 ∧ 6 ≤ coefB ∧ coefB ≤ 6.087 := by
  unfold coefA coefB
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by norm_num)];norm_num
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by norm_num)];norm_num
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by norm_num)];norm_num

theorem direction {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/3)) :
    0 < coefB-2*coefA*x ∧ 0 < coefA+coefB*x := by
  obtain ⟨ha,ha',hb,_⟩ := coef_range
  obtain ⟨hl,hu⟩ := hx
  constructor <;> nlinarith

theorem increasing_factor : StrictMonoOn slopeFactor (Set.Icc (0:ℝ) (1/3)) := by
  intro x hx y hy he
  obtain ⟨h1,h2⟩ := direction hx
  obtain ⟨h3,h4⟩ := direction hy
  rw [slopeFactor,slopeFactor,div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := mul_pos (sub_pos.mpr he) (add_pos (mul_pos h1 h4) (mul_pos h3 h2))
  linarith only [h]

theorem factor_bound : slopeFactor (1/3) < 1.94 ∧
    ∀ x ∈ Set.Icc (0:ℝ) (1/3), slopeFactor x < 1.94 := by
  have e : (1/3:ℝ) ∈ Set.Icc (0:ℝ) (1/3) := ⟨by norm_num,le_rfl⟩
  have h : slopeFactor (1/3) < 1.94 := by
    obtain ⟨_,ha,_,hb⟩ := coef_range
    rw [slopeFactor,div_lt_iff₀ (by norm_num : (0:ℝ) < 4*(1+2*(1/3:ℝ)^2))]
    nlinarith [(direction e).2]
  exact ⟨h,fun x hx => lt_of_le_of_lt (increasing_factor.monotoneOn hx e hx.2) h⟩

end
end RenewalQEC.Distance.TwoRecords
