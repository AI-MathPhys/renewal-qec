import RenewalQEC.GGammaRecurrence
import RenewalQEC.GSigns

/-! # G.5. Physical continuity and conditional crossings at the specified background -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset

def exampleGamma (w q : ℝ) := gamma (1/10^16) 0.03 w q (1/10^20)

theorem tiny_bulk :
    valid (1/10^16) 0.03 ∧ (1/10^20:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧
    bulk (1/10^16) (1/10^20) < 1/2 ∧ rho (1/10^16) (1/10^20) < 1 := by
  refine ⟨valid_bulk (by norm_num) (by norm_num),by constructor <;> norm_num,
    by norm_num [bulk],?_⟩
  rw [rho,← lt_div_iff₀' (by norm_num : (0:ℝ) < 6),sqrt_lt' (by norm_num)]
  norm_num [bulk]

theorem example_continuous :
    ContinuousOn (exampleGamma 0.30) (Set.Icc 0.001 0.008) ∧
    ContinuousOn (fun w => exampleGamma w 0.008) (Set.Icc 0.30 0.75) := by
  obtain ⟨hp,hl,hh,hr⟩ := tiny_bulk
  have hv : (0.03:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hw : (0.30:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hq : (0.008:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have h : Params (1/10^16) 0.03 0.008 (1/10^20) := ⟨hp,hv,⟨hq.1.le,hq.2.le⟩,hl⟩
  refine ⟨gamma_q_cont hp hv hw hl hh hr (by norm_num) (by norm_num),?_⟩
  exact (gamma_w_cont (a := 0.03) (b := 0.75) h (by norm_num) (by norm_num)
    (by constructor <;> norm_num) hq hh hr).mono (Set.Icc_subset_Icc (by norm_num) le_rfl)

theorem physical_crossings
    (h : exp (exampleGamma 0.30 0.001) < 0.99931 ∧ 1.00027 < exp (exampleGamma 0.30 0.008) ∧
      exp (exampleGamma 0.75 0.008) < 0.98801) :
    (∃ q ∈ Set.Ioo (0.001:ℝ) 0.008, exampleGamma 0.30 q = 0) ∧
    (∃ w ∈ Set.Ioo (0.30:ℝ) 0.75, exampleGamma w 0.008 = 0) := by
  obtain ⟨hq,hw⟩ := example_continuous
  simpa only [exp_eq_one_iff] using crossings (fun w q => exp (exampleGamma w q))
    (continuous_exp.comp_continuousOn hq) (continuous_exp.comp_continuousOn hw) h

end
end RenewalQEC.Distance.Surface.Square
