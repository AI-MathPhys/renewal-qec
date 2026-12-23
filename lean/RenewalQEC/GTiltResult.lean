import RenewalQEC.GIdealGrowth
import RenewalQEC.GLateGrowth
import RenewalQEC.GTiltRisk

/-! # G.4–G.5. The physical signs, crossings and excess rates -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
noncomputable section
open Real Finset Cert
open scoped Classical
open Square Filter Topology

theorem square_signs :
    (exp (exampleGamma 0.30 0.001) < 0.99931 ∧ 1.00027 < exp (exampleGamma 0.30 0.008) ∧
      exp (exampleGamma 0.75 0.008) < 0.98801) ∧
    (∃ q ∈ Set.Ioo (0.001:ℝ) 0.008, exampleGamma 0.30 q = 0) ∧
    (∃ w ∈ Set.Ioo (0.30:ℝ) 0.75, exampleGamma w 0.008 = 0) :=
  via_growth Ideal_growth

theorem line_signs :
    exampleB 0.001 < 0.99851 ∧ exampleB 0.002 < 0.99993 ∧ 1.00017 < exampleB 0.008 ∧
    ∃ q ∈ Set.Ioo (0.002:ℝ) 0.008, exampleB q = 1 :=
  ⟨readOne_base,readTwo_base,Late_growth,via_noisy_growth Late_growth⟩

theorem square_risks :
    ∀ᶠ m : ℕ in atTop,
      excess m (1/10^16) 0.03 0.30 0.001 (1/10^20) < 0.99931^(side m) ∧
      1.00027^(side m) < excess m (1/10^16) 0.03 0.30 0.008 (1/10^20) ∧
      excess m (1/10^16) 0.03 0.75 0.008 (1/10^20) < 0.98801^(side m) := by
  obtain ⟨h₁,h₂,h₃⟩ := square_signs.1
  exact (square_upper (by constructor <;> norm_num) (by constructor <;> norm_num) h₁).and
    ((square_lower (by constructor <;> norm_num) (by constructor <;> norm_num)
      (by norm_num) h₂).and
      (square_upper (by constructor <;> norm_num) (by constructor <;> norm_num) h₃))

theorem line_risks :
    ∀ᶠ i : ℕ in atTop,
      risk i 0.03 0.50 0.001 0.008 < 0.99851^(i+1) ∧
      risk i 0.03 0.50 0.002 0.008 < 0.99993^(i+1) ∧
      1.00017^(i+1) < risk i 0.03 0.50 0.008 0.008 := by
  refine (line_upper ?_ ?_ readOne_base).and ((line_upper ?_ ?_ readTwo_base).and
    (Line.growth ?_ ?_ (by norm_num) Late_growth)) <;> constructor <;> norm_num


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
