import RenewalQEC.GGridGrowth
import RenewalQEC.GSquareTransition

/-! # G.4 and G.5. The six finite certificate obligations for the examples -/
namespace RenewalQEC.Distance.Surface.Line.Grid
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ}
variable {v w q r t u a b c : ℝ}

open Square Square.Column

theorem line_from_rows
    (h₁ : Decays 0.03 0.50 0.001 0.008 0.99851)
    (h₂ : Decays 0.03 0.50 0.002 0.008 0.99993)
    (h₃ : Quoted) :
    exampleB 0.001 < 0.99851 ∧ exampleB 0.002 < 0.99993 ∧ 1.00017 < exampleB 0.008 ∧
      ∃ q ∈ Set.Ioo (0.002:ℝ) 0.008, exampleB q = 1 := by
  have h := quoted_growth h₃
  have hk := decay_base (by constructor <;> norm_num) (by constructor <;> norm_num) h₂
  exact ⟨decay_base (by constructor <;> norm_num) (by constructor <;> norm_num) h₁,hk,h,
    example_crossing hk h⟩

theorem square_from_rows
    (h₁ : Decays 0.03 0.30 0.001 0 0.99917)
    (h₂ : Samples 0.03 0.30 0.008 0 (129/256) (130/256) (131/256) 1.00028)
    (h₃ : Decays 0.03 0.75 0.008 0 0.988) :
    (exp (exampleGamma 0.30 0.001) < 0.99931 ∧ 1.00027 < exp (exampleGamma 0.30 0.008) ∧
      exp (exampleGamma 0.75 0.008) < 0.98801) ∧
    (∃ q ∈ Set.Ioo (0.001:ℝ) 0.008, exampleGamma 0.30 q = 0) ∧
    (∃ w ∈ Set.Ioo (0.30:ℝ) 0.75, exampleGamma w 0.008 = 0) := by
  exact from_line_signs
    (decay_ratio (by constructor <;> norm_num) (by constructor <;> norm_num) h₁)
    (growth_base (by constructor <;> norm_num) (by constructor <;> norm_num) h₂)
    (decay_ratio (by constructor <;> norm_num) (by constructor <;> norm_num) h₃)

end
end RenewalQEC.Distance.Surface.Line.Grid
