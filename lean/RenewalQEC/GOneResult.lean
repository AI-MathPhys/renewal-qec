import RenewalQEC.GTenResult
import RenewalQEC.GOneLeft
import RenewalQEC.GOneRight
import RenewalQEC.GOneCross

/-! # G.5. Unconditional localized upper sign at low recurrence -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
noncomputable section
open Real Finset Lattice
open scoped Classical
open Square Square.Column

theorem one_left : 0.353368047181 ≤ L 0.03 0.03 0.001 0 (1/2) := by
  have hp := lower left01_ready left01_ready (V := 30) (W := 30) (Q := 1000)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by decide) (by decide) (by decide) left01_mom left01_mom
    (by decide) (by decide) OneLeft_check
  norm_num at hp ⊢
  exact hp

theorem one_right : 0.341850392479 ≤ L 0.30 0.30 0.001 0 (1/2) := by
  have hp := lower right01_ready right01_ready (V := 300) (W := 300) (Q := 1000)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by decide) (by decide) (by decide) right01_mom right01_mom
    (by decide) (by decide) OneRight_check
  norm_num at hp ⊢
  exact hp

theorem one_cross : L 0.03 0.30 0.001 0 (1/2) ≤ 0.347195672005 := by
  have hp := upper cross01L_ready cross01R_ready (V := 30) (W := 300) (Q := 1000)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by decide) (by decide) (by decide) cross01L_mom cross01R_mom
    (by decide) OneCross_check
  norm_num at hp ⊢
  exact hp

theorem perfect_one : halfRatio 0.03 0.30 0.001 < 0.99917 := by
  refine ratio_lt ?_ ?_ ?_ ?_ ?_ one_left one_right one_cross <;> norm_num

theorem localized_one : exp (exampleGamma 0.30 0.001) < 0.99931 :=
  low_recurrence perfect_one


theorem via_growth (hb : 1.00028 < Line.B 0.03 0.30 0.008 0) :
    (exp (exampleGamma 0.30 0.001) < 0.99931 ∧ 1.00027 < exp (exampleGamma 0.30 0.008) ∧
      exp (exampleGamma 0.75 0.008) < 0.98801) ∧
    (∃ q ∈ Set.Ioo (0.001:ℝ) 0.008, exampleGamma 0.30 q = 0) ∧
    (∃ w ∈ Set.Ioo (0.30:ℝ) 0.75, exampleGamma w 0.008 = 0) :=
  remaining perfect_one hb

end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
