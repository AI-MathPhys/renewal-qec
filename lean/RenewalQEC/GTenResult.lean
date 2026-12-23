import RenewalQEC.GCertTransfer
import RenewalQEC.GTenLeft
import RenewalQEC.GTenRight
import RenewalQEC.GTenCross

/-! # G.5. Unconditional localized upper sign at high recurrence -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
noncomputable section
open Real Finset Lattice
open scoped Classical
open Square Square.Column

theorem ten_left : 0.388171932673 ≤ L 0.03 0.03 0.008 0 (1/2) := by
  have hp := lower left10_ready left10_ready (V := 30) (W := 30) (Q := 125)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by decide) (by decide) (by decide) left10_mom left10_mom
    (by decide) (by decide) TenLeft_check
  norm_num at hp ⊢
  exact hp

theorem ten_right : 0.344539400603 ≤ L 0.75 0.75 0.008 0 (1/2) := by
  have hp := lower right10_ready right10_ready (V := 750) (W := 750) (Q := 125)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by decide) (by decide) (by decide) right10_mom right10_mom
    (by decide) (by decide) TenRight_check
  norm_num at hp ⊢
  exact hp

theorem ten_cross : L 0.03 0.75 0.008 0 (1/2) ≤ 0.361309674638 := by
  have hp := upper cross10L_ready cross10R_ready (V := 30) (W := 750) (Q := 125)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by decide) (by decide) (by decide) cross10L_mom cross10R_mom
    (by decide) TenCross_check
  norm_num at hp ⊢
  exact hp

theorem perfect_eight : halfRatio 0.03 0.75 0.008 < 0.988 := by
  refine ratio_lt ?_ ?_ ?_ ?_ ?_ ten_left ten_right ten_cross <;> norm_num

theorem localized_eight : exp (exampleGamma 0.75 0.008) < 0.98801 :=
  high_recurrence perfect_eight

theorem remaining (ha : halfRatio 0.03 0.30 0.001 < 0.99917)
    (hb : 1.00028 < Line.B 0.03 0.30 0.008 0) :
    (exp (exampleGamma 0.30 0.001) < 0.99931 ∧ 1.00027 < exp (exampleGamma 0.30 0.008) ∧
      exp (exampleGamma 0.75 0.008) < 0.98801) ∧
    (∃ q ∈ Set.Ioo (0.001:ℝ) 0.008, exampleGamma 0.30 q = 0) ∧
    (∃ w ∈ Set.Ioo (0.30:ℝ) 0.75, exampleGamma w 0.008 = 0) :=
  from_line_signs ha hb perfect_eight

end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
