import RenewalQEC.GOneResult
import RenewalQEC.GReadOneL
import RenewalQEC.GReadOneR
import RenewalQEC.GReadOneC
import RenewalQEC.GReadTwoL
import RenewalQEC.GReadTwoR
import RenewalQEC.GReadTwoC

/-! # G.4. Unconditional decay bounds with imperfect terminal readout -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
noncomputable section
open Real Finset Lattice
open scoped Classical

theorem at_half {v w q r a : ℝ} (hv : Valid v q r) (hw : Valid w q r)
    (h : L v w q r (1/2) / √(L v v q r (1/2)*L w w q r (1/2)) < a) :
    B v w q r < a := by
  obtain ⟨t,_,hm,he⟩ := base_at hv hw
  rw [he]
  refine lt_of_le_of_lt (hm (show (1/2:ℝ) ∈ rangeT by norm_num [rangeT])) ?_
  change ratio v w q r (1/2) < a
  rw [ratio,show (1:ℝ)-1/2=1/2 by norm_num,← sqrt_eq_rpow,← sqrt_eq_rpow,
    ← sqrt_mul (show 0 ≤ L v v q r (1/2) from (exp_pos _).le)]
  exact h

theorem readOne_left : 0.382078344307 ≤ L 0.03 0.03 0.001 0.008 (1/2) := by
  have hp := lower readOneL_ready readOneL_ready (V := 30) (W := 30) (Q := 1000)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by decide) (by decide) (by decide) readOneL_mom readOneL_mom
    (by decide) (by decide) ReadOneL_check
  norm_num at hp ⊢
  exact hp

theorem readOne_right : 0.344157039480 ≤ L 0.50 0.50 0.001 0.008 (1/2) := by
  have hp := lower readOneR_ready readOneR_ready (V := 500) (W := 500) (Q := 1000)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by decide) (by decide) (by decide) readOneR_mom readOneR_mom
    (by decide) (by decide) ReadOneR_check
  norm_num at hp ⊢
  exact hp

theorem readOne_cross : L 0.03 0.50 0.001 0.008 (1/2) ≤ 0.362030050100 := by
  have hp := upper readOneCL_ready readOneCR_ready (V := 30) (W := 500) (Q := 1000)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by decide) (by decide) (by decide) readOneCL_mom readOneCR_mom
    (by decide) ReadOneC_check
  norm_num at hp ⊢
  exact hp

theorem readOne_base : exampleB 0.001 < 0.99851 := by
  refine at_half (by constructor <;> norm_num) (by constructor <;> norm_num) ?_
  refine ratio_lt ?_ ?_ ?_ ?_ ?_ readOne_left readOne_right readOne_cross <;> norm_num

theorem readTwo_left : 0.386232773842 ≤ L 0.03 0.03 0.002 0.008 (1/2) := by
  have hp := lower readTwoL_ready readTwoL_ready (V := 30) (W := 30) (Q := 500)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by decide) (by decide) (by decide) readTwoL_mom readTwoL_mom
    (by decide) (by decide) ReadTwoL_check
  norm_num at hp ⊢
  exact hp

theorem readTwo_right : 0.349977825730 ≤ L 0.50 0.50 0.002 0.008 (1/2) := by
  have hp := lower readTwoR_ready readTwoR_ready (V := 500) (W := 500) (Q := 500)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by decide) (by decide) (by decide) readTwoR_mom readTwoR_mom
    (by decide) (by decide) ReadTwoR_check
  norm_num at hp ⊢
  exact hp

theorem readTwo_cross : L 0.03 0.50 0.002 0.008 (1/2) ≤ 0.367622621786 := by
  have hp := upper readTwoCL_ready readTwoCR_ready (V := 30) (W := 500) (Q := 500)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by decide) (by decide) (by decide) readTwoCL_mom readTwoCR_mom
    (by decide) ReadTwoC_check
  norm_num at hp ⊢
  exact hp

theorem readTwo_base : exampleB 0.002 < 0.99993 := by
  refine at_half (by constructor <;> norm_num) (by constructor <;> norm_num) ?_
  refine ratio_lt ?_ ?_ ?_ ?_ ?_ readTwo_left readTwo_right readTwo_cross <;> norm_num

theorem via_noisy_growth (h : 1.00017 < exampleB 0.008) :
    ∃ q ∈ Set.Ioo (0.002:ℝ) 0.008, exampleB q = 1 :=
  example_crossing readTwo_base h

end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
