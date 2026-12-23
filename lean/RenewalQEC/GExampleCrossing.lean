import RenewalQEC.GExampleTen
import RenewalQEC.GExampleLarge
import RenewalQEC.GExampleLow
import RenewalQEC.GExampleHigh
import RenewalQEC.GPairContinuity

/-! # G.1. A two-candidate crossing strictly above the interval cutoff -/
namespace RenewalQEC.Distance.OneRecord.Numerical
noncomputable section
open Real Finset Interval SuppG
open Narrow (B)
variable {x y a b c d e f v w : ℝ}


theorem interval_bound : 0.1103479 < cutoff 2 0.03 ∧ cutoff 2 0.03 < 0.1103480 := by
  have he := Transition.explicit_root TwoRecords.model.large
  let x := root (scale 2 0.03)
  have hx : 2 - 94/3*x - 94/3*x^2 = 0 := by
    rw [show (94:ℝ)/3 = scale 2 0.03 by norm_num [scale]]
    exact he.2
  have hn : 0 < x := TwoRecords.model.root_bounds.1
  have hl : 0.0602051296 ≤ x := by
    by_contra! ht
    nlinarith [pow_le_pow_left₀ hn.le ht.le 2]
  have hu : x ≤ 0.0602051297 := by
    by_contra! ht
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.0602051297) ht.le 2]
  have hp : 0 < (1+x)^2 := by positivity
  change 0.1103479 < 1-1/(1+x)^2 ∧ 1-1/(1+x)^2 < 0.1103480
  constructor
  · rw [lt_sub_comm,div_lt_iff₀ hp]
    nlinarith
  · rw [sub_lt_comm,lt_div_iff₀ hp]
    nlinarith

theorem crossing : ∃ w ∈ Set.Ioo (0.11461390630:ℝ) 0.11461390631,
    pairBase 2 0.03 0.03 w = 1 ∧ cutoff 2 0.03 < w := by
  have hc : ContinuousOn (pairBase 2 0.03 0.03) (Set.Icc 0.11461390630 0.11461390631) := by
    rw [continuousOn_iff_continuous_restrict]
    refine pair_continuous TwoRecords.model (v := fun _ => 0.03)
      (w := fun x : Set.Icc (0.11461390630:ℝ) 0.11461390631 => x.val)
      (fun _ => by constructor <;> norm_num) ?_
      continuous_const continuous_subtype_val
    exact fun x => ⟨by linarith [x.property.1],by linarith [x.property.2]⟩
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc' (by norm_num : (0.11461390630:ℝ) ≤ 0.11461390631)
    hc (show (1:ℝ) ∈ Set.Icc (pairBase 2 0.03 0.03 0.11461390631)
      (pairBase 2 0.03 0.03 0.11461390630) from ⟨exampleHigh.2.le,exampleLow.1.le⟩)
  exact ⟨w,⟨lt_of_le_of_ne hw.1 (by rintro rfl; exact exampleLow.1.ne he.symm),
    lt_of_le_of_ne hw.2 (by rintro rfl; exact exampleHigh.2.ne he)⟩,
    he,by linarith [interval_bound.2,hw.1]⟩

end
end RenewalQEC.Distance.OneRecord.Numerical
