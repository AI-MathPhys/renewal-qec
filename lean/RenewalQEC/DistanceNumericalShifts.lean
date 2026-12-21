import RenewalQEC.DistanceNumericalRate

/-! # F.4. Checking all even shifts at the given tilt
The two endpoint moments use a single square root. For either remaining
shift, the zero on the quiet word suffices after bounding the other ratios.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Numerical

def ν := sample x (0.03/4/0.94)
def R := markovRatio 2 0.94 0.03

theorem ν_pos (z : Boundary) : 0 < ν z :=
  sample_pos (by norm_num [x]) (by norm_num [x]) (by norm_num) (by norm_num) z

theorem ν_one : ∑ z, ν z = 1 := sample_one _ _

theorem pow_bounds :
    (0.94/0.03:ℝ)^t ≤ 1.001000501 ∧ (0.03/0.94:ℝ)^t ≤ 0.999000500 := by
  have hd : 0 < Real.log (0.94/0.03) := Real.log_pos (by norm_num)
  have he : ((0.94/0.03:ℝ)^t)^2 = x/(1-x) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    unfold t
    rw [show Real.log (0.94/0.03) * (Real.log (x/(1-x)) / (2 * Real.log (0.94/0.03)) * 2)
        = Real.log (x/(1-x)) by field_simp, Real.exp_log (by norm_num [x])]
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
    rw [he]
    norm_num [x]
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
    rw [show (0.03/0.94:ℝ) = (0.94/0.03)⁻¹ by norm_num,
      Real.inv_rpow (by norm_num), inv_pow, he]
    norm_num [x]

theorem coarse (z : Boundary) (i : Mask 2) : (R z i)^t ≤ 1.01 := by
  have hn : 0 ≤ R z i := div_nonneg
    (markov_nn (by norm_num) (by norm_num) _)
    (competitor_pos (by decide : 0 < 2) (by norm_num) (by norm_num) z).le
  have he : R z i ≤ (0.94/0.03:ℝ)^3 := by
    have hl : 0.0009 ≤ markov 2 0.94 0.03
        (flipSite (flat 2 true) (boundaryWord 2 z)) := by
      rw [first_flipped, markov_boundary (by decide) (by norm_num) (by norm_num)]
      rcases z with ⟨_ | _,_ | _⟩ <;> norm_num [bitMass]
    have hu (w : Site 2) : markov 2 0.94 0.03 w ≤ 1 := by
      unfold markov renewal site single
      split_ifs <;> norm_num
    unfold R markovRatio ratioAt
    rw [div_le_iff₀ (by linarith)]
    exact (hu _).trans (by linarith)
  refine (Real.rpow_le_rpow hn he t_bounds.2.1.le).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (↑(3:ℕ) : ℝ),
    Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact (pow_le_pow_left₀ (by positivity) pow_bounds.1 3).trans (by norm_num)

theorem quiet_gap (i : Mask 2) (h0 : i ≠ flat 2 false) (h1 : i ≠ flat 2 true) :
    R (false,false) i = 0 := by
  have he : mx (flat 2 false) i = i := by funext j; simp [mx,flat]
  simp [R,markovRatio,ratioAt,boundaryWord,he,markov,renewal,site,h0,h1]

theorem moment (i : Mask 2) : ∑ z, ν z * (R z i)^t ≤ m := by
  have h := classify_even (by decide : 0 < 2) (by norm_num : (0:ℝ) < 0.03)
    (by norm_num : (0.03:ℝ) < 0.94) i
  rcases h with e | e | ⟨z,hz⟩
  · change (fun z => R z i) = _ at e
    simp only [show ∀ z, R z i = zeroShift 0.94 0.03 z from congrFun e]
    simp [ν,sample,bern,zeroShift,Fintype.sum_prod_type,m,x]
    norm_num at *
    linarith [pow_bounds.1,pow_bounds.2]
  · change (fun z => R z i) = _ at e
    simp only [show ∀ z, R z i = bothShift 0.94 0.03 z from congrFun e]
    simp [ν,sample,bern,bothShift,Fintype.sum_prod_type,m,x]
    norm_num at *
    linarith [pow_bounds.1,pow_bounds.2]
  · have hm0 : i ≠ flat 2 false := by
      intro hi
      subst i
      rw [markovRatio,ratioAt,(mx_const _).1,first_flipped] at hz
      change markov 2 0.94 0.03 (boundaryWord 2 z) / _ = 0 at hz
      rw [markov_boundary (by decide) (by norm_num) (by norm_num),
        markov_boundary (by decide) (by norm_num) (by norm_num)] at hz
      unfold bitMass at hz
      split_ifs at hz <;> norm_num at hz
    have hm1 : i ≠ flat 2 true := by
      intro hi
      subst i
      have hf : (mx (boundaryWord 2 z).1 (flat 2 true),(boundaryWord 2 z).2) =
          boundaryWord 2 (!z.1,!z.2) := by rcases z with ⟨_ | _,_ | _⟩ <;> rfl
      rw [markovRatio,ratioAt,hf,first_flipped,markov_boundary (by decide) (by norm_num)
        (by norm_num),markov_boundary (by decide) (by norm_num) (by norm_num)] at hz
      unfold bitMass at hz
      split_ifs at hz <;> norm_num at hz
    refine le_trans (b := ∑ z : Boundary, ν z * (if z = (false,false) then 0 else 1.01)) ?_ ?_
    · apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (ν_pos y).le
      split
      · subst y
        rw [quiet_gap _ hm0 hm1,Real.zero_rpow t_bounds.2.1.ne']
      · exact coarse y i
    · norm_num [ν,sample,bern,Fintype.sum_prod_type,m,x]

end Numerical
end
end RenewalQEC.Distance
