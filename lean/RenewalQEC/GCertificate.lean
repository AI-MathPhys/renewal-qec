import RenewalQEC.GTwoBudget

/-! # G.3. A rational witness for one-record impossibility

The entries below are proposed lower log scores. Each is verified by
a rational Taylor upper bound. No decimal logarithms are trusted. -/
namespace RenewalQEC.Distance.OneRecord
noncomputable section
open Real Finset SuppG TwoRecords

def poly (x : ℝ) := (∑ j ∈ range 8, (x/4)^j/(j.factorial:ℝ)) +
  (x/4)^8*((9:ℝ)/(40320*8))

theorem check_exp {x a b : ℝ} (hx : |x/4| ≤ 1) (ha : 0 ≤ a)
    (h : a * poly x ^ 4 ≤ b) : a*exp x ≤ b := by
  have he := (le_abs_self _).trans (Real.exp_bound hx (by decide : 0 < 8))
  rw [Even.pow_abs (by decide : Even 8)] at he
  have hu : exp (x/4) ≤ poly x := by
    norm_num [Nat.factorial] at he
    unfold poly
    linarith only [he]
  refine le_trans ?_ h
  rw [show exp x = exp (x/4)^4 by rw [← exp_nat_mul]; norm_num; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hu _) ha

def four (a b c d : ℝ) (z : Boundary) : ℝ :=
  if z.2 then (if z.1 then d else c) else (if z.1 then b else a)

def witness := four 0.473263 0.483984 0.028115 0.014638

theorem witness_nn (z) : 0 ≤ witness z := by
  rcases z with ⟨_|_,_|_⟩ <;> norm_num [witness,four]

theorem witness_one : ∑ z, witness z = 1 := by
  norm_num [Fintype.sum_prod_type,witness,four]

theorem leftJ : (0.03:ℝ) ∈ J := by norm_num [J]
theorem rightJ : (0.10:ℝ) ∈ J := by norm_num [J]
theorem midJ : (0.059:ℝ) ∈ J := by norm_num [J]

def leftScore := four 1.745853 (-1.720242) 1.125507 (-1.69791)

theorem left_mean : 0.00046 ≤ ∑ z, witness z*leftScore z := by
  norm_num [Fintype.sum_prod_type,witness,four,leftScore]

theorem left_base : TwoRecords.H 0.03 ≤ 0.3358559 := by
  have hu : U 0.03 ≤ 0.95441082 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hr : R 0.03 ≤ 0.17058723 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hv : V 0.03 ≤ 0.03 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  unfold TwoRecords.H
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
    (add_le_add hu hv) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (by norm_num)) ?_
  norm_num

set_option maxHeartbeats 900000 in
theorem left_site (z) : witness z * exp (leftScore z) ≤ A 2 0.03 0.03 z := by
  rw [TwoRecords.scaled leftJ,le_div_iff₀ (H_pos leftJ)]
  refine (mul_le_mul_of_nonneg_left left_base
    (mul_nonneg (witness_nn _) (exp_pos _).le)).trans ?_
  obtain ⟨a,b,c,_⟩ := coords leftJ
  rw [a,b,c,mul_right_comm]
  rcases z with ⟨_|_,_|_⟩ <;>
    apply check_exp <;> norm_num [leftScore,witness,four,edgePair,toggle,poly,sum_range_succ,Nat.factorial]

def rightScore := four (-1.761234) 1.737264 (-1.135111) 1.714796

theorem right_mean : 0.00046 ≤ ∑ z, witness z*rightScore z := by
  norm_num [Fintype.sum_prod_type,witness,four,rightScore]

theorem right_base : TwoRecords.H 0.10 ≤ 0.3320128 := by
  have hu : U 0.10 ≤ 0.95551034 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hr : R 0.10 ≤ 0.16431677 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hv : V 0.10 ≤ 0.05477226 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  unfold TwoRecords.H
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
    (add_le_add hu hv) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (by norm_num)) ?_
  norm_num

set_option maxHeartbeats 900000 in
theorem right_site (z) : witness z * exp (rightScore z) ≤ (A 2 0.03 0.10 ∘ toggle true) z := by
  rw [Function.comp_apply]
  rw [TwoRecords.scaled rightJ,le_div_iff₀ (H_pos rightJ)]
  refine (mul_le_mul_of_nonneg_left right_base
    (mul_nonneg (witness_nn _) (exp_pos _).le)).trans ?_
  obtain ⟨a,b,c,_⟩ := coords rightJ
  rw [a,b,c,mul_right_comm]
  rcases z with ⟨_|_,_|_⟩ <;>
    apply check_exp <;> norm_num [rightScore,witness,four,edgePair,toggle,poly,sum_range_succ,Nat.factorial]

end
end RenewalQEC.Distance.OneRecord
