import RenewalQEC.MethodsLP
import RenewalQEC.MethodsAcquisition

/-! # C.2 and C.4. Binary ties and the tolerance used to declare near ties

Under a normalized generating law, symmetric splitting at every relative
near-tie costs at most half the tolerance in absolute risk. At zero
tolerance this is an exact posterior optimizer. This result is for
exact input tables and does not bound errors in computing the tables.
-/
namespace RenewalQEC.Methods
noncomputable section
namespace LP

variable {Y : Type} [Fintype Y]

def splitAt (ε : ℝ) (W : Y → Bool → ℝ) (y : Y) :=
  if |W y true - W y false| ≤ ε * (W y false + W y true) then (1:ℝ)/2
  else if W y false < W y true then 1 else 0

def symmetric (ε : ℝ) (W : Y → Bool → ℝ) : RandomizedDecoder Y Bool :=
  coin (splitAt ε W) (fun y => by
    unfold splitAt
    split_ifs <;> norm_num)

omit [Fintype Y] in
theorem split_loss (ε : ℝ) (W : Y → Bool → ℝ) (y : Y) :
    loss W (splitAt ε W) y = if |W y true - W y false| ≤ ε * (W y false + W y true)
      then |W y true - W y false| / 2 else 0 := by
  unfold loss splitAt
  rcases lt_or_ge (W y false) (W y true) with h|h
  · rw [max_eq_right h.le,abs_of_nonneg (sub_nonneg.mpr h.le),if_pos h]
    split <;> ring
  · rw [max_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),if_neg (not_lt.mpr h)]
    split <;> ring

theorem tolerance_bound {ε : ℝ} (hε : 0 ≤ ε) (W : Y → Bool → ℝ) (hw : ∀ y b, 0 ≤ W y b) :
    risk W (symmetric ε W) - bayesRisk W ≤ ε * (∑ y, ∑ b, W y b) / 2 := by
  rw [total,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  change loss W (splitAt ε W) y ≤ _
  rw [split_loss,Fintype.sum_bool,add_comm (W y true)]
  split
  · rename_i h; exact div_le_div_of_nonneg_right h (by norm_num)
  · exact div_nonneg (mul_nonneg hε (add_nonneg (hw _ _) (hw _ _))) (by norm_num)

theorem numerical_tie (W : Y → Bool → ℝ) (hw : ∀ y b, 0 ≤ W y b)
    (h : ∑ y, ∑ b, W y b = 1) :
    risk W (symmetric (1/10^13) W) - bayesRisk W ≤ 1/(2*10^13) := by
  have he := tolerance_bound (by norm_num : (0:ℝ) ≤ 1/10^13) W hw
  rw [h] at he
  norm_num at he ⊢
  exact he

theorem symmetric_optimal (W : Y → Bool → ℝ) :
    risk W (symmetric 0 W) = bayesRisk W := by
  apply sub_eq_zero.mp
  rw [total]
  refine Finset.sum_eq_zero fun y _ => ?_
  change loss W (splitAt 0 W) y = _
  rw [split_loss,zero_mul]
  split
  · rename_i h
    rw [le_antisymm h (abs_nonneg _),zero_div]
  · rfl

theorem posterior_optimal {Θ : Type} [Fintype Θ] (π : Θ → ℝ) (hp : ∀ i, 0 ≤ π i)
    (W : Θ → Y → Bool → ℝ) :
    let δ := symmetric 0 (Acquisition.meanMass π W)
    ∑ i, π i * (risk (W i) δ - bayesRisk (W i)) = Acquisition.regret π W :=
  (expected_bayes_regret_identity_nonneg π hp W _ (symmetric_optimal _)).1

end LP
end
end RenewalQEC.Methods
