import RenewalQEC.DistanceNumericalTilt

/-! # F.4. A rational bound on the fractional readout power
Keep the exponent 23000 symbolic throughout the comparison.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Numerical

def cutoff : ℝ := (1/10:ℝ)^23000

theorem cutoff_pos : 0 < cutoff := pow_pos (by norm_num : (0:ℝ) < 1/10) _

theorem cutoff_le : cutoff ≤ 0.0001 :=
  (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
    (by decide : 4 ≤ 23000)).trans (by norm_num)

theorem decimal_power : (1/10:ℝ)^((53:ℝ)/8) ≤ 0.00000024 := by
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [show ((53:ℝ)/8)*(↑(8:ℕ):ℝ) = ↑(53:ℕ) by norm_num, Real.rpow_natCast]
  norm_num

theorem fractional_small {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ cutoff) :
    (q/(1-q))^t ≤ 0.00000024 := by
  have hu := hq.trans cutoff_le
  have hw : q/(1-q) ≤ (1/10:ℝ)^22999 := by
    rw [div_le_iff₀ (by linarith)]
    refine hq.trans ?_
    change (1/10:ℝ)^(22999+1) ≤ _
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by norm_num) _)
  refine (Real.rpow_le_rpow (div_nonneg h0 (by linarith)) hw t_bounds.2.1.le).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/10)
    (by norm_num) (by simpa using t_bounds.1)).trans decimal_power

theorem moment_test {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ cutoff) :
    m * (1+(q/(1-q))^t)^2 < 1 := by
  have hu := hq.trans cutoff_le
  have hp : 0 ≤ (q/(1-q))^t := Real.rpow_nonneg (div_nonneg h0 (by linarith)) _
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (fractional_small h0 hq) 1) 2)
    (show 0 ≤ m by norm_num [m])) ?_
  norm_num [m]

theorem exponent_test {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ cutoff) :
    oracleRate 2 H q < cleanRate 2 a q := by
  have hu : q ≤ 0.00000001 := hq.trans ((pow_le_pow_of_le_one
    (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num) (by decide : 8 ≤ 23000)).trans (by norm_num))
  have he : Real.sqrt (q*(1-q)) ≤ 0.0001 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith⟩
  have hH : 0 ≤ H := by unfold H; positivity
  unfold oracleRate cleanRate a
  calc
    _ ≤ (0.33452:ℝ)*(1+2*0.0001)^2 := by gcongr; exact oracle_lt.le
    _ < (0.33527:ℝ)*(1-0.00000001)^2 := by norm_num
    _ ≤ _ := by gcongr

end Numerical
end
end RenewalQEC.Distance
