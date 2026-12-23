import RenewalQEC.GWordRule

/-! # C.4. Explicit calibration substitution penalty and the distance-255 check -/
namespace RenewalQEC.Distance.TwoRecords.Words
noncomputable section
open Real Finset Interval
open scoped Classical
variable {v w : ℝ} {m k : ℕ}


def errorBar (d : ℕ) := 34*((d:ℝ)+1)*0.85^d

theorem other_nn (hv : v ∈ J) (w : ℝ) (m : ℕ) : 0 ≤ other m v w :=
  (model.pos (Set.Ioo_subset_Ico_self (interiorJ hv)) m).le.trans (bayesRisk_le_risk _ _)

theorem scaled (hv : v ∈ J) (hw : w ∈ J) (m : ℕ) :
    2*0.57^(2*m+1)*other m v w ≤ 34*0.17*(0.85*0.313)^(2*m+1) := by
  let d := 2*m+1
  have ho := model.pos (Set.Ioo_subset_Ico_self (interiorJ hw)) m
  have h1 := (transfer hv hw m).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ho.le (oracle_cap hw m) 3) (by positivity))
  have ha : (0.57:ℝ)^4*1.14*0.345^3 ≤ (0.85*0.313)^4 := by norm_num
  have hb : (2:ℝ)^4*4^3 ≤ (34*0.17)^4 := by norm_num
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  calc
    _ = (2:ℝ)^4*4^3*(0.57^4*1.14*0.345^3)^d := by
      unfold d
      simp only [mul_pow,← pow_mul]
      ring
    _ ≤ (34*0.17:ℝ)^4*((0.85*0.313)^4)^d :=
      mul_le_mul hb (pow_le_pow_left₀ (by norm_num) ha d) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow (34*0.17),← pow_mul,← pow_mul,Nat.mul_comm 4 d]

theorem budget (hv : v ∈ J) (hw : w ∈ J) (hm : 1 ≤ m) :
    2*0.57^(2*m+1)*(other m v w / optRisk m v) ≤ errorBar (2*m+1) := by
  have hp : 0 < optRisk m v := model.pos (Set.Ioo_subset_Ico_self (interiorJ hv)) m
  rw [← mul_div_assoc,div_le_iff₀ hp]
  refine (scaled hv hw m).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (oracle_floor hv hm)
    (show 0 ≤ errorBar (2*m+1) by unfold errorBar;positivity))
  unfold errorBar
  rw [mul_pow]
  apply le_of_eq
  field_simp

theorem tiny {d : ℕ} (hd : 255 ≤ d) : errorBar d < 1/(10:ℝ)^14 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [errorBar]
  | succ d hd ih =>
    refine lt_of_le_of_lt ?_ ih
    have hx : 255 ≤ (d:ℝ) := by exact_mod_cast hd
    unfold errorBar
    rw [pow_succ,Nat.cast_succ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (pow_nonneg
      (by norm_num : (0:ℝ) ≤ 0.85) d),pow_nonneg (by norm_num : (0:ℝ) ≤ 0.85) d]

end
end RenewalQEC.Distance.TwoRecords.Words
