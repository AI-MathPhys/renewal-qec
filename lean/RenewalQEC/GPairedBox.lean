import RenewalQEC.GPaired

/-! # G.3. Outward bounds for the two oracle bases and individual scores -/
namespace RenewalQEC.Distance.OneRecord.Paired
noncomputable section
open Real Finset SuppG TwoRecords Interval Filter Topology
open Narrow (B taylor lower upper mid rem)

def Score (a p h x : ℝ) := a*exp (x-ε) ≤ p/h ∧ p/h ≤ a*exp (x+ε)

theorem score_check {a p h x u v : ℝ} (hh : B u v h) (hu : 0 < u) (ha : 0 ≤ a)
    (hx : |(x-ε)/32| ≤ 1) (hy : |(x+ε)/32| ≤ 1)
    (hl : a*upper (x-ε)*v ≤ p) (hr : p ≤ a*lower (x+ε)*u) :
    Score a p h x := by
  have hp := hu.trans_le hh.1
  rw [Score,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (taylor hx).2 ha)
      hp.le).trans ((mul_le_mul_of_nonneg_left hh.2
        (mul_nonneg ha ((exp_pos _).le.trans (taylor hx).2))).trans hl)
  exact hr.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (taylor hy).1 ha)
    hu.le).trans (mul_le_mul_of_nonneg_left hh.1 (by positivity)))

theorem lo_box : B 0.3358558100097 0.3358558100121 (TwoRecords.H 0.03) := by
  have h0 : B 0.9544108130148 0.9544108130152 (U 0.03) := by
    unfold U
    apply (B.cn _).sqrt <;> norm_num
  have h1 : B 0.1705872210921 0.1705872210925 (R 0.03) := by
    unfold R
    apply (B.cn _).sqrt <;> norm_num
  have h2 : B 0.0299999999998 0.0300000000002 (V 0.03) := by
    unfold V
    apply (B.cn _).sqrt <;> norm_num
  exact (((B.cn 2).mul h1).mul (h0.add h2)).widen (by norm_num [min_def]) (by norm_num [max_def])

theorem hi_box : B 0.3320127385939 0.3320127385963 (TwoRecords.H 0.10) := by
  have h0 : B 0.9555103348471 0.9555103348475 (U 0.10) := by
    unfold U
    apply (B.cn _).sqrt <;> norm_num
  have h1 : B 0.1643167672513 0.1643167672517 (R 0.10) := by
    unfold R
    apply (B.cn _).sqrt <;> norm_num
  have h2 : B 0.0547722557503 0.0547722557507 (V 0.10) := by
    unfold V
    apply (B.cn _).sqrt <;> norm_num
  exact (((B.cn 2).mul h1).mul (h0.add h2)).widen (by norm_num [min_def]) (by norm_num [max_def])

end
end RenewalQEC.Distance.OneRecord.Paired
