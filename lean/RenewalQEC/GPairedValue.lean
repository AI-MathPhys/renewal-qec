import RenewalQEC.GPairedLeft
import RenewalQEC.GPairedRight
import RenewalQEC.GPairedMean

/-! # G.3. Lower bound at every tilt and upper bound at the quoted tilt -/
namespace RenewalQEC.Distance.OneRecord.Paired
noncomputable section
open Real Finset SuppG TwoRecords Interval Filter Topology
open Narrow (B taylor lower upper mid rem)

theorem combine {a b x y p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a*exp (x-ε) ≤ p ∧ p ≤ a*exp (x+ε))
    (g : b*exp (y-ε) ≤ q ∧ q ≤ b*exp (y+ε)) :
    a*b*exp (x+y-2*ε) ≤ p*q ∧ p*q ≤ a*b*exp (x+y+2*ε) := by
  rw [show x+y-2*ε = (x-ε)+(y-ε) by ring,show x+y+2*ε = (x+ε)+(y+ε) by ring,
    exp_add,exp_add,mul_mul_mul_comm a b,mul_mul_mul_comm a b]
  have hp := (mul_nonneg ha (exp_pos _).le).trans h.1
  have hq := (mul_nonneg hb (exp_pos _).le).trans g.1
  exact ⟨mul_le_mul h.1 g.1 (by positivity) hp,mul_le_mul h.2 g.2 hq (by positivity)⟩

theorem dpos (i : Boundary) : 0 ≤ dW i := by
  rcases i with ⟨_|_,_|_⟩ <;> norm_num [dW,four]

theorem cpos (i : Letters) : 0 ≤ cW i := by
  rcases i with _|⟨_|_,_|_⟩ <;> norm_num [cW,five,four]

theorem lbox (i : Pair) :
    μ i*exp (l i-2*ε) ≤ left i ∧ left i ≤ μ i*exp (l i+2*ε) :=
  combine (dpos _) (cpos _) (deployment_L i.1) (calibration_L i.2)

theorem rbox (i : Pair) :
    μ i*exp (r i-2*ε) ≤ right i ∧ right i ≤ μ i*exp (r i+2*ε) :=
  combine (dpos _) (cpos _) (deployment_R i.1) (calibration_R i.2)

theorem all_tilts {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 1.00012344 < Φ t :=
  lower_decimal.trans_le (tilted_score (f := fun i => l i-2*ε) (g := fun i => r i-2*ε)
    (fun i => (weight_pos i).le) weight_one (fun i => (lbox i).1) (fun i => (rbox i).1)
    mean_l mean_r ht)

theorem test_value : Φ τ < 1.00012347 := by
  have h : 0 ≤ τ := by norm_num [τ]
  have g : 0 ≤ 1-τ := by norm_num [τ]
  refine lt_of_le_of_lt ?_ upper_decimal
  unfold Φ moment
  calc
    _ ≤ ∑ i, μ i*exp 0.000123457 := by
      refine sum_le_sum fun i _ => ?_
      have hp := weight_pos i
      have hh := mul_le_mul (rpow_le_rpow (left_pos i).le (lbox i).2 h)
        (rpow_le_rpow (right_pos i).le (rbox i).2 g)
        (rpow_nonneg (right_pos i).le _) (rpow_nonneg (by positivity) _)
      rw [mul_rpow hp.le (exp_pos _).le,mul_rpow hp.le (exp_pos _).le,
        mul_mul_mul_comm,← rpow_add hp,show τ+(1-τ)=1 by ring,rpow_one,
        ← exp_mul,← exp_mul,← exp_add,mul_comm (l i+2*ε),mul_comm (r i+2*ε)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (test_bound i)) hp.le)
    _ = _ := by rw [← sum_mul,weight_one,one_mul]

end
end RenewalQEC.Distance.OneRecord.Paired
