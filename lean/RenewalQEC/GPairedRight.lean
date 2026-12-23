import RenewalQEC.GPairedBox

/-! # G.3. Rational log-score bounds for the right candidate -/
namespace RenewalQEC.Distance.OneRecord.Paired
noncomputable section
open Real Finset SuppG TwoRecords Interval Filter Topology
open Narrow (B taylor lower upper mid rem)

set_option maxHeartbeats 4500000 in
theorem deployment_R (i : Boundary) :
    dW i*exp (dR i-ε) ≤ A 2 0.03 0.10 (toggle true i) ∧
    A 2 0.03 0.10 (toggle true i) ≤ dW i*exp (dR i+ε) := by
  rw [TwoRecords.scaled rightJ]
  obtain ⟨ha,hb,hc,_⟩ := coords rightJ
  rw [ha,hb,hc]
  rcases i with ⟨_|_,_|_⟩ <;> apply score_check hi_box <;>
    norm_num [ε,dW,dR,four,edgePair,toggle,upper,lower,Narrow.mid,Narrow.rem,sum_range_succ,Nat.factorial]

set_option maxHeartbeats 5000000 in
theorem calibration_R (i : Letters) :
    cW i*exp (cR i-ε) ≤ Q 0.10 i ∧ Q 0.10 i ≤ cW i*exp (cR i+ε) := by
  rw [← div_one (Q 0.10 i)]
  rcases i with _|⟨_|_,_|_⟩ <;> apply score_check (B.cn 1) <;>
    norm_num [ε,cW,cR,Q,five,four,upper,lower,Narrow.mid,Narrow.rem,sum_range_succ,Nat.factorial]

end
end RenewalQEC.Distance.OneRecord.Paired
