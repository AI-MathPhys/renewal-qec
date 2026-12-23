import RenewalQEC.GPairedBox

/-! # G.3. Rational log-score bounds for the left candidate -/
namespace RenewalQEC.Distance.OneRecord.Paired
noncomputable section
open Real Finset SuppG TwoRecords Interval Filter Topology
open Narrow (B taylor lower upper mid rem)

set_option maxHeartbeats 4500000 in
theorem deployment_L (i : Boundary) :
    dW i*exp (dL i-ε) ≤ A 2 0.03 0.03 i ∧
    A 2 0.03 0.03 i ≤ dW i*exp (dL i+ε) := by
  rw [TwoRecords.scaled leftJ]
  obtain ⟨ha,hb,hc,_⟩ := coords leftJ
  rw [ha,hb,hc]
  rcases i with ⟨_|_,_|_⟩ <;> apply score_check lo_box <;>
    norm_num [ε,dW,dL,four,edgePair,upper,lower,Narrow.mid,Narrow.rem,sum_range_succ,Nat.factorial]

set_option maxHeartbeats 5000000 in
theorem calibration_L (i : Letters) :
    cW i*exp (cL i-ε) ≤ Q 0.03 i ∧ Q 0.03 i ≤ cW i*exp (cL i+ε) := by
  rw [← div_one (Q 0.03 i)]
  rcases i with _|⟨_|_,_|_⟩ <;> apply score_check (B.cn 1) <;>
    norm_num [ε,cW,cL,Q,five,four,upper,lower,Narrow.mid,Narrow.rem,sum_range_succ,Nat.factorial]

end
end RenewalQEC.Distance.OneRecord.Paired
