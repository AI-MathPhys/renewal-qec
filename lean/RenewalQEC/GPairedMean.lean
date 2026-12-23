import RenewalQEC.GPaired

/-! # G.3. Rational expectations and a fixed test tilt -/
namespace RenewalQEC.Distance.OneRecord.Paired
noncomputable section
open Real Finset SuppG TwoRecords Interval Filter Topology
open Narrow (B taylor lower upper mid rem)

theorem mean_l : 0.0001234335 ≤ ∑ i, μ i*(l i-2*ε) := by
  norm_num [μ,l,ε,Fintype.sum_prod_type,Fintype.sum_option,dW,cW,dL,cL,five,four]

theorem mean_r : 0.0001234335 ≤ ∑ i, μ i*(r i-2*ε) := by
  norm_num [μ,r,ε,Fintype.sum_prod_type,Fintype.sum_option,dW,cW,dR,cR,five,four]

theorem test_bound (i : Pair) :
    τ*(l i+2*ε)+(1-τ)*(r i+2*ε) ≤ 0.000123457 := by
  have hd : τ*dL i.1+(1-τ)*dR i.1 ≤ 0.0004699843 := by
    rcases i.1 with ⟨_|_,_|_⟩ <;> norm_num [τ,dL,dR,four]
  have hc : τ*cL i.2+(1-τ)*cR i.2 ≤ -0.0003465286 := by
    rcases i.2 with _|⟨_|_,_|_⟩ <;> norm_num [τ,cL,cR,five,four]
  unfold l r ε
  linarith only [hd,hc]

theorem lower_decimal : 1.00012344 < exp 0.0001234335 := by
  refine lt_of_lt_of_le ?_ (taylor (x := 0.0001234335) (by norm_num)).1
  norm_num [lower,Narrow.mid,Narrow.rem,sum_range_succ,Nat.factorial]

theorem upper_decimal : exp 0.000123457 < 1.00012347 := by
  refine lt_of_le_of_lt (taylor (x := 0.000123457) (by norm_num)).2 ?_
  norm_num [upper,Narrow.mid,Narrow.rem,sum_range_succ,Nat.factorial]

end
end RenewalQEC.Distance.OneRecord.Paired
