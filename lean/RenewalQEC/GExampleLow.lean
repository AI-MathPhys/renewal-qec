import RenewalQEC.GPreciseBoxes

/-! # G.1. Checked pair enclosure for w = 0.11461390630 -/
namespace RenewalQEC.Distance.OneRecord.Numerical
noncomputable section
open Real Finset Interval SuppG
open Narrow (B)
variable {x y a b c d e f v w : ℝ}


def μLow := four 0.471447416845803697 0.483849683568299008 0.030190028687733611 0.014512870898163684
def lLow := four 1.749698897019775977 (-1.719962765165354296) 1.054299828216296380 (-1.689323071510184400)
def rLow := four (-1.770940228222415182) 1.740843099957601692 (-1.067099020051707408) 1.709831440656214902

set_option maxHeartbeats 6500000 in
theorem leftLow (i : Boundary) : Score (μLow i) (A 2 0.03 0.03 i) (lLow i) := by
  rw [atoms]
  rcases i with ⟨_|_,_|_⟩ <;> apply score_check box0 <;>
    norm_num [μLow,lLow,tol,four,edgePair,upper,lower,Numerical.mid,rem,sum_range_succ,Nat.factorial]

set_option maxHeartbeats 6500000 in
theorem rightLow (i : Boundary) :
    Score (μLow i) (A 2 0.03 0.11461390630 (toggle true i)) (rLow i) := by
  rw [atoms]
  rcases i with ⟨_|_,_|_⟩ <;> apply score_check box3 <;>
    norm_num [μLow,rLow,tol,four,edgePair,toggle,upper,lower,Numerical.mid,rem,sum_range_succ,Nat.factorial]

theorem testLow : Test 0.11461390630 μLow lLow rLow :=
  ⟨by constructor <;> norm_num,by rintro ⟨_|_,_|_⟩ <;> norm_num [μLow,four],
   by norm_num [μLow,four,Fintype.sum_prod_type],leftLow,rightLow⟩

set_option maxHeartbeats 1500000 in
theorem exampleLow :
    1 < pairBase 2 0.03 0.03 0.11461390630 ∧ pairBase 2 0.03 0.03 0.11461390630 < 1.000000000001 := by
  have hl : 1 < exp 0.0000000000005 := by
    refine lt_of_lt_of_le ?_ (taylor (x := 0.0000000000005) (by norm_num)).1
    norm_num [lower,Numerical.mid,rem,sum_range_succ,Nat.factorial]
  have hu : exp 0.0000000000007 < 1.000000000001 := by
    refine lt_of_le_of_lt (taylor (x := 0.0000000000007) (by norm_num)).2 ?_
    norm_num [upper,Numerical.mid,rem,sum_range_succ,Nat.factorial]
  refine ⟨hl.trans_le (testLow.below ?_ ?_),
    lt_of_le_of_lt (testLow.above (t := 0.503016686807173677) (by constructor <;> norm_num) ?_) hu⟩
  · norm_num [μLow,lLow,tol,four,Fintype.sum_prod_type]
  · norm_num [μLow,rLow,tol,four,Fintype.sum_prod_type]
  · rintro ⟨_|_,_|_⟩ <;> norm_num [lLow,rLow,tol,four]

end
end RenewalQEC.Distance.OneRecord.Numerical
