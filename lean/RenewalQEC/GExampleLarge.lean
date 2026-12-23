import RenewalQEC.GPreciseBoxes

/-! # G.1. Checked pair enclosure for w = 0.75 -/
namespace RenewalQEC.Distance.OneRecord.Numerical
noncomputable section
open Real Finset Interval SuppG
open Narrow (B)
variable {x y a b c d e f v w : ℝ}


def μLarge := four 0.375573375739454600 0.520488672116368710 0.095228309216967895 0.008709642927208795
def lLarge := four 1.977052609538578277 (-1.792956602178810913) (-0.094465741143153086) (-1.178717961957104200)
def rLarge := four (-2.818476007834540762) 1.678175858997093227 (-0.347687122274845105) 0.945547058078367220

set_option maxHeartbeats 6500000 in
theorem leftLarge (i : Boundary) : Score (μLarge i) (A 2 0.03 0.03 i) (lLarge i) := by
  rw [atoms]
  rcases i with ⟨_|_,_|_⟩ <;> apply score_check box0 <;>
    norm_num [μLarge,lLarge,tol,four,edgePair,upper,lower,Numerical.mid,rem,sum_range_succ,Nat.factorial]

set_option maxHeartbeats 6500000 in
theorem rightLarge (i : Boundary) :
    Score (μLarge i) (A 2 0.03 0.75 (toggle true i)) (rLarge i) := by
  rw [atoms]
  rcases i with ⟨_|_,_|_⟩ <;> apply score_check box2 <;>
    norm_num [μLarge,rLarge,tol,four,edgePair,toggle,upper,lower,Numerical.mid,rem,sum_range_succ,Nat.factorial]

theorem testLarge : Test 0.75 μLarge lLarge rLarge :=
  ⟨by constructor <;> norm_num,by rintro ⟨_|_,_|_⟩ <;> norm_num [μLarge,four],
   by norm_num [μLarge,four,Fintype.sum_prod_type],leftLarge,rightLarge⟩

set_option maxHeartbeats 1500000 in
theorem exampleLarge :
    0.81062 < pairBase 2 0.03 0.03 0.75 ∧ pairBase 2 0.03 0.03 0.75 < 0.81064 := by
  have hl : 0.81062 < exp (-0.209948) := by
    refine lt_of_lt_of_le ?_ (taylor (x := (-0.209948)) (by norm_num)).1
    norm_num [lower,Numerical.mid,rem,sum_range_succ,Nat.factorial]
  have hu : exp (-0.209947) < 0.81064 := by
    refine lt_of_le_of_lt (taylor (x := (-0.209947)) (by norm_num)).2 ?_
    norm_num [upper,Numerical.mid,rem,sum_range_succ,Nat.factorial]
  refine ⟨hl.trans_le (testLarge.below ?_ ?_),
    lt_of_le_of_lt (testLarge.above (t := 0.543950190301123741) (by constructor <;> norm_num) ?_) hu⟩
  · norm_num [μLarge,lLarge,tol,four,Fintype.sum_prod_type]
  · norm_num [μLarge,rLarge,tol,four,Fintype.sum_prod_type]
  · rintro ⟨_|_,_|_⟩ <;> norm_num [lLarge,rLarge,tol,four]

end
end RenewalQEC.Distance.OneRecord.Numerical
