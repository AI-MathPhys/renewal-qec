import RenewalQEC.GPreciseBoxes

/-! # G.1. Checked pair enclosure for w = 0.11461390631 -/
namespace RenewalQEC.Distance.OneRecord.Numerical
noncomputable section
open Real Finset Interval SuppG
open Narrow (B)
variable {x y a b c d e f v w : ℝ}


def μHigh := four 0.471447416844299915 0.483849683568510749 0.030190028689102858 0.014512870898086478
def lHigh := four 1.749698897022965690 (-1.719962765165791913) 1.054299828170942101 (-1.689323071504864570)
def rHigh := four (-1.770940228230684191) 1.740843099957328289 (-1.067099020009976454) 1.709831440650076009

set_option maxHeartbeats 6500000 in
theorem leftHigh (i : Boundary) : Score (μHigh i) (A 2 0.03 0.03 i) (lHigh i) := by
  rw [atoms]
  rcases i with ⟨_|_,_|_⟩ <;> apply score_check box0 <;>
    norm_num [μHigh,lHigh,tol,four,edgePair,upper,lower,Numerical.mid,rem,sum_range_succ,Nat.factorial]

set_option maxHeartbeats 6500000 in
theorem rightHigh (i : Boundary) :
    Score (μHigh i) (A 2 0.03 0.11461390631 (toggle true i)) (rHigh i) := by
  rw [atoms]
  rcases i with ⟨_|_,_|_⟩ <;> apply score_check box4 <;>
    norm_num [μHigh,rHigh,tol,four,edgePair,toggle,upper,lower,Numerical.mid,rem,sum_range_succ,Nat.factorial]

theorem testHigh : Test 0.11461390631 μHigh lHigh rHigh :=
  ⟨by constructor <;> norm_num,by rintro ⟨_|_,_|_⟩ <;> norm_num [μHigh,four],
   by norm_num [μHigh,four,Fintype.sum_prod_type],leftHigh,rightHigh⟩

set_option maxHeartbeats 1500000 in
theorem exampleHigh :
    0.999999999999 < pairBase 2 0.03 0.03 0.11461390631 ∧ pairBase 2 0.03 0.03 0.11461390631 < 1 := by
  have hl : 0.999999999999 < exp (-0.0000000000009) := by
    refine lt_of_lt_of_le ?_ (taylor (x := (-0.0000000000009)) (by norm_num)).1
    norm_num [lower,Numerical.mid,rem,sum_range_succ,Nat.factorial]
  have hu : exp (-0.0000000000007) < 1 := by
    refine lt_of_le_of_lt (taylor (x := (-0.0000000000007)) (by norm_num)).2 ?_
    norm_num [upper,Numerical.mid,rem,sum_range_succ,Nat.factorial]
  refine ⟨hl.trans_le (testHigh.below ?_ ?_),
    lt_of_le_of_lt (testHigh.above (t := 0.503016686807481504) (by constructor <;> norm_num) ?_) hu⟩
  · norm_num [μHigh,lHigh,tol,four,Fintype.sum_prod_type]
  · norm_num [μHigh,rHigh,tol,four,Fintype.sum_prod_type]
  · rintro ⟨_|_,_|_⟩ <;> norm_num [lHigh,rHigh,tol,four]

end
end RenewalQEC.Distance.OneRecord.Numerical
