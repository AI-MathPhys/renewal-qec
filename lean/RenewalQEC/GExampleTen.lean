import RenewalQEC.GPreciseBoxes

/-! # G.1. Checked pair enclosure for w = 0.10 -/
namespace RenewalQEC.Distance.OneRecord.Numerical
noncomputable section
open Real Finset Interval SuppG
open Narrow (B)
variable {x y a b c d e f v w : ℝ}


def μTen := four 0.473263368978408894 0.483983423804750198 0.028114692708424331 0.014638514508416577
def lTen := four 1.745854430763034678 (-1.720239135618655814) 1.125519210298605697 (-1.697943203041685032)
def rTen := four (-1.761233231440794238) 1.737267164341471992 (-1.135098081668125273) 1.714762772163076511

set_option maxHeartbeats 6500000 in
theorem leftTen (i : Boundary) : Score (μTen i) (A 2 0.03 0.03 i) (lTen i) := by
  rw [atoms]
  rcases i with ⟨_|_,_|_⟩ <;> apply score_check box0 <;>
    norm_num [μTen,lTen,tol,four,edgePair,upper,lower,Numerical.mid,rem,sum_range_succ,Nat.factorial]

set_option maxHeartbeats 6500000 in
theorem rightTen (i : Boundary) :
    Score (μTen i) (A 2 0.03 0.10 (toggle true i)) (rTen i) := by
  rw [atoms]
  rcases i with ⟨_|_,_|_⟩ <;> apply score_check box1 <;>
    norm_num [μTen,rTen,tol,four,edgePair,toggle,upper,lower,Numerical.mid,rem,sum_range_succ,Nat.factorial]

theorem testTen : Test 0.10 μTen lTen rTen :=
  ⟨by constructor <;> norm_num,by rintro ⟨_|_,_|_⟩ <;> norm_num [μTen,four],
   by norm_num [μTen,four,Fintype.sum_prod_type],leftTen,rightTen⟩

set_option maxHeartbeats 1500000 in
theorem exampleTen :
    1.00047009 < pairBase 2 0.03 0.03 0.10 ∧ pairBase 2 0.03 0.03 0.10 < 1.00047010 := by
  have hl : 1.00047009 < exp 0.0004699835 := by
    refine lt_of_lt_of_le ?_ (taylor (x := 0.0004699835) (by norm_num)).1
    norm_num [lower,Numerical.mid,rem,sum_range_succ,Nat.factorial]
  have hu : exp 0.0004699836 < 1.00047010 := by
    refine lt_of_le_of_lt (taylor (x := 0.0004699836) (by norm_num)).2 ?_
    norm_num [upper,Numerical.mid,rem,sum_range_succ,Nat.factorial]
  refine ⟨hl.trans_le (testTen.below ?_ ?_),
    lt_of_le_of_lt (testTen.above (t := 0.502326541186509218) (by constructor <;> norm_num) ?_) hu⟩
  · norm_num [μTen,lTen,tol,four,Fintype.sum_prod_type]
  · norm_num [μTen,rTen,tol,four,Fintype.sum_prod_type]
  · rintro ⟨_|_,_|_⟩ <;> norm_num [lTen,rTen,tol,four]

end
end RenewalQEC.Distance.OneRecord.Numerical
