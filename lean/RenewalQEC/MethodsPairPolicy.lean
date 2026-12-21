import RenewalQEC.MethodsPairApprox

/-! # A.6. A common rule for all 64 records

Use the interior singleton decision if the second check looks like an
interior step. Use the tilted coin on every other second-check mask
in the ambiguous terminal sector. Elsewhere use the terminal decision.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance Distance.LinearPair
namespace PairFloors


def middle : Mask 2 := stepMask 2 1

def chance (u : ℝ) (y : Rec 2) :=
  if y.1 = (false,true) then (if y.2.2 = middle then 0 else (1-u)/3)
  else if canLose y then 0 else 1

theorem valid {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (y : Rec 2) :
    chance u y ∈ Set.Icc (0:ℝ) 1 := by
  unfold chance
  split_ifs <;> constructor <;> linarith [hu.1,hu.2]

def contrast (b : Bool) (u : ℝ) (z : Mask 2) :=
  let e := readout u (stepMask 2 0) z + readout u (stepMask 2 2) z
  let m := readout u middle z
  if b then m/2-e/4 else m/2+e/2

theorem ambiguous (b : Bool) (u : ℝ) (w z : Mask 2) :
    let y : Rec 2 := ((false,true),(w,z))
    approxTable b u y false - approxTable b u y true =
      readout u (flat 2 false) w * contrast b u z := by
  intro y
  rw [one_sum _ _ _ _ (Or.inl rfl),one_sum _ _ _ _ (Or.inl rfl)]
  simp only [emission,(selected_record (by decide : 0 < 2) _ _).1,conflict,y,
    and_self,↓reduceIte]
  cases b <;> norm_num [contrast,wt,rate,recur,Fin.sum_univ_succ,middle,
    show Fin.last 2 = (2:Fin 3) by decide, show (1:Fin 3) ≠ 2 by decide] <;> ring

theorem other (b : Bool) {u : ℝ} (hu : 0 < u) (hs : u < 1/4)
    (y : Rec 2) (hy : y.1 ≠ (false,true)) :
    LP.loss (approxTable b u) (chance u) y = 0 := by
  have hz : approxTable b u y (canLose y) = 0 := by
    rw [one_sum _ _ _ _ (Or.inr rfl)]
    simp [emission,(selected_record (by decide : 0 < 2) _ _).1,conflict,Ne.symm hy]
  have hn (d : Bool) (hd : d ≠ canLose y) : 0 ≤ approxTable b u y d := by
    rw [approxTable,if_neg (not_or.mpr ⟨hy,hd⟩),normTable,pathTable]
    have h : 0 < recur b u ∧ recur b u < 1 := by
      cases b <;> simp [recur,abs_of_pos hu] <;> norm_num
      constructor <;> nlinarith
    exact div_nonneg (table_nn (by decide : 0 < 2) (by positivity)
      (by norm_num; nlinarith) h.1 h.2 ⟨hu.le,by linarith⟩ y d) (sq_nonneg _)
  rw [LP.loss, chance,if_neg hy]
  cases he : canLose y
  · rw [he] at hz
    rw [hz,max_eq_right (hn true (by simp [he]))]; simp
  · rw [he] at hz
    rw [hz,max_eq_left (hn false (by simp [he]))]; simp

def regretCell (b : Bool) (u : ℝ) (z : Mask 2) :=
  let t := if z = middle then 0 else (1-u)/3
  max 0 (contrast b u z) - (1-t)*contrast b u z

theorem cell (b : Bool) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (w z : Mask 2) :
    LP.loss (approxTable b u) (chance u) ((false,true),(w,z)) =
      readout u (flat 2 false) w * regretCell b u z := by
  have h := ambiguous b u w z
  dsimp only at h
  have hn := readout_nn hu (flat 2 false) w
  simp only [LP.loss,chance,if_true,regretCell]
  rcases le_total 0 (contrast b u z) with he|he
  · have hh := mul_nonneg hn he
    rw [max_eq_right he,max_eq_left (sub_nonneg.mp (h.symm ▸ hh))]
    linear_combination (if z = middle then 0 else (1-u)/3) * h
  · have hh := mul_nonpos_of_nonneg_of_nonpos hn he
    rw [max_eq_left he,max_eq_right (sub_nonpos.mp (h.symm ▸ hh))]
    linear_combination - (1-(if z = middle then 0 else (1-u)/3)) * h

end PairFloors
end
end RenewalQEC.Methods
