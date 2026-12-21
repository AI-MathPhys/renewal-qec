import RenewalQEC.MethodsPairPolicy

/-! # A.6. Exact sum in the ambiguous terminal sector -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance Distance.LinearPair
namespace PairFloors


theorem read_sum (u : ℝ) (a : Mask 2) : ∑ z, readout u a z = 1 := by
  unfold readout
  rw [← Fintype.prod_sum (fun i b => if a i = b then 1-u else u)]
  apply Finset.prod_eq_one
  intro i _
  cases ha : a i <;> simp

theorem reduced_loss (b : Bool) {u : ℝ} (hu : 0 < u) (hs : u < 1/4) :
    ∑ y, LP.loss (approxTable b u) (chance u) y = ∑ z, regretCell b u z := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (false,true)]
  · rw [Fintype.sum_prod_type]
    simp_rw [cell b (show u ∈ Set.Icc (0:ℝ) 1 from ⟨hu.le,by linarith⟩), ← Finset.mul_sum]
    rw [← Finset.sum_mul, read_sum,one_mul]
  · intro s hs'
    exact Finset.sum_eq_zero fun _ _ => other b hu hs _ hs'

theorem middle_value (b : Bool) (u : ℝ) :
    contrast b u middle = if b then (1-3*u+2*u^2)/2 else (1-u^2)/2 := by
  cases b <;> norm_num [contrast,middle,readout,stepMask,Fin.prod_univ_two] <;> ring

theorem off_sign {u : ℝ} (hu : 0 < u) (hs : u < 1/4) (z : Mask 2) (hz : z ≠ middle) :
    0 ≤ contrast false u z ∧ contrast true u z ≤ 0 := by
  have hn : z 0 = true ∨ z 1 = false := by
    by_contra! h
    apply hz
    funext i
    fin_cases i <;> simp [middle,stepMask,h.1,h.2]
  cases h₀ : z 0 <;> cases h₁ : z 1
  all_goals try solve | simp [h₀,h₁] at hn
  all_goals norm_num [h₀,h₁,contrast,middle,stepMask,readout,Fin.prod_univ_two]
  all_goals try constructor
  all_goals nlinarith [mul_pos hu (show 0 < 1-4*u by linarith),sq_nonneg (1-2*u)]

theorem contrast_sum (b : Bool) (u : ℝ) :
    ∑ z, contrast b u z = if b then 0 else 3/2 := by
  cases b <;> norm_num [contrast,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_div,read_sum]

def mult (b : Bool) (u : ℝ) := if b then (1-u)/3-1 else (1-u)/3

theorem exact_cost (b : Bool) {u : ℝ} (hu : 0 < u) (hs : u < 1/4) :
    ∑ y, LP.loss (approxTable b u) (chance u) y =
      mult b u * ((if b then 0 else 3/2) - contrast b u middle) := by
  classical
  have h (z : Mask 2) :
      regretCell b u z = mult b u *
        (contrast b u z - if z = middle then contrast b u middle else 0) := by
    by_cases hz : z = middle
    · subst z
      have hp : 0 ≤ contrast b u middle := by
        rw [middle_value]; cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> nlinarith
      simp [regretCell,max_eq_right hp]
    · have he := off_sign hu hs z hz
      cases b
      · simp only [regretCell,if_neg hz,max_eq_right he.1,mult,Bool.false_eq_true,↓reduceIte]; ring
      · simp only [regretCell,if_neg hz,max_eq_left he.2,mult,↓reduceIte]; ring
  rw [reduced_loss b hu hs]
  simp_rw [h]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,contrast_sum]
  simp

theorem cost_bound (b : Bool) {u : ℝ} (hu : 0 < u) (hs : u < 1/4) :
    ∑ y, LP.loss (approxTable b u) (chance u) y ≤ 1/3-u/4 := by
  rw [exact_cost b hu hs,middle_value]
  cases b <;> norm_num [mult] <;> nlinarith [mul_pos hu (show 0 < 1-4*u by linarith),
    mul_pos (sq_pos_of_pos hu) (show 0 < 1-4*u by linarith),pow_pos hu 3]

end PairFloors
end
end RenewalQEC.Methods
