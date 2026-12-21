import RenewalQEC.MethodsPairSlope

/-! # A.6. Boundary records on a square-root readout path -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance Distance.LinearPair
namespace PairFloors


def changeAt (b : Bool) (x : Hist 2) (t : Time 2) (d : Bool) :=
  if degree x = 1 then amplitude 0 (recur b 0) x *
    deriv (fun u => emission u x (conflict t) d) 0 else 0

theorem reduced (b : Bool) (t : Time 2) (d : Bool) :
    HasDerivAt (scaled b t d)
      (∑ i : Time 2, changeAt b (selected i d) t d) 0 := by
  classical
  let S := Finset.univ.image (fun i : Time 2 => selected i d)
  have hi : Function.Injective (fun i : Time 2 => selected i d) := by
    intro i j h
    have hy := congrArg observe h
    simp only [(selected_record (by decide : 0 < 2) _ _).1,Prod.mk.injEq, and_true] at hy
    exact distinct 2 hy
  have hz : ∑ x ∈ S, changeAt b x t d = ∑ x, changeAt b x t d := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    unfold changeAt
    split
    · rename_i h
      have hn : ¬ ((observe x).2 = d ∧ (observe x).1.1 = (conflict t).1) := by
        intro he
        obtain ⟨i,_,hsel⟩ := competitor (by decide : 0 < 2) h (observe x).1 d
          (Prod.ext rfl he.1) (Or.inr he.2)
        exact hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hsel.symm⟩)
      simp [emission,hn]
    · rfl
  unfold S at hz
  rw [Finset.sum_image hi.injOn] at hz
  rw [hz]
  exact HasDerivAt.fun_sum (A := fun x => term b x t d) fun x _ => term_diff b x t d

def flow (t i : Time 2) : ℝ := if i = t then -4 else if i = 1 then 1 else 0

theorem channel (i t : Time 2) (ht : t = 0 ∨ t = Fin.last 2) (d : Bool) :
    HasDerivAt (fun u => emission u (selected i d) (conflict t) d) (flow t i) 0 := by
  have ha := hasDerivAt_id' (0 : ℝ)
  have hb := ha.const_sub 1
  simp only [emission,(selected_record (by decide : 0 < 2) i d).1,conflict,
    and_self, ↓reduceIte, readout,Fin.prod_univ_two]
  rcases ht with rfl | rfl <;> fin_cases i <;> norm_num [flow,stepMask,Fin.last,Fin.val_one]
  all_goals
    first
    | solve | convert (hb.mul hb).mul (hb.mul hb) using 1 <;> norm_num
    | simpa [Pi.mul_def] using (hb.mul hb).mul (ha.mul hb)
    | simpa [Pi.mul_def] using (hb.mul hb).mul (hb.mul ha)
    | simpa [Pi.mul_def] using (hb.mul hb).mul (ha.mul ha)

theorem mass_derivative (b : Bool) (t : Time 2) (ht : t = 0 ∨ t = Fin.last 2) (d : Bool) :
    HasDerivAt (scaled b t d)
      (if d then -3/2 else 1-4*(1-recur b 0)) 0 := by
  have h (i : Time 2) : changeAt b (selected i d) t d =
      (if d then 1/2 else rate (recur b 0) i) * flow t i := by
    rw [changeAt, if_pos (selected_record (by decide : 0 < 2) i d).2, (channel i t ht d).deriv]
    cases d <;> simp [amplitude,selected,siteOnly,pairOnly,factor,quietMass]
  have hr := reduced b t d
  simp_rw [h] at hr
  convert hr using 1
  rcases ht with rfl|rfl <;> cases d <;> norm_num [Fin.sum_univ_succ,flow,rate,
    show Fin.last 2 = (2:Fin 3) by decide,show (2:Fin 3) ≠ 1 by decide,
    show (1:Fin 3) ≠ 2 by decide,show (0:Fin 3) ≠ 2 by decide] <;> ring

end PairFloors
end
end RenewalQEC.Methods
