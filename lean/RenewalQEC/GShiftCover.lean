import RenewalQEC.GDisagreements

/-! # G.5. The trail union and parallel edges determine the actual row shift -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def parallel (z y : Ext m) := univ.filter fun i => z.2 i ≠ y.2 i

def rowShift (s : Support m) (e : Finset (Axis m)) : Errors m :=
  fun i => encode (cross s i * (if i ∈ e then -1 else 1))

theorem cross_unit (s : Support m) (i : Axis m) : cross s i ^ 2 = 1 := by
  rw [cross,← prod_pow]
  exact prod_eq_one fun u _ => by split <;> norm_num

theorem shift_sign (s : Support m) (e : Finset (Axis m)) (i : Axis m) :
    paritySign (rowShift s e i) = cross s i * (if i ∈ e then -1 else 1) := by
  refine decode ?_
  rw [mul_pow,cross_unit]
  split <;> norm_num

theorem cross_diff (z y : Ext m) (i : Axis m) :
    cross (differences z y) i =
      ∏ j, if j ≠ center m then paritySign (terminal z (i,j))*paritySign (terminal y (i,j))
        else 1 := by
  rw [cross,differences,prod_filter,Fintype.prod_prod_type,prod_eq_single_of_mem i (mem_univ _)]
  · refine prod_congr rfl fun j _ => ?_
    by_cases hj : j = center m
    · subst j; simp
    cases terminal z (i,j) <;> cases terminal y (i,j) <;> norm_num [hj,paritySign]
  intro k _ hk
  simp [hk]

theorem actual_shift (z y : Ext m) :
    (delta y).1 = (delta z).1+rowShift (differences z y) (parallel z y) := by
  funext i
  apply sign_inj
  have hd (u : Ext m) : paritySign ((delta u).1 i) = ∏ j, paritySign (terminal u (i,j)) :=
    extract_row (core u (empty m)) i
  change _ = paritySign ((delta z).1 i ^^ rowShift (differences z y) (parallel z y) i)
  rw [paritySign_xor,shift_sign,cross_diff]
  have he : paritySign ((delta z).1 i)*paritySign ((delta y).1 i) =
      (∏ j, if j ≠ center m then paritySign (terminal z (i,j))*paritySign (terminal y (i,j))
        else 1)*(if i ∈ parallel z y then (-1:ℝ) else 1) := by
    rw [hd,hd,← prod_mul_distrib]
    let d := if i ∈ parallel z y then (-1:ℝ) else 1
    have hh : (∏ j, if j = center m then d else 1) = d := by simp
    change _ = _ * d
    rw [← hh,← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j = center m
    · subst j
      simp only [terminal,core_center,empty,Bool.false_xor,d,parallel,mem_filter,
        mem_univ,true_and,ite_true,ne_eq,not_true_eq_false,ite_false,one_mul]
      cases z.2 i <;> cases y.2 i <;> norm_num [paritySign]
    simp [hj]
  rw [← he,← mul_assoc,paritySign_sq,one_mul]

theorem physical_cover {z y : Ext m} (h : fixed z = fixed y) :
    ∃ C : Family m, good C ∧ sites C ⊆ differences z y ∧
      (delta y).1 = (delta z).1 + rowShift (sites C) (parallel z y) := by
  obtain ⟨C,hC,hs,he⟩ := disjoint_cover _ (differences_off z y) (differences_balance h)
  refine ⟨C,hC,hs,?_⟩
  rw [actual_shift]
  congr 1
  funext i
  rw [rowShift,rowShift,he]

end
end RenewalQEC.Distance.Surface.Square.Column
