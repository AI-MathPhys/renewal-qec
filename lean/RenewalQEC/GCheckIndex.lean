import RenewalQEC.GCheckAxis

/-! # G.4. Checking a nonconstant test vector on the physical mesh -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Check
noncomputable section
open Real Finset
variable {A B D m S l u x y a b : ℕ} {t : ℝ}
open Lattice
open scoped Classical
variable {V W R Q n : ℕ} {v w q r : ℝ} {b : Bool}

theorem index_mean {f : Fin 3 → ℝ} (P : ∀ i, AxisData n b (f i)) (k : Fin 3) :
    ∑ j, prob P j * ((corner P j k).val:ℝ) = indexMean (P k) := by
  let g (i : Fin 3) (e : Bool) :=
    (P i).prob e * (if k = i then (((P i).idx e).val:ℝ) else (1:ℝ))
  have he (j : Branch) : ∏ i, g i (j i) = prob P j * ((corner P j k).val:ℝ) := by
    unfold g
    rw [prod_mul_distrib,Fintype.prod_ite_eq]
    rfl
  have hs (i : Fin 3) : ∑ e, g i e = if k = i then indexMean (P i) else 1 := by
    by_cases h : k = i
    · subst i
      simp only [g,if_true,indexMean]
    simpa [g,h] using (P i).one
  simp_rw [← he]
  rw [← Fintype.prod_sum g]
  simp only [hs,Fintype.prod_ite_eq]

def indexVec (k : Fin 3) (i : State n r) : ℝ := 1 + (i.2.1.val k).val

theorem index_pos (k : Fin 3) (i : State n r) : 0 < indexVec k i := by
  unfold indexVec; positivity

theorem axis_eval (hn : 0 < n) (hv : Valid v q r) (pow : Bool) (p : Side n r b)
    (s : Symbol) (k : Fin 3) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (he : forward v q r s (vector p.val) (masks k) / (decompose hn hv pow p s).scale = x) :
    ∑ j, (decompose hn hv pow p s).weight j *
      (((decompose hn hv pow p s).child j).val k).val =
      indexMean (Lattice.axis hn pow hx) := by
  subst x
  let F := forward v q r s (vector p.val)
  let T := decompose hn hv pow p s
  have hg (j) : F (masks j)/T.scale ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (forward_nn hv s (vector_nn _) _) T.pos.le,(div_le_one T.pos).mpr
      (by obtain ⟨_,_,hm⟩ := scale_max hn hv pow p s;exact hm j)⟩
  exact index_mean (fun j => Lattice.axis hn pow (hg j)) k

theorem index_step (hn : 0 < n) (hv : Valid v q r) (hw : Valid w q r) (pow : Bool)
    (i : State n r) (s : Symbol) (k : Fin 3) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (he : forward v q r s (vector i.2.1.val) (masks k) / (grid hn hv hw pow).A i s = x) :
    ∑ j, (grid hn hv hw pow).d i s j * indexVec k ((grid hn hv hw pow).dest i s j) =
      1 + indexMean (Lattice.axis hn pow hx) := by
  simp only [indexVec,mul_add,mul_one,sum_add_distrib,grid_mass]
  congr 1
  rw [← axis_eval hn hv pow i.2.1 s k hx he,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp only [grid,← sum_mul,← mul_sum,Split.one,mul_one]

end
end RenewalQEC.Distance.Surface.Line.Grid.Check
