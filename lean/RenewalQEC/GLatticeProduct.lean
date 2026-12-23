import RenewalQEC.GLatticeInterp

/-! # G.4–G.5. Product interpolation with every inactive coordinate pinned -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Lattice
noncomputable section
open Real Finset
variable {n : ℕ} {v w q r : ℝ}
open Arithmetic
open scoped Classical
variable {x : ℝ} {b : Bool}

abbrev Branch := Fin 3 → Bool
abbrev Point (n : ℕ) := Fin 3 → Fin (n+1)

variable {f : Fin 3 → ℝ} (P : ∀ i, AxisData n b (f i))

def prob (j : Branch) := ∏ i, (P i).prob (j i)
def corner (j : Branch) : Point n := fun i => (P i).idx (j i)

theorem prob_nn (j : Branch) : 0 ≤ prob P j := prod_nonneg fun i _ => (P i).nn _

theorem prob_one : ∑ j, prob P j = 1 := by
  rw [show (∑ j, prob P j) = ∏ i, ∑ j, (P i).prob j from
    (Fintype.prod_sum (fun i j => (P i).prob j)).symm]
  exact prod_eq_one fun i _ => (P i).one

theorem prob_mean (k : Fin 3) :
    ∑ j, prob P j * coord b (level (corner P j k)) = coord b (f k) := by
  let g (i : Fin 3) (e : Bool) :=
    (P i).prob e * (if k = i then coord b (level ((P i).idx e)) else 1)
  have he (j : Branch) : ∏ i, g i (j i) = prob P j * coord b (level (corner P j k)) := by
    unfold g
    rw [prod_mul_distrib,Fintype.prod_ite_eq]
    rfl
  have hs (i : Fin 3) : ∑ e, g i e = if k = i then coord b (f i) else 1 := by
    by_cases h : k = i
    · subst i
      simpa only [g,if_true] using (P k).mean
    simpa [g,h] using (P i).one
  simp_rw [← he]
  rw [← Fintype.prod_sum g]
  simp only [hs,Fintype.prod_ite_eq]

def vector (p : Point n) (u : Mask 2) : ℝ :=
  ∑ i, if masks i = u then level (p i) else 0

theorem vector_at (p : Point n) (i : Fin 3) : vector p (masks i) = level (p i) := by
  simp [vector,Integer.masks_inj.eq_iff]

theorem vector_off (p : Point n) (u : Mask 2) (hu : u ∉ Set.range masks) :
    vector p u = 0 := by
  exact sum_eq_zero fun i _ => if_neg (fun h => hu ⟨i,h⟩)

theorem vector_nn (p : Point n) (u : Mask 2) : 0 ≤ vector p u := by
  refine sum_nonneg fun i _ => ?_
  split
  · unfold level; positivity
  exact le_rfl

end
end RenewalQEC.Distance.Surface.Line.Grid.Lattice
