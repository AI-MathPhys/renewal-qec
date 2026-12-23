import RenewalQEC.GLatticeNode

/-! # G.4–G.5. Normalize by the largest coordinate and interpolate both other entries -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Lattice
noncomputable section
open Real Finset
variable {n : ℕ} {v w q r : ℝ}
open Arithmetic
open scoped Classical
variable {x : ℝ} {b : Bool}

structure Split (n : ℕ) (r : ℝ) (b pow : Bool) (x : Vec) where
  scale : ℝ
  pos : 0 < scale
  child : Branch → Side n r b
  weight : Branch → ℝ
  nn : ∀ j, 0 ≤ weight j
  one : ∑ j, weight j = 1
  mean : ∀ u, ∑ j, weight j * coord pow (vector (child j).val u) = coord pow (x u / scale)

def decompose (hn : 0 < n) (hv : Valid v q r) (pow : Bool) (p : Side n r b) (z : Symbol) :
    Split n r z.1 pow (forward v q r z (vector p.val)) := by
  let x := forward v q r z (vector p.val)
  have hx : ∀ u, 0 ≤ x u := forward_nn hv z (vector_nn _)
  have hi : ∃ u, 0 < vector p.val u := by
    obtain ⟨u,hu⟩ := vector_hit hn p
    exact ⟨u,hu.symm ▸ zero_lt_one⟩
  have hp (i) : 0 < x (masks i) ↔ Active r z.1 i := forward_pos hv (vector_nn _) hi z i
  let f := fun i => x (masks i)
  have hm := exists_max_image univ f univ_nonempty
  let k := Classical.choose hm
  have hk (i) : f i ≤ f k := (Classical.choose_spec hm).2 i (mem_univ _)
  have ha : 0 < f k := lt_of_lt_of_le ((hp 0).mpr (.inr (.inr (by decide)))) (hk 0)
  have hg (i) : f i/f k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (hx _) ha.le,(div_le_one ha).mpr (hk i)⟩
  let P := fun i => axis hn pow (hg i)
  have hc (j) : Good r z.1 (corner P j) := by
    refine ⟨⟨k,(P k).top (div_self ha.ne') _⟩,?_⟩
    intro i hh
    have he : f i = 0 := le_antisymm (le_of_not_gt (fun h => hh ((hp i).mp h))) (hx _)
    exact (P i).zero (by rw [he,zero_div]) _
  refine ⟨f k,ha,fun j => ⟨corner P j,hc j⟩,prob P,prob_nn P,prob_one P,?_⟩
  intro u
  by_cases hu : u ∈ Set.range masks
  · obtain ⟨i,rfl⟩ := hu
    simp only [vector_at]
    exact prob_mean P i
  simp [vector_off _ u hu,forward_missing _ _ _ _ _ u hu,coord]

end
end RenewalQEC.Distance.Surface.Line.Grid.Lattice
