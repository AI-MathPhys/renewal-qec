import RenewalQEC.GIdealEntry

/-! # G.4–G.5. Exact positive coordinates of the two oriented forward vectors -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Lattice
noncomputable section
open Real Finset
variable {n : ℕ} {v q r : ℝ}

def Active (r : ℝ) (b : Bool) (i : Fin 3) : Prop := 0 < r ∨ b = true ∨ i ≠ 1

theorem initial_active (hv : Valid v q r) (b : Bool) (i : Fin 3) :
    0 < initial v r b (masks i) ↔ Active r b i := by
  rw [initial,read_rows]
  have hl := hv.late.1
  have hu := sub_pos.mpr hv.late.2
  have hp := hv.source.1
  have h1 := sub_pos.mpr hv.source.2
  cases b <;> fin_cases i <;> norm_num [rows,Active] <;>
    first | positivity | exact mul_pos_iff_of_pos_right (by norm_num) | nlinarith

theorem initial_inactive (hv : Valid v q r) (b : Bool) (i : Fin 3)
    (h : ¬Active r b i) : initial v r b (masks i) = 0 :=
  le_antisymm (le_of_not_gt (fun ht => h ((initial_active hv b i).mp ht))) (initial_nn hv _ _)

theorem forward_pos (hv : Valid v q r) {x : Vec} (hx : ∀ i, 0 ≤ x i)
    (hi : ∃ i, 0 < x i) (z : Symbol) (i : Fin 3) :
    0 < forward v q r z x (masks i) ↔ Active r z.1 i := by
  constructor
  · intro hh
    by_contra hn
    simp [forward,initial_inactive hv z.1 i hn] at hh
  intro ha
  obtain ⟨j,hj⟩ := hi
  have hu : 0 < edge q z.2 j (masks i) := by
    apply prod_pos
    intro k _
    unfold bern
    split <;> linarith [hv.early.1,hv.early.2]
  exact lt_of_lt_of_le (mul_pos hj (mul_pos ((initial_active hv _ _).mpr ha) hu))
    (single_le_sum (f := fun u => x u * (initial v r z.1 (masks i) * edge q z.2 u (masks i)))
      (fun u _ => mul_nonneg (hx _) (mul_nonneg (initial_nn hv _ _)
        (edge_bounds hv.early _ _ _).1)) (mem_univ j))

theorem forward_missing (v q r : ℝ) (x : Vec) (z : Symbol) (u : Mask 2)
    (hu : u ∉ Set.range masks) : forward v q r z x u = 0 := by
  simp [forward,initial,missing_mask _ _ _ _ u hu]

theorem perfect_even (i : Fin 3) : Active 0 false i ↔ i = 0 ∨ i = 2 := by
  norm_num [Active]
  omega

theorem perfect_odd (i : Fin 3) : Active 0 true i := .inr (.inl rfl)

end
end RenewalQEC.Distance.Surface.Line.Grid.Lattice
