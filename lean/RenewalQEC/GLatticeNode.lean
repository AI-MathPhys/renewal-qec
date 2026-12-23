import RenewalQEC.GLatticeProduct

/-! # G.4–G.5. Finite oriented nodes and physical starts -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Lattice
noncomputable section
open Real Finset
variable {n : ℕ} {v w q r : ℝ}
open Arithmetic
open scoped Classical
variable {x : ℝ} {b : Bool}

def Good (r : ℝ) (b : Bool) (p : Point n) : Prop :=
  (∃ i, p i = Fin.last n) ∧ ∀ i, ¬Active r b i → p i = 0

abbrev Side (n : ℕ) (r : ℝ) (b : Bool) := {p : Point n // Good r b p}
abbrev State (n : ℕ) (r : ℝ) := Σ b : Bool, Side n r b × Side n r (!b)

def unitPoint (n : ℕ) (r : ℝ) (b : Bool) : Side n r b :=
  ⟨fun i => if Active r b i then Fin.last n else 0,
    ⟨0,if_pos (.inr (.inr (by decide)))⟩,fun i hi => if_neg hi⟩

def startNode (n : ℕ) (r : ℝ) (b : Bool) : State n r :=
  ⟨b,unitPoint n r b,unitPoint n r (!b)⟩

instance (n : ℕ) (r : ℝ) : Nonempty (State n r) := ⟨startNode n r false⟩

theorem unit_eq (hn : 0 < n) (hv : Valid v q r) (b : Bool) :
    vector (unitPoint n r b).val = unitRow v r b := by
  funext h
  by_cases hh : h ∈ Set.range masks
  · obtain ⟨i,rfl⟩ := hh
    simp only [vector_at,unitRow,initial_active hv]
    by_cases he : Active r b i <;> simp [unitPoint,he,level_top hn,level_zero]
  simp [vector_off _ _ hh,unitRow,initial,missing_mask _ _ _ _ h hh]

theorem vector_le (hn : 0 < n) (hv : Valid v q r) (p : Side n r b) (h : Mask 2) :
    vector p.val h ≤ unitRow v r b h := by
  by_cases hh : h ∈ Set.range masks
  · obtain ⟨i,rfl⟩ := hh
    simp only [vector_at,unitRow,initial_active hv]
    split
    · exact (level_mem hn _).2
    rename_i hi
    rw [p.property.2 i hi,level_zero]
  rw [vector_off _ _ hh,unitRow]
  split <;> norm_num

theorem vector_hit (hn : 0 < n) (p : Side n r b) :
    ∃ u, vector p.val u = 1 := by
  obtain ⟨i,hi⟩ := p.property.1
  exact ⟨masks i,by rw [vector_at,hi,level_top hn]⟩

theorem vector_mass (hn : 0 < n) (p : Side n r b) : 1 ≤ ∑ u, vector p.val u := by
  obtain ⟨i,hi⟩ := vector_hit hn p
  exact hi.ge.trans (single_le_sum (f := vector p.val) (fun x _ => vector_nn _ x) (mem_univ i))

end
end RenewalQEC.Distance.Surface.Line.Grid.Lattice
