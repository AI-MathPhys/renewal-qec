import RenewalQEC.GGridReach

/-! # G.4–G.5. Row-only obligations for the full or reachable lattice -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Lattice
noncomputable section
open Real Finset
variable {n : ℕ} {v w q r : ℝ}
open Arithmetic
open scoped Classical
variable {x : ℝ} {b : Bool}

variable (hn : 0 < n) (hv : Valid v q r) (hw : Valid w q r)

def Lower (a : ℝ) : Prop :=
  ∃ z : State n r → ℝ, ∀ i ∈ (grid hn hv hw false).reachable (startNode n r),
    0 < z i ∧ a*z i ≤ (grid hn hv hw false).graph.step (1/2) z i

def Upper (a : ℝ) : Prop :=
  ∃ z : State n r → ℝ, ∀ i ∈ (grid hn hv hw true).reachable (startNode n r),
    0 < z i ∧ (grid hn hv hw true).graph.step (1/2) z i ≤ a*z i

def Sample (m : ℕ) (l u : ℝ) : Prop :=
  ∃ z : State n r → ℝ, ∀ i ∈ (grid hn hv hw false).reachable (startNode n r),
    0 < z i ∧ (grid hn hv hw false).graph.step ((m:ℝ)/256) z i / z i ∈ Set.Icc l u

theorem low {a : ℝ} (ha : 0 ≤ a) (h : Lower hn hv hw a) : Low v w q r (1/2) a := by
  obtain ⟨z,hz⟩ := h
  exact Mesh.reach_low _ (startNode n r) (grid_nodes hn hv hw false)
    (grid_ordinary hn hv hw) ha (z := z) (fun i hi => (hz i hi).1) (fun i hi => (hz i hi).2)

theorem high {a : ℝ} (ha : 0 ≤ a) (h : Upper hn hv hw a) : High v w q r a := by
  obtain ⟨z,hz⟩ := h
  exact Mesh.reach_high _ (startNode n r) (grid_nodes hn hv hw true)
    (grid_powered hn hv hw) (fun b => ⟨unit_eq hn hv b,unit_eq hn hw (!b)⟩)
    ha (z := z) (fun i hi => (hz i hi).1) (fun i hi => (hz i hi).2)

theorem samples {a b c : ℕ} {x y l u e f : ℝ}
    (h1 : Sample hn hv hw a x y) (h2 : Sample hn hv hw b l u) (h3 : Sample hn hv hw c e f) :
    ∃ (I J : Type) (_fi : Fintype I) (_ni : Nonempty I) (_fj : Fintype J) (M : Mesh I J),
      M.Nodes v w r ∧ M.Ordinary v w q r ∧
      Certificate.Raw M a x y ∧ Certificate.Raw M b l u ∧ Certificate.Raw M c e f := by
  let M := grid hn hv hw false
  let s := startNode n r
  have h {m : ℕ} {l u : ℝ} (ht : Sample hn hv hw m l u) :
      Certificate.Raw (M.reachableMesh s) m l u := by
    obtain ⟨z,hz⟩ := ht
    exact M.reach_raw s (z := z) (fun i hi => (hz i hi).1) (fun i hi => (hz i hi).2)
  exact ⟨M.reachable s,Choices,inferInstance,inferInstance,inferInstance,M.reachableMesh s,
    M.restricted_nodes _ (M.reach_closed s) (grid_nodes hn hv hw false),
    M.restricted_ordinary _ (M.reach_closed s) (grid_ordinary hn hv hw),h h1,h h2,h h3⟩

end
end RenewalQEC.Distance.Surface.Line.Grid.Lattice
