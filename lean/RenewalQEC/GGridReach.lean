import RenewalQEC.GGridRestrict

/-! # G.4. Certificate tests only on the support reachable from the two starts -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Mesh
noncomputable section
open Real Finset
open scoped Classical
variable {I J : Type} {v w q r t : ℝ}
variable (M : Mesh I J) (S : Set I)

inductive Reached (M : Mesh I J) (s : Bool → I) : I → Prop
  | start (b : Bool) : Reached M s (s b)
  | step {i : I} (h : Reached M s i) (z : Symbol) (j : J) (he : M.d i z j ≠ 0) :
      Reached M s (M.dest i z j)

def reachable (s : Bool → I) := {i | M.Reached s i}

variable (s : Bool → I)

theorem reach_closed : M.ClosedRows (M.reachable s) :=
  fun _ hi z j he => Reached.step hi z j he

theorem reach_min (h : M.ClosedRows S) (hs : ∀ b, s b ∈ S) : M.reachable s ⊆ S := by
  intro i hi
  change M.Reached s i at hi
  induction hi with
  | start b => exact hs b
  | step _ z j he ih => exact h _ ih z j he

instance : Nonempty (M.reachable s) := ⟨⟨s false,Reached.start false⟩⟩

def reachableMesh : Mesh (M.reachable s) J :=
  M.restrictTo (M.reachable s) (M.reach_closed s)

theorem reach_starts (hs : ∀ b, M.x (s b) = unitRow v r b ∧ M.y (s b) = unitRow w r (!b)) :
    (M.reachableMesh s).Starts v w r := by
  exact M.restricted_starts _ (M.reach_closed s) (fun b => ⟨s b,Reached.start b,hs b⟩)

variable [Fintype J]

theorem reach_row (z : I → ℝ) (i : M.reachable s) :
    (M.reachableMesh s).graph.step t (fun k => z k) i = M.graph.step t z i :=
  M.restricted_row _ (M.reach_closed s) z i

theorem reach_raw {m : ℕ} {x y : ℝ} {z : I → ℝ}
    (hp : ∀ i ∈ M.reachable s, 0 < z i)
    (he : ∀ i ∈ M.reachable s, M.graph.step ((m:ℝ)/256) z i / z i ∈ Set.Icc x y) :
    Certificate.Raw (M.reachableMesh s) m x y := by
  refine ⟨fun i => z i,fun i => hp i i.property,fun i => ?_⟩
  rw [M.reach_row]
  exact he i i.property

variable [Fintype I]

theorem reach_low (hs : M.Nodes v w r) (hd : M.Ordinary v w q r)
    {a : ℝ} (ha : 0 ≤ a) {z : I → ℝ} (hp : ∀ i ∈ M.reachable s, 0 < z i)
    (he : ∀ i ∈ M.reachable s, a*z i ≤ M.graph.step t z i) : Low v w q r t a := by
  refine ⟨ha,M.reachable s,J,inferInstance,inferInstance,inferInstance,M.reachableMesh s,
    fun i => z i,M.restricted_nodes _ (M.reach_closed s) hs,
    M.restricted_ordinary _ (M.reach_closed s) hd,fun i => hp i i.property,fun i => ?_⟩
  rw [M.reach_row]
  exact he i i.property

theorem reach_high (hs : M.Nodes v w r) (hd : M.Powered v w q r)
    (hi : ∀ b, M.x (s b) = unitRow v r b ∧ M.y (s b) = unitRow w r (!b))
    {a : ℝ} (ha : 0 ≤ a) {z : I → ℝ} (hp : ∀ i ∈ M.reachable s, 0 < z i)
    (he : ∀ i ∈ M.reachable s, M.graph.step (1/2) z i ≤ a*z i) : High v w q r a := by
  refine ⟨ha,M.reachable s,J,inferInstance,inferInstance,inferInstance,M.reachableMesh s,
    fun i => z i,M.restricted_nodes _ (M.reach_closed s) hs,M.reach_starts s hi,
    M.restricted_powered _ (M.reach_closed s) hd,fun i => hp i i.property,fun i => ?_⟩
  rw [M.reach_row]
  exact he i i.property

end
end RenewalQEC.Distance.Surface.Line.Grid.Mesh
