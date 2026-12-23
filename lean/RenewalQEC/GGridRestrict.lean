import RenewalQEC.GLatticeRoot

/-! # G.4. Removing unreachable rows and arbitrary destinations of zero coefficients -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Mesh
noncomputable section
open Real Finset
open scoped Classical
variable {I J : Type} {v w q r t : ℝ}
variable (M : Mesh I J) (S : Set I)

def ClosedRows : Prop :=
  ∀ i ∈ S, ∀ s j, M.d i s j ≠ 0 → M.dest i s j ∈ S

variable (h : M.ClosedRows S)

def restrictTo (h : M.ClosedRows S) : Mesh S J where
  x i := M.x i
  y i := M.y i
  orient i := M.orient i
  A i := M.A i
  B i := M.B i
  d i := M.d i
  dest i s j := if he : M.d i s j = 0 then i else ⟨M.dest i s j,h i i.property s j he⟩
  left i := M.left i
  right i := M.right i
  posA i := M.posA i
  posB i := M.posB i
  nn i := M.nn i

theorem restricted_nodes (hs : M.Nodes v w r) : (M.restrictTo S h).Nodes v w r :=
  ⟨fun i => hs.domX i,fun i => hs.domY i,fun i => hs.sumX i,fun i => hs.sumY i⟩

def Includes (v w r : ℝ) : Prop :=
  ∀ b : Bool, ∃ i ∈ S, M.x i = unitRow v r b ∧ M.y i = unitRow w r (!b)

theorem restricted_starts (hs : M.Includes S v w r) : (M.restrictTo S h).Starts v w r := by
  intro b
  obtain ⟨i,hi,hx,hy⟩ := hs b
  exact ⟨⟨i,hi⟩,hx,hy⟩

variable [Fintype J]

theorem restricted_ordinary (hs : M.Ordinary v w q r) :
    (M.restrictTo S h).Ordinary v w q r := by
  constructor
  · intro i s u
    refine (hs.x i s u).trans (congrArg (M.A i s * ·) (sum_congr rfl fun j _ => ?_))
    by_cases he : M.d i s j = 0 <;> simp [restrictTo,he]
  intro i s u
  refine (hs.y i s u).trans (congrArg (M.B i s * ·) (sum_congr rfl fun j _ => ?_))
  by_cases he : M.d i s j = 0 <;> simp [restrictTo,he]

theorem restricted_powered (hs : M.Powered v w q r) :
    (M.restrictTo S h).Powered v w q r := by
  intro i s u k
  refine (hs i s u k).trans (sum_congr rfl fun j _ => ?_)
  by_cases he : M.d i s j = 0 <;> simp [restrictTo,he]

theorem restricted_row (z : I → ℝ) (i : S) :
    (M.restrictTo S h).graph.step t (fun k => z k) i = M.graph.step t z i := by
  rw [action,action]
  refine sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_
  by_cases he : M.d i s j = 0 <;> simp [restrictTo,he]

end
end RenewalQEC.Distance.Surface.Line.Grid.Mesh
