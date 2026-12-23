import RenewalQEC.GRawCrossings

/-! # G.4–G.5. Restoring both orientations of a same-law half-tilt mesh

The compressed input is stored in even, odd order. A true input bit swaps
the pair. A true output bit swaps the roles of the two normalizers. -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Fold
noncomputable section
open Real Finset
variable {I J : Type} {v q r a : ℝ}
variable (M : Mesh I J)

def reindex (b : Bool) : Symbol ≃ Symbol where
  toFun z := if b then reverse z else z
  invFun z := if b then reverse z else z
  left_inv z := by cases b <;> simp [reverse]
  right_inv z := by cases b <;> simp [reverse]

def expand : Mesh (I × Bool) J where
  x i := if i.2 then M.y i.1 else M.x i.1
  y i := if i.2 then M.x i.1 else M.y i.1
  orient i := i.2
  dest i z j := (M.dest i.1 (reindex i.2 z) j,z.1)
  A i z := if z.1 then M.B i.1 (reindex i.2 z) else M.A i.1 (reindex i.2 z)
  B i z := if z.1 then M.A i.1 (reindex i.2 z) else M.B i.1 (reindex i.2 z)
  d i z j := M.d i.1 (reindex i.2 z) j
  left i h := by split <;> first | apply M.left | apply M.right
  right i h := by split <;> first | apply M.left | apply M.right
  posA i z := by split <;> first | apply M.posA | apply M.posB
  posB i z := by split <;> first | apply M.posA | apply M.posB
  nn _ _ _ := M.nn _ _ _

structure Supported (v r : ℝ) : Prop where
  even : ∀ i h, M.x i h ≤ unitRow v r false h
  odd : ∀ i h, M.y i h ≤ unitRow v r true h
  left : ∀ i, 1 ≤ ∑ h, M.x i h
  right : ∀ i, 1 ≤ ∑ h, M.y i h

theorem nodes (h : Supported M v r) : (expand M).Nodes v v r := by
  constructor
  · rintro ⟨i,_|_⟩; exact h.even i; exact h.odd i
  · rintro ⟨i,_|_⟩; exact h.odd i; exact h.even i
  · rintro ⟨i,_|_⟩; exact h.left i; exact h.right i
  · rintro ⟨i,_|_⟩; exact h.right i; exact h.left i

theorem starts (h : ∃ i, M.x i = unitRow v r false ∧ M.y i = unitRow v r true) :
    (expand M).Starts v v r := by
  obtain ⟨i,hx,hy⟩ := h
  rintro (_|_)
  · exact ⟨(i,false),hx,hy⟩
  exact ⟨(i,true),hy,hx⟩

variable [Fintype J]

theorem row (z : I → ℝ) (i : I × Bool) :
    (expand M).graph.step (1/2) (fun k => z k.1) i = M.graph.step (1/2) z i.1 := by
  rw [Mesh.action,Mesh.action,← (reindex i.2).sum_comp
    (fun s => ∑ j, M.d i.1 s j * Surface.weight (1/2) (M.A i.1 s) (M.B i.1 s) * z (M.dest i.1 s j))]
  refine sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_
  cases hs : s.1 <;>
    simp only [expand,hs,Bool.false_eq_true,if_false,if_true,Surface.weight,show (1:ℝ)-1/2=1/2 by norm_num]
  ring

end
end RenewalQEC.Distance.Surface.Line.Grid.Fold
