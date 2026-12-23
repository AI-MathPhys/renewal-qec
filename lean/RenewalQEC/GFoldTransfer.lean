import RenewalQEC.GFold

/-! # G.4–G.5. Interpolation identities and transfer for compressed rows -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Fold
noncomputable section
open Real Finset
variable {I J : Type} {v q r a : ℝ}
variable (M : Mesh I J)

variable [Fintype J]

def leftVec (i : I) (b : Bool) := if b then M.y i else M.x i
def rightVec (i : I) (b : Bool) := if b then M.x i else M.y i

structure Linear (v q r : ℝ) : Prop where
  even : ∀ i (s : Symbol) h, forward v q r (false,s.2) (leftVec M i s.1) h =
    M.A i s * ∑ j, M.d i s j * M.x (M.dest i s j) h
  odd : ∀ i (s : Symbol) h, forward v q r (true,s.2) (rightVec M i s.1) h =
    M.B i s * ∑ j, M.d i s j * M.y (M.dest i s j) h

def Root (v q r : ℝ) : Prop :=
  ∀ i (s : Symbol) h k, √(forward v q r (false,s.2) (leftVec M i s.1) h) *
      √(forward v q r (true,s.2) (rightVec M i s.1) k) =
    ∑ j, (M.d i s j * Surface.weight (1/2) (M.A i s) (M.B i s)) *
      (√(M.x (M.dest i s j) h)*√(M.y (M.dest i s j) k))

theorem ordinary (h : Linear M v q r) : (expand M).Ordinary v v q r := by
  constructor
  · rintro ⟨i,_|_⟩ ⟨_|_,y⟩ u
    · exact h.even i (false,y) u
    · exact h.odd i (true,y) u
    · exact h.even i (true,y) u
    · exact h.odd i (false,y) u
  rintro ⟨i,_|_⟩ ⟨_|_,y⟩ u
  · exact h.odd i (false,y) u
  · exact h.even i (true,y) u
  · exact h.odd i (true,y) u
  · exact h.even i (false,y) u

theorem swapped (h : Root M v q r) (i : I) (s : Symbol) (u k : Mask 2) :
    √(forward v q r (true,s.2) (rightVec M i s.1) u) *
      √(forward v q r (false,s.2) (leftVec M i s.1) k) =
    ∑ j, (M.d i s j * Surface.weight (1/2) (M.B i s) (M.A i s)) *
      (√(M.y (M.dest i s j) u)*√(M.x (M.dest i s j) k)) := by
  rw [mul_comm,h]
  refine sum_congr rfl fun j _ => ?_
  simp only [Surface.weight,show (1:ℝ)-1/2=1/2 by norm_num]
  ring

theorem powered (h : Root M v q r) : (expand M).Powered v v q r := by
  rintro ⟨i,_|_⟩ ⟨_|_,y⟩ u k
  · exact h i (false,y) u k
  · exact swapped M h i (true,y) u k
  · exact h i (true,y) u k
  · exact swapped M h i (false,y) u k

variable [Fintype I] [Nonempty I]

theorem low (ha : 0 ≤ a) (hs : Supported M v r) (hd : Linear M v q r)
    {z : I → ℝ} (hz : ∀ i, 0 < z i) (he : ∀ i, a*z i ≤ M.graph.step (1/2) z i) :
    Low v v q r (1/2) a := by
  refine ⟨ha,I × Bool,J,inferInstance,inferInstance,inferInstance,expand M,fun i => z i.1,
    nodes M hs,ordinary M hd,fun i => hz i.1,fun i => ?_⟩
  rw [row]
  exact he i.1

theorem high (ha : 0 ≤ a) (hs : Supported M v r) (hd : Root M v q r)
    (hi : ∃ i, M.x i = unitRow v r false ∧ M.y i = unitRow v r true)
    {z : I → ℝ} (hz : ∀ i, 0 < z i) (he : ∀ i, M.graph.step (1/2) z i ≤ a*z i) :
    High v v q r a := by
  refine ⟨ha,I × Bool,J,inferInstance,inferInstance,inferInstance,expand M,fun i => z i.1,
    nodes M hs,starts M hi,powered M hd,fun i => hz i.1,fun i => ?_⟩
  rw [row]
  exact he i.1

end
end RenewalQEC.Distance.Surface.Line.Grid.Fold
