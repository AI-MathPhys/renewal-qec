import RenewalQEC.GSplicePin

/-! # G.5. A new terminal pattern on one cap row between two plans -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match
open scoped Classical
variable {I J : Type} {m n W M : ℕ} {p v q r c : ℝ}

structure Splice (I J : Type) (m n W M : ℕ) where
  D : Plan I m M
  E : Plan J n M
  fit : W ≤ M
  A : Axis M
  upper : D.row A = none
  lower : E.row A = none

namespace Splice
variable (P : Splice I J m n W M) (f : Axis m → Bool) (g : Axis n → Bool) (z : Axis W → Bool)
    (a : Vector3 m) (b : Vector3 n)

def before (x : Pos M) : Bool := decide (x.1 ≤ P.A)
def adj (x : Early M) : Bool := decide (x.1.1.val < P.A.val)

def fixRow (x : Pos M) : Option (Site 2) :=
  if x.1 = P.A then (locate (place P.fit) x.2).map fun j => (flat 2 false,z j)
  else if P.before x then P.D.hold f x else P.E.hold g x

def fixRead (x : Early M) := if P.adj x then P.D.lock a x else P.E.lock b x

def wire : Wiring M (MixWidth I J m n) :=
  ⟨⟨pairedSrc (F := Pos) P.before P.D.origin P.E.origin,
    paired_inj _ P.D.origin_inj P.E.origin_inj P.D.outside_origin P.E.outside_origin,
    P.fixRow f g z⟩,
   ⟨pairedSrc (F := Early) P.adj P.D.readOrigin P.E.readOrigin,
    paired_inj _ P.D.read_inj P.E.read_inj P.D.outside_read P.E.outside_read,P.fixRead a b⟩⟩

theorem valid (ha : Affordable p v q r c) : (P.wire f g z a b).validAt p v q r c := by
  have hl := P.D.valid f a ha
  have hr := P.E.valid g b ha
  refine ⟨⟨?_,?_⟩,⟨fun _ _ => rfl,fun _ _ _ => ha.2 _⟩⟩
  · intro x hx
    change P.fixRow f g z x = none at hx
    change dataWeight p v r (pairedSrc (F := Pos) P.before P.D.origin P.E.origin x) = _
    unfold fixRow at hx
    by_cases h : x.1 = P.A
    · rw [if_pos h] at hx
      have he : x.2 ≠ center M := by
        intro hj
        rw [hj,← place_center P.fit,located (place_inj P.fit)] at hx
        contradiction
      have hd : P.D.origin x = .inl x := by simp [Plan.origin,h,P.upper]
      rw [pairedSrc,if_pos (by simp [before,h]),hd]
      simp [upperPin,dataWeight,localLaw,he]
    rw [if_neg h] at hx
    unfold pairedSrc
    split
    · rename_i h'
      rw [if_pos h'] at hx
      refine Eq.trans ?_ (hl.1.1 x hx)
      change dataWeight p v r (upperPin (F := Pos) (J := J) (n := n) (P.D.origin x)) = dataWeight p v r (P.D.origin x)
      cases P.D.origin x <;> rfl
    · rename_i h'
      rw [if_neg h'] at hx
      refine Eq.trans ?_ (hr.1.1 x hx)
      change dataWeight p v r (lowerPin (F := Pos) (I := I) (m := m) (P.E.origin x)) = dataWeight p v r (P.E.origin x)
      cases P.E.origin x <;> rfl
  · intro x y hx
    change P.fixRow f g z x = some y at hx
    unfold fixRow at hx
    split at hx
    · obtain ⟨j,_,rfl⟩ := Option.map_eq_some_iff.mp hx
      exact ha.1 _ _ _
    split at hx
    · exact hl.1.2 _ _ hx
    exact hr.1.2 _ _ hx

end Splice
end
end RenewalQEC.Distance.Surface.Square
