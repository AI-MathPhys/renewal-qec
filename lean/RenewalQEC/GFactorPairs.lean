import RenewalQEC.GFactor

/-! # G.4–G.5. Opposite terminal bits in the product of two single-vector tables -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor
noncomputable section
open Real Finset
open scoped Classical
variable {I J K H : Type} {v w q r t a : ℝ}

variable (P : Table I J) (Q : Table K H) (e : I → Bool) (f : K → Bool)

structure Covers (v r : ℝ) : Prop where
  dom : ∀ i u, P.x i u ≤ unitRow v r (e i) u
  mass : ∀ i, 1 ≤ ∑ u, P.x i u
  bit : ∀ i s j, P.prob i s j ≠ 0 → e (P.next i s j) = s.1
  start : ∀ b, ∃ i, e i = b ∧ P.x i = unitRow v r b

def pairs (e : I → Bool) (f : K → Bool) : Set (I × K) := {i | f i.2 = !(e i.1)}

def oriented : Mesh (I × K) (J × H) := {combine P Q with orient := fun i => e i.1}

variable {P Q e f} (hp : Covers P e v r) (hq : Covers Q f w r)

include hp hq

theorem closed : (oriented P Q e).ClosedRows (pairs e f) := by
  intro i _ s j h
  have hh : P.prob i.1 s j.1 * Q.prob i.2 (reverse s) j.2 ≠ 0 := h
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hh
  change f (Q.next i.2 (reverse s) j.2) = !(e (P.next i.1 s j.1))
  rw [hp.bit _ _ _ h1,hq.bit _ _ _ h2]
  rfl

def pairedMesh (hp : Covers P e v r) (hq : Covers Q f w r) :=
  (oriented P Q e).restrictTo (pairs e f) (closed hp hq)

theorem nodes : (pairedMesh hp hq).Nodes v w r := by
  refine ⟨fun i => hp.dom i.val.1,?_,fun i => hp.mass i.val.1,fun i => hq.mass i.val.2⟩
  intro i h
  have hh : f i.val.2 = !(e i.val.1) := i.property
  change Q.x i.val.2 h ≤ unitRow w r (!(e i.val.1)) h
  rw [← hh]; exact hq.dom _ _

theorem includes : (oriented P Q e).Includes (pairs e f) v w r := by
  intro b
  obtain ⟨i,hi,hx⟩ := hp.start b
  obtain ⟨j,hj,hy⟩ := hq.start (!b)
  exact ⟨(i,j),show f j = !(e i) by rw [hi,hj],hx,hy⟩

theorem pair_ne : Nonempty (pairs e f) := by
  obtain ⟨i,hi,_⟩ := includes hp hq false
  exact ⟨⟨i,hi⟩⟩

variable [Fintype J] [Fintype H]

theorem pair_ordinary (h1 : Ordinary P v q r) (h2 : Ordinary Q w q r) :
    (pairedMesh hp hq).Ordinary v w q r :=
  (oriented P Q e).restricted_ordinary _ (closed hp hq)
    ⟨(ordinary P Q h1 h2).x,(ordinary P Q h1 h2).y⟩

theorem pair_powered (h1 : Powered P v q r) (h2 : Powered Q w q r) :
    (pairedMesh hp hq).Powered v w q r :=
  (oriented P Q e).restricted_powered _ (closed hp hq) (powered P Q h1 h2)

theorem pair_row (z : I × K → ℝ) (i : pairs e f) :
    (pairedMesh hp hq).graph.step t (fun k => z k) i =
      (combine P Q).graph.step t z i :=
  (oriented P Q e).restricted_row _ (closed hp hq) z i

end
end RenewalQEC.Distance.Surface.Line.Grid.Factor
