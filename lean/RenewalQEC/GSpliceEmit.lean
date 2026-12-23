import RenewalQEC.GSpliceWire
import RenewalQEC.GBridgeFlux

/-! # G.5. Recovering both sides of the joined physical trial -/
namespace RenewalQEC.Distance.Surface.Square.Splice
noncomputable section
open Real Finset Match
open scoped Classical
variable {I J : Type} {m n W M : ℕ} (P : Splice I J m n W M)
  (f : Axis m → Bool) (g : Axis n → Bool) (z : Axis W → Bool)
  (a : Vector3 m) (b : Vector3 n)

abbrev Inputs (I J : Type) (m n : ℕ) := ∀ i, Trial (MixWidth I J m n i)

def draw (s : Trial M) (x : Inputs I J m n) := (P.wire f g z a b).emit (s,x)

variable (s : Trial M) (x : Inputs I J m n) {A : Axis M} {K : Fin (2*M)}

theorem above (hx : A < P.A) :
    agreesRow (P.draw f g z a b s x) (P.D.draw f a s (fun j => x (.inl j))) A := by
  intro k
  have he : P.before (A,k) = true := by simp [before,hx.le]
  simp only [draw,wire,Wiring.emit,Wire.run,fixRow,hx.ne,he,pairedSrc,Plan.draw,Plan.wire,
    if_true,if_false]
  cases P.D.origin (A,k) <;> rfl

theorem above_read (hx : K.val < P.A.val) (k t) :
    (P.draw f g z a b s x).2 ((K,k),t) =
      (P.D.draw f a s (fun j => x (.inl j))).2 ((K,k),t) := by
  have he : P.adj ((K,k),t) = true := by simp [adj,hx]
  simp only [draw,wire,Wiring.emit,Wire.run,fixRead,he,pairedSrc,Plan.draw,Plan.wire,
    if_true]
  cases P.D.readOrigin ((K,k),t) <;> rfl

theorem below (hx : P.A < A) :
    agreesRow (P.draw f g z a b s x) (P.E.draw g b s (fun j => x (.inr j))) A := by
  intro k
  have he : P.before (A,k) = false := by simp [before,not_le_of_gt hx]
  simp only [draw,wire,Wiring.emit,Wire.run,fixRow,hx.ne',he,pairedSrc,Plan.draw,Plan.wire,
    if_false,Bool.false_eq_true]
  cases P.E.origin (A,k) <;> rfl

theorem below_read (hx : P.A.val ≤ K.val) (k t) :
    (P.draw f g z a b s x).2 ((K,k),t) =
      (P.E.draw g b s (fun j => x (.inr j))).2 ((K,k),t) := by
  have he : P.adj ((K,k),t) = false := by simp [adj,not_lt.mpr hx]
  simp only [draw,wire,Wiring.emit,Wire.run,fixRead,he,pairedSrc,Plan.draw,Plan.wire,
    if_false,Bool.false_eq_true]
  cases P.E.readOrigin ((K,k),t) <;> rfl

theorem middle (j) :
    (P.draw f g z a b s x).1 (P.A,j) =
      ((locate (place P.fit) j).map fun k => (flat 2 false,z k)).getD (s.1 (P.A,j)) := by
  have he : P.D.origin (P.A,j) = .inl (P.A,j) := by simp [Plan.origin,P.upper]
  have hh : P.before (P.A,j) = true := by simp [before]
  simp only [draw,wire,Wiring.emit,Wire.run,fixRow,hh,pairedSrc,he,if_true]
  rfl

theorem connector_row (y : Inputs I J m n) (a' : Vector3 m) (b' : Vector3 n) :
    copies P.fit (P.draw (fun _ => false) (fun _ => false) (fun _ => false) a b s x)
      (P.draw f g z a' b' s y) P.A (filler (fun _ => false)) (filler z) 0 := by
  constructor
  · intro k
    rw [middle,middle,located (place_inj P.fit)]
    exact ⟨rfl,rfl⟩
  intro j hj
  rw [middle,middle,missing hj]
  rfl

end
end RenewalQEC.Distance.Surface.Square.Splice
