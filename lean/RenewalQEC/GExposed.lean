import RenewalQEC.GPairedBlock
import RenewalQEC.GPhysicalCuts

/-! # G.5. The actual exposed block on a square, with the full ambient width

Index internal observations by the original checks, filling unused entries
with false. Coordinates outside the two end rows make no contribution. -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

abbrev Report (m : ℕ) := Data m × Vector3 m × Vector3 m

def inside (a b : Axis m) (y : Data m) : Data m :=
  fun g => if a.val ≤ g.1.val ∧ g.1.val < b.val then y g else fun _ => false

def report (a b : Axis m) (s : Trial m) : Report m :=
  (inside a b (observedBits s),half s (low a) a,half s b.val b)

def shift (i : Choice m) (y : Report m) : Report m :=
  (y.1,fun k => plus (i.2.1 k) (y.2.1 k),fun k => plus (i.2.2 k) (y.2.2 k))

def shifted (i : Choice m) (s : Trial m) := shift i (report i.1.1 i.1.2 s)

theorem plus_right (a b : Site 2) : plus (plus a b) b = a := by
  refine Prod.ext (funext fun j => ?_) ?_ <;> simp [plus,mx]

theorem shift_twice (i : Choice m) : Function.Involutive (shift i) := by
  intro y
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;>
    simp [shift,plus,mx_cancel]

theorem reported {i : Choice m} {s : Pair m} {o : Out m} {C : ℕ}
    (hl : outcome s.1 = o) (hr : outcome s.2 = opposite o) (he : realizes C i s) :
    report i.1.1 i.1.2 s.1 = shifted i s.2 := by
  have he' : observedBits s.1 = observedBits s.2 :=
    (congrArg Prod.fst hl).trans (congrArg Prod.fst hr).symm
  refine Prod.ext (congrArg (inside i.1.1 i.1.2) he') (Prod.ext ?_ ?_)
  · funext j
    change _ = plus (i.2.1 j) _
    simp only [← he.2.1,delta,report,plus_right]
  · funext j
    change _ = plus (i.2.2 j) _
    simp only [← he.2.2,delta,report,plus_right]

def F (p v q r : ℝ) (a b : Axis m) := bill (raw p v q r) (report a b)

theorem shifted_mass (i : Choice m) (y : Report m) :
    bill (raw p w q r) (shifted i) y = F p w q r i.1.1 i.1.2 (shift i y) := by
  refine sum_congr rfl fun s _ => ?_
  simp only [shifted,show ∀ x, shift i x = y ↔ x = shift i y from
    fun x => ⟨fun e => by rw [← e,shift_twice i x],fun e => by rw [e,shift_twice i y]⟩]
  split <;> simp_all only

def blockH (p v w q r t : ℝ) (i : Choice m) :=
  ∑ y, commonWeight t (F p v q r i.1.1 i.1.2 y) (F p w q r i.1.1 i.1.2 (shift i y))

open scoped Classical in
theorem event_bound (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (C : ℕ) (i : Choice m) :
    H m p v w q r t * (∑ z : Out m × Pair m, if realizes C i (coupled z.2) then
      tiltMass m p v w q r t z else 0) ≤ blockH p v w q r t i := by
  have hb := block_compare h hw ht (report i.1.1 i.1.2) (shifted i) (realizes C i)
    (fun _ _ => reported)
  simp only [shifted_mass] at hb
  exact hb

end
end RenewalQEC.Distance.Surface.Square
