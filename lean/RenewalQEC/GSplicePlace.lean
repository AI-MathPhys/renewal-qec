import RenewalQEC.GSpliceProof
import RenewalQEC.GSpliceCost

/-! # G.5. Compiling two runs into a physical placement -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
open scoped Classical
variable {I J K : Type} {M N W : ℕ} {p v w q r c : ℝ}

def twoTypes (I J : Type) (T U : Block p v w q r) : I ⊕ J → Block p v w q r :=
  Sum.elim (fun _ => T) (fun _ => U)

theorem placement_of_width {T : K → Block p v w q r} {u : K → ℕ}
    (h : u = fun i => (T i).width)
    (L R : Wiring M u) (hL : L.validAt p v q r c) (hR : R.validAt p w q r c)
    (hl : L.cost ≤ N) (hr : R.cost ≤ N)
    (C : (∀ i, Trial (T i).width) → (∀ i, Trial (u i)))
    (he : ∀ x i, HEq (C x i) (x i))
    (hh : ∀ x y, compatible T x y → ∀ s,
      outcome (R.emit (s,C y)) = opposite (outcome (L.emit (s,C x)))) :
    Nonempty (Placement T M N c) := by
  subst u
  have hc : C = id := by
    funext x i
    exact eq_of_heq (he x i)
  subst C
  exact ⟨⟨L,R,hL,hR,hl,hr,hh⟩⟩

theorem Splice.placement {T U : Block p v w q r} (P : Splice I J T.width U.width W M)
    (hm : T.width ≤ W) (hn : U.width ≤ W) (hp : 0 < P.A.val)
    (hD : follows P.D T.cut) (hE : follows P.E U.cut)
    (hd : ∀ i, P.A ≤ i → P.D.row i = none) (he : ∀ i, i ≤ P.A → P.E.row i = none)
    (hb : P.estimate ≤ N) (hl : Affordable p v q r c) (hr : Affordable p w q r c) :
    Nonempty (Placement (twoTypes I J T U) M N c) := by
  obtain ⟨f,hf⟩ := cap_solution T.cut.2.1
  obtain ⟨g,hg⟩ := cap_solution U.cut.2.1
  have hu : (∏ j, paritySign (f j)) = ∏ j, paritySign (g j) := by
    rw [← stripe_total f 0,← stripe_total g 0,hf,hg]
    exact T.top.trans U.top.symm
  obtain ⟨z,h1,h2⟩ := bridge hm hn P.fit hu (P.A.val-1)
  rw [Nat.sub_add_cancel hp] at h2
  let C (x : ∀ i, Trial (twoTypes I J T U i).width) : Inputs I J T.width U.width :=
    fun i => match i with
    | .inl l => x (.inl l)
    | .inr l => x (.inr l)
  refine placement_of_width (u := MixWidth I J T.width U.width) (by funext i; cases i <;> rfl)
    (P.wire (fun _ => false) (fun _ => false) (fun _ => false) (blank T.cut.2.1) (blank U.cut.2.1))
    (P.wire f g z T.cut.2.1 U.cut.2.1)
    (P.valid _ _ _ _ _ hl) (P.valid _ _ _ _ _ hr)
    ((P.cost _ _ _ _ _ hm hn hd he).trans hb) ((P.cost _ _ _ _ _ hm hn hd he).trans hb)
    C (by intro x i; cases i <;> rfl) ?_
  intro x y hx s
  refine P.paired f g z _ _ (x := C x) (y := C y) (s := s) hp h1 h2 ?_ ?_
  · exact hD.agrees T.top T.bottom hf (fun i => hx (.inl i)) s
  exact hE.agrees U.top U.bottom hg (fun j => hx (.inr j)) s

end
end RenewalQEC.Distance.Surface.Square
