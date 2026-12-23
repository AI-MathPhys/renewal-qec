import RenewalQEC.GStripLaw

/-! # G.5. Paired histories with identical readout errors throughout the strip -/
namespace RenewalQEC.Distance.Surface.Square.Strip
noncomputable section
open Real Finset Methods.Patch Column
open scoped Classical
variable {m n : ℕ} {p v w q r : ℝ}

abbrev RestTrial (m : ℕ) := (Axis m → Bool) × (Outer m → Site 2) × (Early m → Bool)
def word (a b : Bool) : Site 2 := (if a then stepMask 2 1 else flat 2 false,a ^^ b)
def inject (a : Bool) (z : RestTrial m) : Trial m :=
  (fill Column.mid mid_inj (fun i => word a (z.1 i),z.2.1),z.2.2)

theorem injected_mid (a : Bool) (z : RestTrial m) (i : Axis m) :
    (inject a z).1 (i,center m) = word a (z.1 i) :=
  fill_in Column.mid mid_inj _ z.2.1 i

theorem injected_off (a : Bool) (z : RestTrial m) (u : Outer m) :
    (inject a z).1 u.val = z.2.1 u :=
  fill_out Column.mid mid_inj _ z.2.1 u

theorem injection (a : Bool) : Function.Injective (@inject m a) := by
  intro x y e
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun u => ?_)
    (congrArg (fun z : Trial m => z.2) e))
  · have h := congrArg (fun s : Trial m => (s.1 (i,center m)).2) e
    dsimp only at h
    rw [injected_mid,injected_mid] at h
    cases a <;> simpa [word] using h
  have h := congrArg (fun s : Trial m => s.1 u.val) e
  exact (injected_off a x u).symm.trans (h.trans (injected_off a y u))

theorem apart (x y : RestTrial m) : inject false x ≠ inject true y := by
  intro h
  have he := congrArg (fun s : Trial m => (s.1 (0,center m)).1 1) h
  dsimp only at he
  rw [injected_mid,injected_mid] at he
  contradiction

theorem last_pair (z : RestTrial m) :
    lastBits (inject true z) = switch (lastBits (inject false z)) := by
  funext u
  obtain ⟨i,j⟩ := u
  by_cases hj : j = center m
  · subst j
    simp [lastBits,switch,injected_mid,word]
  let x : Outer m := ⟨(i,j),fun ⟨_,h⟩ => hj (congrArg (fun w : Pos m => w.2) h.symm)⟩
  simp only [switch,if_neg hj]
  exact congrArg Prod.snd ((injected_off true z x).trans (injected_off false z x).symm)

theorem early_pair (z : RestTrial m) (t : Fin 2) :
    Column.prior (inject true z) t =
    if stepMask 2 1 t then switch (Column.prior (inject false z) t) else Column.prior (inject false z) t := by
  funext u
  obtain ⟨i,j⟩ := u
  by_cases hj : j = center m
  · subst j
    split <;> rename_i h <;> simp_all [Column.prior,switch,injected_mid,word,flat]
  let x : Outer m := ⟨(i,j),fun ⟨_,h⟩ => hj (congrArg (fun w : Pos m => w.2) h.symm)⟩
  have he : Column.prior (inject true z) t (i,j) = Column.prior (inject false z) t (i,j) :=
    congrArg (fun w : Site 2 => w.1 t) ((injected_off true z x).trans (injected_off false z x).symm)
  split <;> simp [he,switch,hj]

theorem same_record (z : RestTrial m) :
    observedBits (inject false z) = observedBits (inject true z) := by
  funext g t
  cases t with
  | none =>
    change encode (checkSign (lastBits (inject false z)) g) =
      encode (checkSign (lastBits (inject true z)) g)
    rw [last_pair,check_switch]
  | some t =>
    have he : checkSign (Column.prior (inject true z) t) g = checkSign (Column.prior (inject false z) t) g := by
      rw [early_pair]; split <;> simp only [check_switch]
    exact congrArg (fun x => encode (x * paritySign (z.2.2 (g,t)))) he.symm

theorem opposite_class (z : RestTrial m) :
    target (inject false z) ≠ target (inject true z) := by
  change topBit (lastBits (inject false z)) ≠ topBit (lastBits (inject true z))
  rw [last_pair,top_switch]
  simp

end
end RenewalQEC.Distance.Surface.Square.Strip
