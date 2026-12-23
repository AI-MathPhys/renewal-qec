import RenewalQEC.GPhysicalP5

/-! # G.5. Two disjoint indexed source banks with a shared exterior -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match
open scoped Classical
variable {I J U : Type} {F : ℕ → Type} {m n M : ℕ}

abbrev MixWidth (I J : Type) (m n : ℕ) : I ⊕ J → ℕ :=
  Sum.elim (fun _ => m) (fun _ => n)
abbrev Pins (U : Type) (F : ℕ → Type) (I : Type) (m : ℕ) := U ⊕ (Σ _ : I, F m)
abbrev Joint (U : Type) (F : ℕ → Type) (I J : Type) (m n : ℕ) :=
  U ⊕ (Σ i, F (MixWidth I J m n i))

def upperPin : Pins U F I m → Joint U F I J m n :=
  Sum.elim Sum.inl (fun z => .inr ⟨.inl z.1,z.2⟩)

def lowerPin : Pins U F J n → Joint U F I J m n :=
  Sum.elim Sum.inl (fun z => .inr ⟨.inr z.1,z.2⟩)

theorem upper_inj : Function.Injective (upperPin (U := U) (F := F)
    (I := I) (J := J) (m := m) (n := n)) := by
  rintro (a|⟨i,x⟩) (b|⟨j,y⟩) h <;>
    simp only [upperPin,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq,
      Sigma.mk.injEq,heq_eq_eq] at * <;> first | contradiction | exact h

theorem lower_inj : Function.Injective (lowerPin (U := U) (F := F)
    (I := I) (J := J) (m := m) (n := n)) := by
  rintro (a|⟨i,x⟩) (b|⟨j,y⟩) h <;>
    simp only [lowerPin,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq,
      Sigma.mk.injEq,heq_eq_eq] at * <;> first | contradiction | exact h

def pairedSrc (d : U → Bool) (a : U → Pins U F I m) (b : U → Pins U F J n)
    (x : U) : Joint U F I J m n := if d x then upperPin (a x) else lowerPin (b x)

theorem paired_inj (d : U → Bool) {a : U → Pins U F I m} {b : U → Pins U F J n}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (ea : ∀ x u, a x = .inl u → x = u) (eb : ∀ x u, b x = .inl u → x = u) :
    Function.Injective (pairedSrc d a b) := by
  have sep (x y : U) (h : upperPin (J := J) (n := n) (a x) = lowerPin (b y)) : x = y := by
    cases h1 : a x with
    | inl u =>
      cases h2 : b y with
      | inl v =>
        rw [h1,h2] at h
        exact (ea _ _ h1).trans ((Sum.inl.inj h).trans (eb _ _ h2).symm)
      | inr z => rw [h1,h2] at h; contradiction
    | inr z =>
      cases h2 : b y <;> rw [h1,h2] at h <;>
        simp only [upperPin,lowerPin,Sum.elim_inl,Sum.elim_inr,Sum.inr.injEq,Sigma.mk.injEq,
          reduceCtorEq,false_and] at h
  intro x y h
  unfold pairedSrc at h
  split at h <;> split at h
  · exact ha (upper_inj h)
  · exact sep x y h
  · exact (sep y x h.symm).symm
  exact hb (lower_inj h)

theorem Plan.outside_origin (D : Plan I m M) (x u) (e : D.origin x = .inl u) : x = u := by
  unfold origin at e
  split at e
  · contradiction
  exact Sum.inl.inj e

theorem Plan.outside_read (D : Plan I m M) (x u) (e : D.readOrigin x = .inl u) : x = u := by
  unfold readOrigin at e
  split at e
  · contradiction
  exact Sum.inl.inj e

end
end RenewalQEC.Distance.Surface.Square
