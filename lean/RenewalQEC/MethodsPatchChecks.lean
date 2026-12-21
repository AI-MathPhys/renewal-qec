import RenewalQEC.DistanceTheorems
import Mathlib.Logic.Equiv.Fin.Basic

/-! # F.2. The odd rotated patch in cumulative syndrome coordinates

Take the colour with lower row and column even for the selected plaquettes.
Reflecting the columns gives the other convention. For a fixed pair of
adjacent columns, the checks partition all rows into m pairs and a single
boundary row. The X logical spans a row. Its dual Z spans a column.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance
namespace Patch

variable {m K : ℕ}

abbrev Side (m : ℕ) := Fin (2*m+1)
abbrev Point (m : ℕ) := Side m × Side m
abbrev Selected (m : ℕ) := Fin (m*m)
abbrev Rest (m : ℕ) := (Fin m × Fin m) ⊕ Fin (2*m)

def tile (m : ℕ) (z : Selected m × Fin 4) : Point m :=
  checkerboard m (finProdFinEquiv.symm z.1,(finProdFinEquiv (m := 2) (n := 2)).symm z.2)

theorem disjoint (m : ℕ) : Function.Injective (tile m) := by
  intro x y h
  have ht := checkerboard_injective m h
  exact Prod.ext (finProdFinEquiv.symm.injective (congrArg Prod.fst ht))
    ((finProdFinEquiv (m := 2) (n := 2)).symm.injective (congrArg Prod.snd ht))

def row (m : ℕ) (j : Side m) : Point m := (0,j)

theorem row_inj (m : ℕ) : Function.Injective (row m) :=
  fun _ _ h => congrArg Prod.snd h

abbrev Outside {A I : Type} (f : A → I) := ↥((Set.range f)ᶜ : Set I)

open scoped Classical in
def extend {A I : Type} (f : A → I) (hf : Function.Injective f) : A ⊕ Outside f ≃ I :=
  (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range f))

theorem left {A I : Type} (f : A → I) (hf : Function.Injective f) (i : A) :
    extend f hf (.inl i) = f i := rfl

abbrev patchSites (m : ℕ) := extend (tile m) (disjoint m)
abbrev support (m : ℕ) := extend (row m) (row_inj m)

def corner (m : ℕ) (j : Fin m × Fin m) (a b : Fin 2) : Point m :=
  (⟨2*j.1.val+1+a.val,by omega⟩,⟨2*j.2.val+1+b.val,by omega⟩)

def edge (m : ℕ) (j : Fin (2*m)) (b : Fin 2) : Point m :=
  (if j.val % 2 = 0 then ⟨2*m,by omega⟩ else 0,⟨j.val + b.val,by omega⟩)

def selected (x : Point m → Bool) (j : Selected m) : ℝ :=
  ∏ b : Fin 4, paritySign (x (tile m (j,b)))

def other (x : Point m → Bool) : Rest m → ℝ
  | .inl j => ∏ a : Fin 2, ∏ b : Fin 2, paritySign (x (corner m j a b))
  | .inr j => ∏ b : Fin 2, paritySign (x (edge m j b))

def logical (x : Point m → Bool) := ∏ i : Side m, paritySign (x (i,0))

def toggle (x : Point m → Bool) (b : Bool) (i : Point m) : Bool :=
  x i ^^ (if i.1 = 0 then b else false)

theorem unit (b : Bool) : paritySign b ^ 2 = 1 := by rw [sq,paritySign_sq]

theorem pair (x : Point m → Bool) (b : Bool) (f : Fin 2 → Point m)
    (h : (f 0).1 = (f 1).1) :
    (∏ i, paritySign (toggle x b (f i))) = ∏ i, paritySign (x (f i)) := by
  simp only [Fin.prod_univ_two,toggle,paritySign_xor,h]
  rw [mul_mul_mul_comm,paritySign_sq,mul_one]

theorem selected_toggle (x : Point m → Bool) (b : Bool) (j : Selected m) :
    selected (toggle x b) j = selected x j := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  unfold selected
  rw [← e.prod_comp,← e.prod_comp (fun i => paritySign (x (tile m (j,i)))),
    Fintype.prod_prod_type,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => pair x b (fun u => tile m (j,e (a,u))) ?_
  simp [tile,e,checkerboard]

theorem other_toggle (x : Point m → Bool) (b : Bool) (j : Rest m) :
    other (toggle x b) j = other x j := by
  cases j with
  | inl j => exact Finset.prod_congr rfl fun a _ => pair x b (corner m j a) rfl
  | inr j => exact pair x b (edge m j) rfl

theorem logical_toggle (x : Point m → Bool) (b : Bool) :
    logical (toggle x b) = logical x * paritySign b := by
  simp only [logical,toggle,paritySign_xor,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single (0 : Side m)]
  · simp
  · intro i _ hi
    simp [hi,paritySign]
  · simp

end Patch

end
end RenewalQEC.Methods
