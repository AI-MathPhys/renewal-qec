import RenewalQEC.GLineGrowth

/-! # G.5. Splitting the column and its contact readout from the independent exterior -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

variable {A I X : Type} (f : A → I) (hf : Function.Injective f)

def fill : (A → X) × (Outside f → X) ≃ (I → X) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr (extend f hf) (Equiv.refl X))

theorem fill_in (x : A → X) (y : Outside f → X) (a : A) :
    fill f hf (x,y) (f a) = x a := by
  change fill f hf (x,y) (extend f hf (.inl a)) = _
  simp [fill]

theorem fill_out (x : A → X) (y : Outside f → X) (i : Outside f) :
    fill f hf (x,y) i.val = y i := by
  change fill f hf (x,y) (extend f hf (.inr i)) = _
  simp [fill]

theorem separate [Fintype A] [Fintype I] [Fintype X] [DecidableEq A] [DecidableEq I]
    (a : I → X → ℝ) (g : (I → X) → ℝ) :
    (∑ z, (∏ i, a i (z i))*g z) = ∑ x, ∑ y,
      (∏ j, a (f j) (x j))*(∏ i : Outside f, a i (y i))*g (fill f hf (x,y)) := by
  rw [← (fill (X := X) f hf).sum_comp (fun z => (∏ i, a i (z i))*g z),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← (extend f hf).prod_comp,Fintype.prod_sum_type]
  change ((∏ j, a (f j) (fill f hf (x,y) (f j)))*
    (∏ i : Outside f, a i (fill f hf (x,y) i.val)))*_ = _
  simp only [fill_in,fill_out]

def mid (i : Axis m) : Pos m := (i,center m)
def contact (i : Fin (2*m)) : Gate m := (i,bucket i (center m))
def touch (z : Fin (2*m) × Fin 2) : Early m := (contact z.1,z.2)

theorem mid_inj : Function.Injective (@mid m) := fun _ _ e => congrArg Prod.fst e
theorem touch_inj : Function.Injective (@touch m) :=
  fun _ _ e => Prod.ext (congrArg (fun z => z.1.1) e) (congrArg (fun z : Early m => z.2) e)

abbrev Outer (m : ℕ) := Outside (@mid m)
abbrev Other (m : ℕ) := Outside (@touch m)
abbrev Sites (m : ℕ) := Axis m → Site 2
abbrev Noise (m : ℕ) := Fin (2*m) × Fin 2 → Bool
abbrev Back (m : ℕ) := (Outer m → Site 2) × (Other m → Bool)

theorem off_mid (u : Outer m) : u.val.2 ≠ center m :=
  fun h => u.property ⟨u.val.1,Prod.ext rfl h.symm⟩

def assemble (z : Sites m) (e : Noise m) (b : Back m) : Trial m :=
  (fill mid mid_inj (z,b.1),fill touch touch_inj (e,b.2))

def ambient (p q r : ℝ) (b : Back m) :=
  (∏ u, measured p 0.03 r (b.1 u))*∏ i, bern q (b.2 i)

def column (v q r : ℝ) (z : Sites m) (e : Noise m) :=
  (∏ i, measured 0.03 v r (z i))*∏ j, bern q (e j)

end
end RenewalQEC.Distance.Surface.Square.Column
