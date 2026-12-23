import RenewalQEC.GAssemble

/-! # G.5. Exact line marginal for the column, including its contact noise -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

abbrev Obs (m : ℕ) := Line.Record (2*m)
abbrev Masks (m : ℕ) := Axis m → Mask 2

def inflate (m : ℕ) : Obs m × Masks m ≃ Sites m × Noise m where
  toFun x := (fun i => (x.2 i,x.1.1 i),fun j =>
    x.1.2 j.1 j.2 ^^ x.2 j.1.castSucc j.2 ^^ x.2 j.1.succ j.2)
  invFun x := ((fun i => (x.1 i).2,fun i t =>
    x.2 (i,t) ^^ (x.1 i.castSucc).1 t ^^ (x.1 i.succ).1 t),fun i => (x.1 i).1)
  left_inv := by
    rintro ⟨⟨z,y⟩,h⟩
    refine Prod.ext (Prod.ext rfl (funext fun i => funext fun j => ?_)) rfl
    exact (show ∀ a b c : Bool, (a ^^ b ^^ c ^^ b ^^ c) = a by decide) _ _ _
  right_inv := by
    rintro ⟨x,e⟩
    refine Prod.ext rfl (funext fun j => ?_)
    exact (show ∀ a b c : Bool, (a ^^ b ^^ c ^^ b ^^ c) = a by decide) _ _ _

def siteVec (x : Obs m) (h : Masks m) := (inflate m (x,h)).1
def readVec (x : Obs m) (h : Masks m) := (inflate m (x,h)).2
def blank (m : ℕ) : Masks m := fun _ => flat 2 false

theorem column_marginal (v q r : ℝ) (x : Obs m) :
    ∑ h, column v q r (siteVec x h) (readVec x h) = Line.joint v q r x := by
  refine sum_congr rfl fun h _ => ?_
  unfold column
  rw [Fintype.prod_prod_type]
  rfl

theorem contact_noise (x : Obs m) (h : Masks m) (e : Other m → Bool) (g : Gate m) (a : Fin 2) :
    fill touch touch_inj (readVec x h,e) (g,a) =
      if bucket g.1 (center m) = g.2 then
        x.2 g.1 a ^^ h g.1.castSucc a ^^ h g.1.succ a
      else fill touch touch_inj (readVec x (blank m),e) (g,a) := by
  split
  · rename_i he
    have ht : (g,a) = touch (g.1,a) := Prod.ext (Prod.ext rfl he.symm) rfl
    rw [ht,fill_in]
    rfl
  rename_i he
  have ho : (g,a) ∉ Set.range (@touch m) := by
    rintro ⟨⟨i,t⟩,hh⟩
    exact he (by rw [← show contact i = g from congrArg (fun z : Early m => z.1) hh]; rfl)
  let u : Other m := ⟨(g,a),ho⟩
  exact (fill_out touch touch_inj (readVec x h) e u).trans
    (fill_out touch touch_inj (readVec x (blank m)) e u).symm

end
end RenewalQEC.Distance.Surface.Square.Column
