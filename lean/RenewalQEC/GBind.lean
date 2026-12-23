import RenewalQEC.GBundle
import RenewalQEC.GChoiceCost

/-! # G.5. Indexing all assignments on the trail union and parallel flips -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def maskSet (C : Family m) := univ.filter fun u : Outer m => u.val ∈ sites C
abbrev Bits (D : Bundle m) := (↥(maskSet D.1.val) → Bool) × (↥D.2 → Bool)
abbrev Index (m : ℕ) := Σ D : Bundle m, Bits D

theorem maskSet_size {C : Family m} (h : good C) : (maskSet C).card = (sites C).card := by
  have hi : Function.Injective (fun u : Outer m => u.val) := Subtype.val_injective
  rw [← card_image_of_injective _ hi]
  congr 1
  ext u
  constructor
  · rintro hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hi).2
  intro hu
  let z : Outer m := ⟨u,fun ⟨_,e⟩ => good_off h u hu (congrArg (fun p : Pos m => p.2) e.symm)⟩
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩

def assign (D : Bundle m) (x : Bits D) : Assignment m where
  first := (prescribe _ x.1,prescribe _ x.2)
  second := (prescribe (maskSet D.1.val) (fun i => !(x.1 i)),prescribe D.2 (fun i => !(x.2 i)))
  shift := rowShift (sites D.1.val) D.2
  count := D.1.val.card+D.2.card
  paths := D.1.val.card
  lo := leftAt D
  hi := rightAt D
  len := length D ∘ order D
  bad := incidentSet D.1.val
  span i := span_length D _
  support i hi := in_interval D i (shift_support _ _ i hi)
  card := incident_count D.1.property
  incident := in_contact D
  clear := by
    intro i hi t
    have he : spoke (i,t) ∉ maskSet D.1.val := fun h =>
      hi (mem_filter.mpr ⟨mem_univ _,t,(mem_filter.mp h).2⟩)
    simp [prescribe,he]

def assignments (i : Index m) := assign i.1 i.2

theorem terminal_site (z : Ext m) (u : Outer m) : terminal z u.val = (z.1.1 u).2 := by
  unfold terminal lastBits core base
  rw [other_site _ _ _ _ (off_mid u)]

end
end RenewalQEC.Distance.Surface.Square.Column
