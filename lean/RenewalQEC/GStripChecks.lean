import RenewalQEC.GStrip

/-! # G.5. Exact geometry of the terminal statistic -/
namespace RenewalQEC.Distance.Surface.Square.Strip
noncomputable section
open Real Finset Methods.Patch Column
open scoped Classical
variable {m n : ℕ} {p v w q r : ℝ}

abbrev Face := Fin 2 × Fin 2
def gateAt (z : Fin m × Fin m) : Gate m :=
  (⟨2*z.1.val,by omega⟩,z.2.castSucc)

def sideAt (j : Fin m) (b : Fin 2) : Axis m := ⟨2*j.val+b.val,by omega⟩

theorem face_piece (z : Fin m × Fin m) (x : Pos m → Bool) (i : Axis m) :
    piece x (gateAt z) i = ∏ b : Fin 2, paritySign (x (i,sideAt z.2 b)) := by
  have hj : Function.Injective (sideAt z.2) :=
    fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  have hh (j : Axis m) :
      bucket (gateAt z).1 j = (gateAt z).2 ↔ j ∈ univ.image (sideAt z.2) := by
    rw [bucket_iff,mem_image]
    simp only [gateAt,Fin.val_castSucc,mem_univ,true_and,sideAt,Fin.ext_iff]
    constructor
    · intro h
      exact ⟨⟨j.val-2*z.2.val,by omega⟩,by dsimp; omega⟩
    rintro ⟨b,h⟩
    omega
  unfold piece
  simp_rw [hh]
  rw [← prod_filter,show univ.filter (fun j => j ∈ univ.image (sideAt z.2)) =
    univ.image (sideAt z.2) by ext; simp,prod_image hj.injOn]

def obs (s : Region m) (y : Data m) (i : Fin (size s)) := y (gateAt (index s i)) none
def parity (a : Face → Site 2) := encode (∏ c, paritySign (a c).2)

theorem face_value (s : Region m) (x : Trial m) (i : Fin (size s)) :
    obs s (observedBits x) i = parity (fun c => x.1 (point s (i,c))) := by
  unfold obs parity
  rw [observedBits,checkSign,face_piece,face_piece,Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two]
  rfl

end
end RenewalQEC.Distance.Surface.Square.Strip
