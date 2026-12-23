import RenewalQEC.GLine

/-! # G.4. A single bridge factor for concatenating two line histories -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset
open scoped Classical
variable {n k : ℕ} {v q r : ℝ}

def join {X : Type} (n k : ℕ) : (Fin n → X) × (Fin k → X) ≃ (Fin (n+k) → X) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd k i),fun i => z (Fin.natAdd n i))
  left_inv := by
    rintro ⟨x,y⟩
    simp [Fin.append_left,Fin.append_right]
  right_inv := by
    intro z
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; exact Fin.append_left _ _ j
    · intro j; exact Fin.append_right _ _ j

theorem flip_append (z : Word n) (w : Word k) :
    flip (Fin.append z w) = Fin.append (flip z) (flip w) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [flip,Fin.append_left,Fin.append_right]

theorem emit_left (z : Word n) (w : Word k) (u : Hidden n) (x : Hidden k) (i : Fin n) :
    emission q (Fin.append z w) (Fin.append u x) (Fin.castAdd k i) = emission q z u i := by
  by_cases h : i.val = 0
  · simp [emission,h]
  have he (g : i.val-1 < n+k) :
      Fin.append u x ⟨i.val-1,g⟩ = u ⟨i.val-1,by omega⟩ := Fin.append_left u x ⟨i.val-1,by omega⟩
  simp [emission,h,Fin.append_left,he]

theorem emit_right (z : Word n) (w : Word k) (u : Hidden n) (x : Hidden k)
    (i : Fin k) (hi : i.val ≠ 0) :
    emission q (Fin.append z w) (Fin.append u x) (Fin.natAdd n i) = emission q w x i := by
  have he (g : n+i.val-1 < n+k) :
      Fin.append u x ⟨n+i.val-1,g⟩ = x ⟨i.val-1,by omega⟩ := by
    rw [show (⟨n+i.val-1,g⟩ : Fin (n+k)) = Fin.natAdd n ⟨i.val-1,by omega⟩ from
      Fin.ext (by simp only [Fin.val_natAdd]; omega),Fin.append_right]
  simp [emission,hi,Fin.append_right,he]

def link (q : ℝ) (z : Word n) (w : Word k) (u : Hidden n) (x : Hidden k) (i : Fin k) :=
  if i.val = 0 then 4*emission q (Fin.append z w) (Fin.append u x) (Fin.natAdd n i) else 1

theorem piece (v q r : ℝ) (z : Word n) (w : Word k) (u : Hidden n) (x : Hidden k) :
    weight v q r (Fin.append z w) (Fin.append u x) =
      (∏ i, link q z w u x i)*(weight v q r z u*weight v q r w x) := by
  have hl (i : Fin n) : siteFactor v q r (Fin.append z w) (Fin.append u x) (Fin.castAdd k i) =
      siteFactor v q r z u i := by rw [siteFactor,emit_left,Fin.append_left,Fin.append_left]; rfl
  have hr (i : Fin k) : siteFactor v q r (Fin.append z w) (Fin.append u x) (Fin.natAdd n i) =
      link q z w u x i * siteFactor v q r w x i := by
    rw [siteFactor,Fin.append_right,Fin.append_right,siteFactor,link]
    split
    · rename_i hi
      rw [show emission q w x i = 1/4 by rw [emission,dif_pos hi]]
      ring
    · rename_i hi
      rw [emit_right z w u x i hi,one_mul]
  unfold weight
  rw [Fin.prod_univ_add]
  simp only [hl,hr,prod_mul_distrib]
  ring

end
end RenewalQEC.Distance.Surface.Line
