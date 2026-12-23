import RenewalQEC.GBlockLift
import RenewalQEC.GEmbedWidth

/-! # G.5. Extension of a pair of rows by a common exterior -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m M : ℕ}

def crossRow (x y : Axis m → Bool) (i : ℕ) (k : Fin (m+1)) :=
  stripeSign x i k * stripeSign y i k

theorem crossRow_eq (x y : Axis m → Bool) (i : ℕ) (k : Fin (m+1)) :
    crossRow x y i k = stripeSign (fun j => x j ^^ y j) i k := by
  simp only [crossRow,stripeSign,← prod_mul_distrib,paritySign_xor]
  refine prod_congr rfl fun j _ => ?_
  split <;> simp

theorem pad_xor (h : m ≤ M) (x y : Axis m → Bool) (z : Axis M → Bool) :
    (fun j => pad h x z j ^^ pad h y z j) = pad h (fun j => x j ^^ y j) (fun _ => false) := by
  funext j
  simp only [pad]
  split <;> simp

theorem crossRow_place (h : m ≤ M) {i I : ℕ} (ha : aligned m M i I)
    (x y : Axis m → Bool) (z : Axis M → Bool) (k : Fin (m+1)) :
    crossRow (pad h x z) (pad h y z) I (placeGroup h I k) = crossRow x y i k := by
  rw [crossRow_eq,pad_xor,padded_stripe h ha,crossRow_eq]
  simp [exterior,paritySign]

theorem crossRow_outside (h : m ≤ M) {i I : ℕ} (ha : aligned m M i I)
    (x y : Axis m → Bool) (z : Axis M → Bool) (k : Fin (M+1))
    (hk : k ∉ Set.range (placeGroup h I)) :
    crossRow (pad h x z) (pad h y z) I k = 1 := by
  rw [crossRow_eq,pad_xor,outside_stripe h ha _ _ _ hk]
  simp [exterior,paritySign]

theorem pad_total (h : m ≤ M) (x y : Axis m → Bool) (z : Axis M → Bool) :
    (∏ j, paritySign (pad h x z j)) * (∏ j, paritySign (pad h y z j)) =
      (∏ j, paritySign (x j)) * (∏ j, paritySign (y j)) := by
  classical
  let e := extend (place h) (place_inj h)
  rw [← prod_mul_distrib,← prod_mul_distrib,← e.prod_comp,Fintype.prod_sum_type]
  have ha (j : Axis m) : e (.inl j) = place h j := rfl
  have hb (j : Outside (place h)) : e (.inr j) = j.val := rfl
  simp only [ha,hb,pad_inside,pad_outside,paritySign_sq,prod_const_one,mul_one]

theorem top_flip {x y : Trial M} (h : rowSign x 0 * rowSign y 0 = -1) :
    (outcome y).2 = !(outcome x).2 := by
  rw [← label_exact,← label_exact] at h
  cases hx : (outcome x).2 <;> cases hy : (outcome y).2 <;> norm_num [hx,hy,paritySign] at *

end
end RenewalQEC.Distance.Surface.Square
