import RenewalQEC.DistanceOrbit
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # F.5. Counting labelled assignments with a prescribed histogram

A bijection to labelled slots of each color specifies a word and, independently
for each color, a numbering of the corresponding fiber. This includes zero
counts without separate cases.
-/
namespace RenewalQEC.Methods
noncomputable section
namespace AuditF

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def hist (z : I → X) (b : X) := Fintype.card {i // z i = b}

abbrev Words (I : Type) [Fintype I] (c : X → ℕ) := {z : I → X // hist z = c}

abbrev Numbering {c : X → ℕ} (w : Words I c) :=
  ∀ b, {i // w.val i = b} ≃ Fin (c b)

omit [Fintype X] [DecidableEq I] in
theorem fiber_size {c : X → ℕ} (w : Words I c) (b : X) :
    Fintype.card {i // w.val i = b} = c b := congrFun w.property b

def slotMap (c : X → ℕ) (p : Σ w : Words I c, Numbering w) : I ≃ Σ b, Fin (c b) :=
  (Equiv.sigmaFiberEquiv p.1.val).symm.trans (Equiv.sigmaCongrRight p.2)

omit [Fintype X] [DecidableEq I] in
theorem slot_bijective (c : X → ℕ) : Function.Bijective (slotMap (I := I) c) := by
  constructor
  · rintro ⟨w,u⟩ ⟨v,t⟩ he
    have hw : w = v := Subtype.ext (funext fun i => congrArg Sigma.fst (DFunLike.congr_fun he i))
    subst v
    have hu : u = t := by
      funext b
      apply Equiv.ext
      rintro ⟨i,hi⟩
      subst b
      have hs := DFunLike.congr_fun he i
      change Sigma.mk (β := fun b => Fin (c b)) (w.val i) (u _ ⟨i,rfl⟩) = Sigma.mk (β := fun b => Fin (c b)) (w.val i) (t _ ⟨i,rfl⟩) at hs
      exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
    rw [hu]
  · intro e
    let z : I → X := fun i => (e i).1
    let u (b : X) : {i // z i = b} ≃ Fin (c b) := {
      toFun := fun i => (show (e i.val).1 = b from i.property) ▸ (e i.val).2
      invFun := fun j => ⟨e.symm ⟨b,j⟩, by simp [z]⟩
      left_inv := by
        rintro ⟨i,h⟩
        subst b
        apply Subtype.ext
        exact e.symm_apply_apply i
      right_inv := by
        intro j
        have h (a : Σ b, Fin (c b)) (ha : a = ⟨b,j⟩) (he : a.1 = b) : he ▸ a.2 = j := by
          subst a
          rfl
        exact h _ (e.apply_symm_apply ⟨b,j⟩) _
    }
    let w : Words I c := ⟨z, funext fun b =>
      (Fintype.card_congr (u b)).trans (Fintype.card_fin _)⟩
    exact ⟨⟨w,u⟩, Equiv.ext fun i => rfl⟩

theorem histogram_count (c : X → ℕ) (hc : ∑ b, c b = Fintype.card I) :
    Fintype.card (Words I c) =
      (Fintype.card I).factorial / ∏ b, (c b).factorial := by
  classical
  have hnum (w : Words I c) : Fintype.card (Numbering w) = ∏ b, (c b).factorial := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun b _ =>
      (Fintype.card_equiv (Fintype.equivFinOfCardEq (fiber_size w b))).trans
        (congrArg Nat.factorial (fiber_size w b))
  have e : Nonempty (I ≃ Σ b, Fin (c b)) := Fintype.card_eq.mp (by simp [Fintype.card_sigma,hc])
  have h := Fintype.card_congr (Equiv.ofBijective _ (slot_bijective (I := I) c))
  rw [Fintype.card_equiv e.some,Fintype.card_sigma] at h
  simp only [hnum,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  rw [← h,Nat.mul_div_cancel _ (Finset.prod_pos fun _ _ => Nat.factorial_pos _)]

end AuditF
end
end RenewalQEC.Methods
