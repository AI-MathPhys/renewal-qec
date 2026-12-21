import RenewalQEC.DistanceChain
import RenewalQEC.DistanceEndpoints

/-! # F.5. Walsh inversion for independent categorical fault mechanisms

Each mask includes all detector bits and the logical bit. One source can
have arbitrarily many mutually exclusive outcomes, including identity.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

def character (u x : Mask n) : ℝ := ∏ i, paritySign (u i && x i)

theorem char_flip (u x y : Mask n) :
    character u (mx x y) = character u x * character u y := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases h : u i <;> simp [mx,paritySign]
  cases x i <;> cases y i <;> norm_num

theorem char_kernel (x y : Mask n) :
    ∑ u, character u x * character u y = if x = y then (2:ℝ)^n else 0 := by
  let g (i : Fin n) (t : Bool) := paritySign (t && (mx x y i))
  have he (i : Fin n) : ∑ t, g i t = if x i = y i then 2 else 0 := by
    cases h : x i <;> cases k : y i <;> norm_num [g,mx,h,k,paritySign]
  simp only [← char_flip]
  change ∑ u : Mask n, ∏ i, g i (u i) = _
  rw [← Fintype.prod_sum g]
  simp only [he]
  split
  · rename_i h; simp [h]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

variable {I X : Type} [Fintype I] [Fintype X]

local instance : Std.Commutative (fun x y : Bool => x ^^ y) := ⟨Bool.xor_comm⟩
local instance : Std.Associative (fun x y : Bool => x ^^ y) := ⟨Bool.xor_assoc⟩

def jointMask (s : Finset I) (D : I → X → Mask n) (z : I → X) : Mask n :=
  fun j => s.fold (· ^^ ·) false (fun i => D i (z i) j)

omit [Fintype I] [Fintype X] in
theorem char_mask [DecidableEq I] (s : Finset I) (D : I → X → Mask n) (z : I → X) (u : Mask n) :
    character u (jointMask s D z) = ∏ i ∈ s, character u (D i (z i)) := by
  induction s using Finset.induction_on with
  | empty => simp [jointMask,character,paritySign]
  | @insert i s hi ih =>
    have he : jointMask (insert i s) D z = mx (D i (z i)) (jointMask s D z) := by
      funext j
      simp [jointMask,Finset.fold_insert hi,mx]
    rw [he,char_flip,ih,Finset.prod_insert hi]

def spectrumAt (W : I → X → ℝ) (D : I → X → Mask n) (u : Mask n) :=
  ∏ i, ∑ x, W i x * character u (D i x)

variable [DecidableEq I]

def rawWeight (W : I → X → ℝ) (D : I → X → Mask n) (y : Mask n) :=
  ∑ z : I → X, if jointMask Finset.univ D z = y then ∏ i, W i (z i) else 0

theorem exact_transform (W : I → X → ℝ) (D : I → X → Mask n) (y : Mask n) :
    ∑ u, spectrumAt W D u * character u y = (2:ℝ)^n * rawWeight W D y := by
  classical
  have he (u : Mask n) : spectrumAt W D u =
      ∑ z : I → X, (∏ i, W i (z i)) * character u (jointMask Finset.univ D z) := by
    unfold spectrumAt
    simp only [char_mask,← Finset.prod_mul_distrib]
    exact Fintype.prod_sum (fun i x => W i x * character u (D i x))
  simp only [he,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm,rawWeight,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum,char_kernel]
  split <;> ring

theorem categorical_factor (W : X → ℝ) (D : X → Mask n) (u : Mask n) :
    ∑ x, W x * character u (D x) =
      (∑ x, W x) - 2 * ∑ x, if character u (D x) = -1 then W x else 0 := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : ∀ s : Finset (Fin n), (∏ i ∈ s, paritySign (u i && D x i)) = 1 ∨
      (∏ i ∈ s, paritySign (u i && D x i)) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      rcases ih with h|h <;> rw [h] <;> cases (u i && D x i) <;> norm_num [paritySign]
  change W x * character u (D x) = _
  rcases (show character u (D x) = 1 ∨ character u (D x) = -1 from he Finset.univ)
    with h|h <;> norm_num [h]
  ring


end
end RenewalQEC.Distance
