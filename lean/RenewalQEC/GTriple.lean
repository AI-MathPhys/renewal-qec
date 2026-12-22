import RenewalQEC.GPairBase
import RenewalQEC.GSurface

/-! # G.1. Bounding simultaneous ambiguity by a strictly smaller product

Intersect the cross-law and within-law tilts once more. The resulting
affinity also works at the critical value, provided the two vectors differ. -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset Surface
variable {X : Type} [Fintype X] {A C F : X → ℝ} {t : ℝ}

def mix (A C : X → ℝ) (t : ℝ) := fun i => weight t (A i) (C i)

theorem mix_sum (A C : X → ℝ) (t : ℝ) : ∑ i, mix A C t i = moment A C t := rfl

omit [Fintype X] in
theorem mix_pos (ha : ∀ i, 0 < A i) (hc : ∀ i, 0 < C i) (t : ℝ) (i) :
    0 < mix A C t i := mul_pos (rpow_pos_of_pos (ha i) _) (rpow_pos_of_pos (hc i) _)

omit [Fintype X] in
theorem mix_bound (ha : ∀ i, 0 < A i) (hc : ∀ i, 0 < C i) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {n : ℕ} (z : Fin n → X) :
    min (iidMass A z) (iidMass C z) ≤ iidMass (mix A C t) z := by
  have h := (between ht (prod_nonneg (s := univ) fun i _ => (ha (z i)).le)
    (prod_nonneg (s := univ) fun i _ => (hc (z i)).le)).1
  rw [weight,← finsetProd_rpow _ _ (fun i _ => (ha (z i)).le),
    ← finsetProd_rpow _ _ (fun i _ => (hc (z i)).le),← prod_mul_distrib] at h
  exact h

theorem aff_le (ha : ∀ i, 0 < A i) (hc : ∀ i, 0 < C i)
    (h : ∑ i, C i ≤ ∑ i, A i) (hne : (∑ i, C i) = (∑ i, A i) → A ≠ C) :
    siteAffinity A C < ∑ i, A i := by
  have hx : A ≠ C := fun he => hne (by rw [he]) he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hi' : √(A i) ≠ √(C i) := fun he => hi (sqrt_inj (ha i).le (hc i).le |>.mp he)
  have lt : (∑ i, 2*√(A i*C i)) < ∑ i, (A i+C i) := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
    · rw [sqrt_mul (ha j).le]
      nlinarith [sq_nonneg (√(A j)-√(C j)),sq_sqrt (ha j).le,sq_sqrt (hc j).le]
    · rw [sqrt_mul (ha i).le]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hi'),sq_sqrt (ha i).le,sq_sqrt (hc i).le]
  rw [← mul_sum,sum_add_distrib] at lt
  unfold siteAffinity
  linarith

def triple (A C F : X → ℝ) (n : ℕ) :=
  ∑ z : Fin n → X, min (min (iidMass A z) (iidMass C z)) (iidMass F z)

theorem triple_cap (ha : ∀ i, 0 < A i) (hc : ∀ i, 0 < C i) (hf : ∀ i, 0 < F i)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    triple A C F n ≤ siteAffinity (mix A C t) (mix A F (1/2)) ^ n := by
  refine le_trans ?_ (overlap_upper (fun i => (mix_pos ha hc t i).le)
    (fun i => (mix_pos ha hf (1/2) i).le) n)
  exact sum_le_sum fun z _ => le_min ((min_le_left _ _).trans (mix_bound ha hc ht z))
    ((min_le_min (min_le_left _ _) le_rfl).trans
      (mix_bound ha hf (by constructor <;> norm_num : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1) z))

end
end RenewalQEC.Distance.SuppG
