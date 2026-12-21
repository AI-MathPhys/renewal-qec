import RenewalQEC.DistanceOverlap

/-! # F.3. Exact tilted likelihood identity on a finite alphabet with zero masses -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance
namespace Overlap

variable {X : Type*} [Fintype X] {P Q : X → ℝ}

def logRatio (P Q : X → ℝ) (x : X) := Real.log (P x) - Real.log (Q x)

theorem centered (e : X ≃ X) (ep : ∀ x, P (e x) = Q x) (eq : ∀ x, Q (e x) = P x) :
    ∑ x, tilt P Q x * logRatio P Q x = 0 := by
  let f (x : X) := tilt P Q x * logRatio P Q x
  have h (x) : f (e x) = -f x := by
    simp only [f,tilt,logRatio,ep,eq,mul_comm (Q x) (P x)]
    ring
  have he := e.sum_comp f
  simp only [h,Finset.sum_neg_distrib] at he
  change ∑ x, f x = 0
  linarith

theorem scalar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b = Real.sqrt (a * b) * Real.exp (-|Real.log a - Real.log b| / 2) := by
  rcases ha.eq_or_lt with h|hp
  · simp [← h,min_eq_left hb]
  rcases hb.eq_or_lt with h|hq
  · simp [← h,min_eq_right ha]
  apply Real.log_injOn_pos (lt_min hp hq) (mul_pos (Real.sqrt_pos.mpr (mul_pos hp hq))
    (Real.exp_pos _))
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,Real.log_sqrt
    (mul_nonneg ha hb),Real.log_mul hp.ne' hq.ne']
  rcases le_total a b with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hp h))]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hq h))]
    ring

theorem exact_tilt (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hh : 0 < siteAffinity P Q) (d : ℕ) :
    overlap P Q d = siteAffinity P Q ^ d *
      ∑ z : Fin d → X, iidMass (tilt P Q) z * Real.exp (-|∑ i, logRatio P Q (z i)| / 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : siteAffinity P Q ^ d * iidMass (tilt P Q) z =
      Real.sqrt (iidMass P z * iidMass Q z) := by
    unfold iidMass tilt
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      mul_div_cancel₀ _ (pow_pos hh d).ne',← Finset.prod_mul_distrib,
      Real.sqrt_prod _ (fun i _ => mul_nonneg (hp _) (hq _))]
  rw [← mul_assoc,he,scalar (a := iidMass P z) (b := iidMass Q z)
    (Finset.prod_nonneg fun _ _ => hp _) (Finset.prod_nonneg fun _ _ => hq _)]
  by_cases h : ∀ i, P (z i) ≠ 0 ∧ Q (z i) ≠ 0
  · unfold logRatio iidMass
    rw [Real.log_prod (fun i _ => (h i).1),Real.log_prod (fun i _ => (h i).2),
      Finset.sum_sub_distrib]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    by_cases h0 : P (z i) = 0
    · have e : iidMass P z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      simp [e]
    · have e : iidMass Q z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hi h0)
      simp [e]

theorem zero (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hh : siteAffinity P Q = 0) {d : ℕ} (hd : d ≠ 0) : overlap P Q d = 0 := by
  have h := overlap_upper hp hq d
  rw [hh,zero_pow hd] at h
  exact le_antisymm h (Finset.sum_nonneg fun _ _ => le_min
    (Finset.prod_nonneg fun _ _ => hp _) (Finset.prod_nonneg fun _ _ => hq _))

end Overlap
end
end RenewalQEC.Methods
