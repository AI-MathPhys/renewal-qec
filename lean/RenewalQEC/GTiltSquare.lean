import RenewalQEC.GPhysicalTail

/-! # G.5. Normalization and expectation under the physical tilted distribution -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset SuppG
variable {p v w q r t : ℝ} {m : ℕ}

def H (m : ℕ) (p v w q r t : ℝ) :=
  moment (@mass m p v q r) (fun o => mass p w q r (opposite o)) t

theorem H_pos (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (m : ℕ) : 0 < H m p v w q r t :=
  (exp_pos _).trans_le (square_P2 h hw m ht).1

theorem tilt_nn (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (z : Out m × Pair m) : 0 ≤ tiltMass m p v w q r t z :=
  div_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg (mass_nonneg h _) _)
    (rpow_nonneg (mass_nonneg {h with recur := hw} _) _))
    (kernel_nonneg h hw _ _)) (H_pos h hw ht m).le

theorem tilt_one (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (m : ℕ) : ∑ z, tiltMass m p v w q r t z = 1 := by
  have he (o : Out m) : weight t (mass p v q r o) (mass p w q r (opposite o)) *
      (∑ s, kernel p v w q r o s) = weight t (mass p v q r o) (mass p w q r (opposite o)) := by
    by_cases hp : 0 < mass p v q r o
    · rw [kernel_one hp ((common_support h hw o).mp hp),mul_one]
    have ha := le_antisymm (not_lt.mp hp) (mass_nonneg h o)
    have hb := le_antisymm (not_lt.mp (mt (common_support h hw o).mpr hp))
      (mass_nonneg {h with recur := hw} _)
    rcases ht.1.eq_or_lt with ht'|ht'
    · rw [← ht',weight,hb]; simp
    · rw [weight,ha,zero_rpow ht'.ne']; simp
  rw [Fintype.sum_prod_type]
  simp only [tiltMass,joint,← sum_div,← mul_sum,he]
  exact div_self (H_pos h hw ht m).ne'

theorem disagreements_cap (s : Pair m) : disagreements s ≤ (side m)^2 := by
  rw [volume]
  exact (card_filter_le _ _).trans (by simp [side,sq])

theorem physical_mean (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ∃ C : ℕ, ∀ m : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∑ z : Out m × Pair m, tiltMass m p v w q r t z * (disagreements (coupled z.2):ℝ)) ≤
        (C:ℝ)*side m+(side m:ℝ)^2*exp (-(side m:ℝ)) := by
  obtain ⟨C,hC⟩ := physical_tail h hw hh hr
  refine ⟨C,fun m t ht => ?_⟩
  refine expected_disagreements _ _ (tilt_nn h hw ht) (tilt_one h hw ht m)
    (fun z => C*side m < disagreements (coupled z.2)) (by positivity)
    (fun z => ?_) (fun z hz => ?_) (hC m t ht)
  · exact_mod_cast disagreements_cap (coupled z.2)
  · exact_mod_cast not_lt.mp hz

end
end RenewalQEC.Distance.Surface.Square
