import RenewalQEC.GPhysicalRates

/-! # G.5. Changing the recurrence on the center column without complementing the label -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
variable {p v w q r x y a b E : ℝ} {m : ℕ}

def away (a b : ℝ) := min a (1-b)

theorem ratios (ha : 0 < a) (hb : b < 1) (_hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) :
    let E := exp (|x-y|/away a b)
    1 ≤ E ∧ x ≤ E*y ∧ 1-x ≤ E*(1-y) := by
  let d := away a b
  have hd : 0 < d := lt_min ha (sub_pos.mpr hb)
  let e := exp (|x-y|/d)
  have he : 1 ≤ e := one_le_exp (div_nonneg (abs_nonneg _) hd.le)
  have hf := (div_le_iff₀ hd).mp
    (show |x-y|/d ≤ e-1 by unfold e; linarith [add_one_le_exp (|x-y|/d)])
  have hu : d ≤ y := (min_le_left _ _).trans hy.1
  have hl : d ≤ 1-y := (min_le_right _ _).trans (sub_le_sub_left hy.2 _)
  change 1 ≤ e ∧ x ≤ e*y ∧ 1-x ≤ e*(1-y)
  exact ⟨he,by linarith [le_abs_self (x-y),mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he)],
    by linarith [neg_le_abs (x-y),mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr he)]⟩

theorem center_ratio (he : 1 ≤ E) (hu : x ≤ E*y) (hl : 1-x ≤ E*(1-y)) (z : Site 2) :
    source 2 0.03 x z ≤ E*source 2 0.03 y z := by
  unfold source renewal site single
  push_cast
  split_ifs <;> linarith

theorem measured_ratio (he : 1 ≤ E) (hu : x ≤ E*y) (hl : 1-x ≤ E*(1-y))
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (z : Site 2) :
    measured 0.03 x r z ≤ E*measured 0.03 y r z := by
  unfold measured
  rw [mul_add,mul_left_comm E,mul_left_comm E]
  exact add_le_add (mul_le_mul_of_nonneg_left (center_ratio he hu hl z) (sub_nonneg.mpr hr.2.le))
    (mul_le_mul_of_nonneg_left (center_ratio he hu hl _) hr.1.le)

theorem recur_mass (h : Params p x q r) (ha : 0 < a) (hb : b < 1)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (o : Out m) :
    mass p x q r o ≤ exp ((|x-y|/away a b)*(side m:ℝ))*mass p y q r o := by
  obtain ⟨he,hu,hl⟩ := ratios ha hb hx hy
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  split
  · have he' (u : Pos m) : localLaw p x r u (s.1 u) ≤
        charge (|x-y|/away a b) u * localLaw p y r u (s.1 u) := by
      by_cases hu' : u.2 = center m
      · simpa only [localLaw,hu',charge,ite_true] using measured_ratio he hu hl h.late (s.1 u)
      simp [localLaw,charge,hu']
    have hi := prod_le_prod (s := univ) (fun u _ => local_nonneg h u (s.1 u)) (fun u _ => he' u)
    rw [prod_mul_distrib,total_charge] at hi
    unfold raw
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hi (flips_nonneg h.early _)
  simp

end
end RenewalQEC.Distance.Surface.Square
