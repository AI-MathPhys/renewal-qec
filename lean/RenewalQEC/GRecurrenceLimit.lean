import RenewalQEC.GRecurrence

/-! # G.5. A uniform modulus for changes of either recurrence -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset SuppG Filter Topology
variable {p v w q r x y a b t : ℝ} {m : ℕ}

theorem two_sided {X Y A B E : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 0 ≤ E)
    (hl : X ≤ E*A) (hr : Y ≤ E*B) (ht : t ∈ rangeT) :
    X^t * Y^(1-t) ≤ E*(A^t*B^(1-t)) := by
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ht
  refine le_trans ?_ (Match.scale_weight ht he ha hb).le
  exact mul_le_mul (rpow_le_rpow hx hl ht'.1) (rpow_le_rpow hy hr (sub_nonneg.mpr ht'.2))
    (rpow_nonneg hy _) (rpow_nonneg (mul_nonneg he ha) _)

theorem interior_rate (ha : 0 < a) (hb : b < 1) (hx : x ∈ Set.Icc a b) : x ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩

def changeCost (a b v w x y : ℝ) := max (|v-x|/away a b) (|w-y|/away a b)

theorem recur_moment (h : Params p v q r) (ha : 0 < a) (hb : b < 1)
    (hv : v ∈ Set.Icc a b) (hw : w ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (ht : t ∈ rangeT) (m : ℕ) :
    H m p v w q r t ≤ exp (changeCost a b v w x y*(side m:ℝ))*H m p x y q r t := by
  have h' : Params p w q r := {h with recur := interior_rate ha hb hw}
  have hi : Params p x q r := {h with recur := interior_rate ha hb hx}
  have hj : Params p y q r := {h with recur := interior_rate ha hb hy}
  unfold H moment
  rw [mul_sum]
  refine sum_le_sum fun o _ => two_sided (mass_nonneg h o) (mass_nonneg h' _)
    (mass_nonneg hi _) (mass_nonneg hj _) (exp_pos _).le ?_ ?_ ht
  · exact (recur_mass h ha hb hv hx o).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
      (mass_nonneg hi _))
  exact (recur_mass h' ha hb hw hy _).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))
    (mass_nonneg hj _))

theorem recur_limit (h : Params p v q r) (ha : 0 < a) (hb : b < 1)
    (hv : v ∈ Set.Icc a b) (hw : w ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (ht : t ∈ rangeT)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    |ceiling p v w q r t - ceiling p x y q r t| ≤ changeCost a b v w x y := by
  have hi : Params p x q r := {h with recur := interior_rate ha hb hx}
  refine le_of_tendsto ((physical_P4 h (interior_rate ha hb hw) hq hh hr ht).sub
    (physical_P4 hi (interior_rate ha hb hy) hq hh hr ht)).abs (Eventually.of_forall fun m => ?_)
  have hd : 0 < (side m:ℝ) := by unfold side; positivity
  have h1 := recur_moment h ha hb hv hw hx hy ht m
  have h2 := recur_moment hi ha hb hx hy hv hw ht m
  rw [changeCost,abs_sub_comm x v,abs_sub_comm y w,mul_comm (exp _),
    ← div_le_iff₀ (exp_pos _),div_eq_inv_mul,← exp_neg] at h2
  rw [normLog,normLog,← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact tilt_log_range (H_pos h (interior_rate ha hb hw) ht m) (H_pos hi (interior_rate ha hb hy) ht m) h2 h1

end
end RenewalQEC.Distance.Surface.Square
