import RenewalQEC.GPhysicalP5

/-! # G.5. Uniform convergence in the tilt and regularity of the physical limit -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology SuppG
variable {p v w q r t u : ℝ}

theorem tilt_log_range {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : exp (-C)*b ≤ a) (hr : a ≤ exp C*b) :
    |log a-log b| ≤ C := by
  have h1 := log_le_log (mul_pos (exp_pos _) hb) hl
  have h2 := log_le_log ha hr
  rw [log_mul (exp_pos _).ne' hb.ne',log_exp] at h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem tilt_term {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : exp (-C)*b ≤ a) (hr : a ≤ exp C*b) (t u : ℝ) :
    a^t*b^(1-t) ≤ exp (C*|t-u|)*(a^u*b^(1-u)) := by
  have he := (le_abs_self ((log a-log b)*(t-u))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (tilt_log_range ha hb hl hr)
      (abs_nonneg _)))
  rw [rpow_def_of_pos ha,rpow_def_of_pos hb,rpow_def_of_pos ha,rpow_def_of_pos hb,
    ← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith

theorem tilt_comparison (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) (t u : ℝ) :
    H m p v w q r t ≤ exp ((bound v w r * (side m:ℝ))*|t-u|)*H m p v w q r u := by
  unfold H moment
  rw [mul_sum]
  refine sum_le_sum fun o _ => ?_
  exact tilt_term (attainable h hq _) (attainable {h with recur := hw} hq _)
    (likelihoods h hw o).1 (likelihoods h hw o).2 t u

theorem tilt_lip (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |normLog m p v w r t q - normLog m p v w r u q| ≤ bound v w r*|t-u| := by
  have hd : 0 < (side m:ℝ) := by unfold side; positivity
  have h1 := tilt_comparison h hw hq m t u
  have h2 := tilt_comparison h hw hq m u t
  rw [abs_sub_comm u t,mul_comm (exp _),← div_le_iff₀ (exp_pos _),div_eq_inv_mul,← exp_neg] at h2
  rw [normLog,normLog,← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd,mul_right_comm]
  exact tilt_log_range (H_pos h hw ht m) (H_pos h hw hu m) h2 h1

theorem ceiling_lip (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |ceiling p v w q r t - ceiling p v w q r u| ≤ bound v w r*|t-u| :=
  le_of_tendsto ((physical_P4 h hw hq hh hr ht).sub (physical_P4 h hw hq hh hr hu)).abs
    (Eventually.of_forall fun m => tilt_lip h hw hq m ht hu)

theorem ceiling_cont (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ContinuousOn (ceiling p v w q r) (Set.Icc (0:ℝ) 1) := by
  have hn : 0 ≤ bound v w r :=
    (ratio_nonneg h.recur hw h.late).trans (le_max_left _ _)
  refine LipschitzOnWith.continuousOn (K := ⟨bound v w r,hn⟩) ?_
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t ht u hu
  rw [Real.dist_eq,Real.dist_eq]
  exact ceiling_lip h hw hq hh hr ht hu

theorem ceiling_convex (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (ceiling p v w q r) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb he
  have hu := convex_Icc (0:ℝ) 1 hx hy ha hb he
  apply (block_lub h hw hh hr hu).2
  rintro _ ⟨T,rfl⟩
  refine (T.convex.2 hx hy ha hb he).trans ?_
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((block_lub h hw hh hr hx).1 (Set.mem_range_self T)) ha)
    (mul_le_mul_of_nonneg_left ((block_lub h hw hh hr hy).1 (Set.mem_range_self T)) hb)

end
end RenewalQEC.Distance.Surface.Square
