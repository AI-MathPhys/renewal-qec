import RenewalQEC.GPhysicalRisk

/-! # G.5. Negative and zero regimes without a cross-overlap lower bound -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Filter Topology
variable {p v w q r : ℝ}

theorem vanishing (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1)
    (hg : gamma p v w q r < 0) :
    ∃ a ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ m : ℕ in atTop,
      0 ≤ excess m p v w q r ∧ excess m p v w q r < a^(side m) := by
  obtain ⟨a,ha,hb⟩ := exists_between (exp_lt_one_iff.mpr hg)
  refine ⟨a,⟨(exp_pos _).trans ha,hb⟩,?_⟩
  filter_upwards [excess_root h hw hq hh hr a ha] with m hm
  have hp := (physical_sandwich h hw hq m).2.1
  have hs : 0 < (side m:ℝ) := by unfold side; positivity
  have hu := rpow_lt_rpow (rpow_nonneg hp _) hm hs
  rw [rpow_inv_rpow hp hs.ne',rpow_natCast] at hu
  exact ⟨hp,hu⟩

theorem risk_nonpositive (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1)
    (hg : gamma p v w q r ≤ 0) :
    Tendsto (fun m => log (1+excess m p v w q r)/(side m:ℝ)) atTop (𝓝 0) := by
  obtain ⟨t,ht,_,he⟩ := gamma_at h hw hq hh hr
  obtain ⟨ho,hf⟩ := oracle_ratio_limit h hw hq hh hr ht
  rw [← he] at hf
  have hd : Tendsto (fun m => (side m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun m => show m ≤ side m by unfold side; omega) tendsto_id)
  have hm := ((tendsto_const_nhds (x := (0:ℝ))).max hf).add
    ((tendsto_const_nhds (x := log 2)).div_atTop hd)
  rw [max_eq_left hg,zero_add] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm ?_ ?_
  · intro m
    have hp := (physical_sandwich h hw hq m).2.1
    exact div_nonneg (log_nonneg (le_add_of_nonneg_right hp)) (Nat.cast_nonneg _)
  intro m
  have hp := (physical_sandwich h hw hq m).2.1
  have hu := (physical_sandwich h hw hq m).2.2.trans (cross_upper h hw hq ht m)
  let u := oracleRatio m p v w q r t
  have hpos : 0 < u := ho m
  have hs : 0 < (side m:ℝ) := by unfold side; positivity
  change _ ≤ max 0 (log u/(side m:ℝ))+log 2/(side m:ℝ)
  have ht' : max 0 (log u) = log (max 1 u) := by
    rcases le_total 1 u with h'|h'
    · rw [max_eq_right h',max_eq_right (log_nonneg h')]
    rw [max_eq_left h',max_eq_left (log_nonpos hpos.le h'),log_one]
  rw [← zero_div (side m:ℝ),max_div_div_right hs.le,← add_div,ht',
    ← log_mul (by positivity) (by norm_num)]
  have h' : excess m p v w q r ≤ u := hu
  exact div_le_div_of_nonneg_right (log_le_log (by linarith)
    (by linarith [le_max_left 1 u,le_max_right 1 u])) hs.le

end
end RenewalQEC.Distance.Surface.Square
