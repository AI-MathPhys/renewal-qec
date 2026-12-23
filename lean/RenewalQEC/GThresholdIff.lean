import RenewalQEC.GColumnTheorem
import RenewalQEC.GWordCost

/-! # C.3. Exact exponent threshold for all sets between the pair and the interval. -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Filter Topology Interval
variable {S : Set ℝ}

theorem zero_records (hs : S ⊆ J) (hn : S.Nonempty) (m : ℕ) :
    recordCost 2 m 0.03 S 0 = D 2 m 0.03 S := by
  unfold recordCost
  rw [show samples (recordLaw 2 m 0.03) 0 = fun _ _ => (1:ℝ) by
    funext v x; simp [samples,iidMass]]
  exact model.no_information ((hs.trans interiorJ).trans Set.Ioo_subset_Ico_self)
    hn (fun _ => zero_le_one) (by simp) _

theorem threshold_iff (hs : S ⊆ J) (hv : 0.03 ∈ S) (hw : 0.10 ∈ S) (k : ℕ) :
    Tendsto (fun m => log (1+recordCost 2 m 0.03 S k)/widthD m) atTop (𝓝 0) ↔ 2 ≤ k := by
  have hn : S.Nonempty := ⟨_,hv⟩
  have h0 (m) : 0 ≤ recordCost 2 m 0.03 S k :=
    (model.cost_bounds ((hs.trans interiorJ).trans Set.Ioo_subset_Ico_self) hn
      (show Sampling (samples (recordLaw 2 m 0.03) k) S from
        (((model.source_sampling (hs.trans interiorJ)).samples_ok _).map _).samples_ok _)
      (fun _ => design 2 m 0.03 0.03)).1
  constructor
  · intro ht
    by_contra hk
    obtain ⟨c,hc,h⟩ := OneRecord.one_record (hs.trans interiorJ) hv hw
    have hd : Tendsto widthD atTop atTop := tendsto_atTop_mono
      (fun m => show (m:ℝ) ≤ widthD m by unfold widthD; linarith [Nat.cast_nonneg (α := ℝ) m])
      tendsto_natCast_atTop_atTop
    have hh : Tendsto (fun m => log c/widthD m + 0.00006) atTop (𝓝 0.00006) := by
      simpa using ((tendsto_const_nhds (x := log c)).div_atTop hd).add_const 0.00006
    apply (show ¬ (0.00006:ℝ) ≤ 0 by norm_num)
    refine le_of_tendsto_of_tendsto hh ht ?_
    filter_upwards [h] with m hm
    have hx := hm.2.2.trans (more_records hs hn (show k ≤ 1 by omega) m)
    have hu := log_le_log (mul_pos hc (pow_pos (exp_pos _) _))
      (hx.trans (le_add_of_nonneg_left zero_le_one))
    rw [log_mul hc.ne' (by positivity),log_pow,log_exp] at hu
    push_cast at hu
    rw [show log c/widthD m + 0.00006 = (log c+0.00006*widthD m)/widthD m by
      rw [add_div,mul_div_cancel_right₀ _ (width_pos m).ne']]
    exact div_le_div_of_nonneg_right (by unfold widthD; linarith only [hu]) (width_pos m).le
  intro hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (interval_exponent hs hn)
    (fun m => div_nonneg (log_nonneg (by linarith [h0 m])) (width_pos _).le) ?_
  exact fun m => div_le_div_of_nonneg_right (log_le_log (by linarith [h0 m])
    (add_le_add_right (more_records hs hn hk m) 1)) (width_pos m).le

theorem Words.oracle_chain {v : ℝ} {m : ℕ} (hv : v ∈ J) (hm : 1 ≤ m) :
    0.17*(0.313:ℝ)^(2*m+1)/((2*m+1:ℕ)+1:ℝ) ≤ Words.centerMass m v ∧
    Words.centerMass m v ≤ Words.optRisk m v ∧ Words.optRisk m v ≤ 4*(0.345:ℝ)^(2*m+1) := by
  refine ⟨?_,Words.center_floor hv hm,Words.oracle_cap hv m⟩
  obtain ⟨⟨al,au⟩,⟨bl,_⟩,_⟩ := Words.ranges hv
  have ha : 0 < Words.a v := by linarith
  have hb : 0 < Words.b v := by linarith
  have h1 : 0.313 ≤ 2*√(Words.a v*Words.b v) := by
    have hx : 0.1565 ≤ √(Words.a v*Words.b v) := le_sqrt_of_sq_le (by nlinarith)
    linarith
  have h2 : 0.17 ≤ √(Words.b v/Words.a v) :=
    le_sqrt_of_sq_le ((le_div_iff₀ ha).mpr (by linarith))
  rw [mul_comm (0.17:ℝ),mul_div_right_comm]
  exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h1 _)
    (by positivity)) h2 (by norm_num) (by positivity)

end
end RenewalQEC.Distance.TwoRecords
