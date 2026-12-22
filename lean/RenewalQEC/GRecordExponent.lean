import RenewalQEC.GGrid
import RenewalQEC.GMenuRule

/-! # G.3. Two syndrome records recover the exponent on the entire interval -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {S : Set ℝ} {ε C : ℝ}

theorem linear_small (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 1+C*((m:ℝ)+1) ≤ exp (widthD m*ε) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*C/ε^2))] with m hm
  have hl : 2*C ≤ (m:ℝ)*ε^2 := (div_le_iff₀ (by positivity)).mp hm
  let x := ((m:ℝ)+1)*ε
  have hx : 0 ≤ x := by unfold x; positivity
  have hh : C*((m:ℝ)+1) ≤ x^2/2 := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (m:ℝ)+1),
      show 0 ≤ ((m:ℝ)+1)*ε^2 by positivity]
  have h : 1 + x + x^2/2 ≤ exp x := by
    have h' := Real.sum_le_exp_of_nonneg hx 3
    norm_num [sum_range_succ,Nat.factorial] at h'
    linarith
  refine le_trans (by linarith : 1+C*((m:ℝ)+1) ≤ exp x) (exp_le_exp.mpr ?_)
  unfold x widthD
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem arbitrarily_small (hs : S ⊆ J) (hn : S.Nonempty) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 1+recordCost 2 m 0.03 S 2 ≤ exp (widthD m*ε) := by
  classical
  let a := ε/5
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨T,hf,ht,hj,h⟩ := net (show 0 < a/100 by positivity)
  letI := hf.fintype
  letI : Nonempty T := ht.to_subtype
  obtain ⟨C,_,hb⟩ := menu_bound (fun i : T => i.val) (fun i => hj i.property)
  filter_upwards [hb,linear_small ha] with m hm hl
  obtain ⟨g,hg⟩ := hm
  have hp : Sampling (cal m) S := fun v hv => sampling m _ (hs hv)
  have hu := (model.cost_bounds ((hs.trans interiorJ).trans Set.Ioo_subset_Ico_self)
    hn hp (fun x => deterministicDecoder (g x))).2
  rw [← le_sub_iff_add_le']
  refine hu.trans (csSup_le (hn.image _) (Set.forall_mem_image.mpr ?_))
  intro v hv
  obtain ⟨w,hw,he'⟩ := h v (hs hv)
  have hx : 1+paid 0.03 (cal m) (fun x => deterministicDecoder (g x)) w ≤ exp (widthD m*a) :=
    (add_le_add_right (hg ⟨w,hw⟩) 1).trans hl
  rw [le_sub_iff_add_le']
  refine (pay_ratio (hs hv) (hj hw) he' g).trans
    ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_)
  rw [factor,← exp_nat_mul,← exp_nat_mul,← exp_add]
  unfold a widthD
  push_cast
  congr 1
  ring

theorem interval_exponent (hs : S ⊆ J) (hn : S.Nonempty) :
    Tendsto (fun m => log (1+recordCost 2 m 0.03 S 2)/widthD m) atTop (𝓝 0) := by
  have h0 (m) : 0 ≤ recordCost 2 m 0.03 S 2 :=
    (model.cost_bounds ((hs.trans interiorJ).trans Set.Ioo_subset_Ico_self) hn
      (show Sampling (cal m) S from fun _ hv => sampling m _ (hs hv))
      (fun _ => design 2 m 0.03 0.03)).1
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun m =>
    hb.trans_le (div_nonneg (log_nonneg (by linarith [h0 m])) (width_pos _).le),?_⟩
  intro ε he
  filter_upwards [arbitrarily_small hs hn (half_pos he)] with m hm
  rw [div_lt_iff₀ (width_pos m)]
  have hl := log_le_log (by linarith [h0 m]) hm
  rw [log_exp] at hl
  nlinarith [width_pos m]

theorem interval_threshold :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      c*exp 0.00006^(2*m+1) ≤ D 2 m 0.03 J ∧
      c*exp 0.00006^(2*m+1) ≤ recordCost 2 m 0.03 J 1) ∧
    Tendsto (fun m => log (1+recordCost 2 m 0.03 J 2)/widthD m) atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := OneRecord.one_record interiorJ OneRecord.leftJ OneRecord.rightJ
  exact ⟨⟨c,hc,h.mono fun _ hm => ⟨hm.1,hm.2.2⟩⟩,interval_exponent
    (Set.Subset.refl J) ⟨_,OneRecord.leftJ⟩⟩

theorem more_records (hs : S ⊆ J) (hn : S.Nonempty) {k n : ℕ} (hk : k ≤ n) (m : ℕ) :
    recordCost 2 m 0.03 S n ≤ recordCost 2 m 0.03 S k := by
  have ho (v) : ∑ y, recordLaw 2 m 0.03 v y = 1 := by
    have h := observes_map (samples (source 2 0.03) (2*m+1)) (clean (n := 2*m)) v (fun _ => 1)
    simp only [mul_one] at h
    exact h.symm.trans (iid_one (source_one (by decide : 0 < 2) 0.03 v))
  have ha : Sampling (recordLaw 2 m 0.03) S :=
    ((model.source_sampling (hs.trans interiorJ)).samples_ok _).map _
  induction n, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    exact (model.data_processing ((hs.trans interiorJ).trans Set.Ioo_subset_Ico_self)
      hn (ha.samples_ok _) (drop_last _ ho n) m).trans ih

theorem fixed_budget (k : ℕ) (hk : 2 ≤ k) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, c ≤ recordCost 2 m 0.03 J k) ∧
    Tendsto (fun m => log (1+recordCost 2 m 0.03 J k)/widthD m) atTop (𝓝 0) ∧
    (∃ r ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ m : ℕ in atTop,
      recordCost 2 m 0.03 OneRecord.endpoints k ≤ r^(2*m+1)) := by
  have hn : J.Nonempty := ⟨_,OneRecord.leftJ⟩
  have hs := interiorJ.trans Set.Ioo_subset_Ico_self
  have hc : sInf J < cutoff 2 0.03 := by
    rw [J,csInf_Icc (by norm_num : (0.03:ℝ) ≤ 0.10)]
    exact (model.below_iff (interiorJ OneRecord.leftJ)).mp (active OneRecord.leftJ)
  obtain ⟨c,hc',h⟩ := model.budget_lower hs (show Set.OrdConnected J from Set.ordConnected_Icc)
    ⟨_,OneRecord.leftJ,_,OneRecord.rightJ,by norm_num⟩ hc (model.source_sampling interiorJ)
    (model.source_regular interiorJ isCompact_Icc hn) k
  obtain ⟨r,hr,hr'⟩ := OneRecord.two_threshold.2
  refine ⟨⟨c,hc',?_⟩,?_,⟨r,hr,hr'.mono fun m hm =>
    (more_records OneRecord.inside ⟨0.03,by simp [OneRecord.endpoints]⟩ hk m).trans hm⟩⟩
  · filter_upwards [h] with m hm
    exact (hm ((2*m+1)*k) (by unfold widthD; push_cast; exact (mul_comm _ _).le)).trans
      (record_bracket model interiorJ hn m k).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds interval_threshold.2 ?_ ?_
  · intro m
    have ha : Sampling (recordLaw 2 m 0.03) J :=
      ((model.source_sampling interiorJ).samples_ok _).map _
    have h0 : 0 ≤ recordCost 2 m 0.03 J k :=
      (model.cost_bounds hs hn (ha.samples_ok k) (fun _ => design 2 m 0.03 0.03)).1
    exact div_nonneg (log_nonneg (by linarith)) (width_pos m).le
  · intro m
    have ha : Sampling (recordLaw 2 m 0.03) J :=
      ((model.source_sampling interiorJ).samples_ok _).map _
    have h0 : 0 ≤ recordCost 2 m 0.03 J k :=
      (model.cost_bounds hs hn (ha.samples_ok k) (fun _ => design 2 m 0.03 0.03)).1
    exact div_le_div_of_nonneg_right (log_le_log (by linarith)
      (add_le_add_right (more_records (Set.Subset.refl J) hn hk m) 1)) (width_pos _).le

end
end RenewalQEC.Distance.TwoRecords
