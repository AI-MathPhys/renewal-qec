import RenewalQEC.DistanceTheorems

/-! # F.1 and F.3. Fixed-rate consequences for actual syndrome likelihoods -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

theorem split_ratio (hk : 0 < K) {p v : ℝ} (hp : 0 < p)
    (hr : p < 1/((K:ℝ)+1)) (hv : 0 < v) (hv' : v < 1)
    (R : ∀ m, Finset (Places m)) (j : ∀ m, Places m)
    (hR : ∀ m, (R m).card = m+1) (hj : ∀ m, j m ∈ R m) :
    let x := fun m => splitAt K (R m) (j m) false
    let W := fun m => experiment (source K p v) 0 (2*m) (clean (x m))
    Tendsto (fun m => W m (!label (x m))/W m (label (x m))) atTop (𝓝 (v/(1-v))) ∧
    ∀ᶠ m in atTop, 0 < W m (label (x m)) := by
  let a := 1-K*p-p*(1-v)
  let b := p*(1-v)
  let c := p*v
  have hb := mul_pos hp (sub_pos.mpr hv')
  have hc := mul_pos hp hv
  have hca : c < a := by
    have := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp hr
    unfold a c; nlinarith
  have ha : 0 < a := hc.trans hca
  have ht := split_limit ha hb hc.le hca
  rw [show p*v/(p*(1-v)) = v/(1-v) by field_simp] at ht
  dsimp only
  constructor
  · refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    obtain ⟨h0,h1⟩ := mixed_scores hk hm (R m) (hR m) (j m) (hj m) false a b c p
    change _ = experiment (site K a b c p) 0 (2*m) _ _ / experiment (site K a b c p) 0 (2*m) _ _
    unfold splitAt
    rw [h0,h1,div_pow,pow_succ]
    change (c + a * (c^m / a^m))/(b * (1 + c^m/a^m)) = _
    have hb' : 0 < b := hb
    have hc' : 0 < c := hc
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop 0] with m hm
    apply lt_of_lt_of_eq _ (mixed_scores hk hm (R m) (hR m) (j m) (hj m) false a b c p).1.symm
    have hb' : 0 < b := hb
    have hc' : 0 < c := hc
    positivity

theorem enduring_disagreement (hk : 2 ≤ K) {p : ℝ} (hp : 0 < p)
    (hr : p < 1/((K:ℝ)+1)) :
    ∀ᶠ m in atTop, ∃ y : Record K (2*m), ∃ l : Bool,
      let A := experiment (source K p p) 0 (2*m) y
      let B := experiment (source K p (3/4)) 0 (2*m) y
      0 < A l ∧ A (!l) < A l ∧ 0 < B l ∧ B l < B (!l) := by
  let R (m : ℕ) := (Finset.univ : Finset (Places m)).filter (fun i => i.val < m+1)
  have hR (m) : (R m).card = m+1 := by
    let e : Fin (m+1) ↪ Places m := ⟨fun i => ⟨i.val,by omega⟩,
      fun _ _ h => Fin.ext (congrArg (fun x : Places m => x.val) h)⟩
    have he : R m = Finset.univ.map e := by
      ext i
      simp only [R,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun hi => ⟨⟨i.val,hi⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.isLt⟩
    rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have hj (m) : (0 : Places m) ∈ R m := by simp [R]
  have hu := (source_regime hk hp hr).1
  have hk' : 0 < K := by omega
  obtain ⟨ha,ha'⟩ := split_ratio hk' hp hr hp (by linarith) R (fun _ => 0) hR hj
  obtain ⟨hb,hb'⟩ := split_ratio hk' hp hr (v := 3/4) (by norm_num) (by norm_num) R
    (fun _ => 0) hR hj
  filter_upwards [ha',hb',ha.eventually_lt_const
    ((div_lt_one (by linarith : 0 < 1-p)).mpr (by linarith)),
    hb.eventually_const_lt (by norm_num : (1:ℝ) < (3/4)/(1-3/4))] with m h1 h2 h3 h4
  exact ⟨_,_,h1,(div_lt_one h1).mp h3,h2,(one_lt_div h2).mp h4⟩

theorem distance_first (hk : 2 ≤ K) {p : ℝ} (hp : 0 < p)
    (hr : p < 1/((K:ℝ)+2)) :
    let B := source K p (3/4)
    let Q := markov K (1-K*p) p
    Tendsto (fun n => deploy B Q 0 n / oracle B 0 n) atTop atTop := by
  let h := 1-K*p
  let B := source K p (3/4)
  let Q := markov K h p
  have hh : 2*p < h := by
    have := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+2)).mp hr
    unfold h; nlinarith
  have ha : 0 < h-p/4 := by linarith
  have hl := Real.log_pos ((one_lt_div ha).mpr (show h-p/4 < h by linarith))
  let c := Real.log (h/(h-p/4))/4
  have hc : 0 < c := by unfold c; positivity
  have ht := (exact_B_log_ratio hk hp hr).eventually_const_lt
    (show c < Real.log (h/(h-p/4))/2 by unfold c; linarith)
  have hd := Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  have hn : ∀ z, 0 ≤ B z := renew_nn hp (by linarith : p < h) (by norm_num) (by norm_num)
  have hr' : p < 1/((K:ℝ)+1) := hr.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  obtain ⟨hH,_,u,hu⟩ := H_max hk hp hr' (v := 3/4) (by norm_num) (by norm_num)
  rw [← hu] at hH
  apply tendsto_atTop_mono' atTop _ hd
  filter_upwards [ht] with n hnt
  have ho : 0 < oracle B 0 n := oracle_positive hn hH ⟨le_rfl,zero_le_one⟩ n
  have hm : 0 < deploy B Q 0 n := ho.trans_le (bayesRisk_le_risk _ _)
  apply (Real.le_log_iff_exp_le (div_pos hm ho)).mp
  have hnt' : c * ((n+1 : ℕ) : ℝ) < Real.log (deploy B Q 0 n / oracle B 0 n) :=
    (lt_div_iff₀ (by positivity : (0:ℝ) < ((n+1:ℕ):ℝ))).mp hnt
  push_cast at hnt'
  change c * (n:ℝ) ≤ Real.log (deploy B Q 0 n / oracle B 0 n)
  linarith


end
end RenewalQEC.Distance
