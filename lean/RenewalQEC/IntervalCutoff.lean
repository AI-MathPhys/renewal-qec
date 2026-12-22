import RenewalQEC.IntervalSum
import RenewalQEC.IntervalOdds

/-! # Theorem 3(i). Sharp cutoff for the whole renewal family.

The liminf is taken in the extended nonnegative reals. This matters for
intervals on which the minimax penalty may diverge. The real-valued
eventual lower bound is proved first.
-/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Filter Topology
variable {K m : ℕ} {p v u : ℝ} {V : Set ℝ}

theorem Model.moving_pair_floor (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (hv : v ∈ Set.Ioo (0:ℝ) (cutoff K p)) (hi : V ∈ 𝓝 v) :
    ∃ u c : ℝ, 0 < u ∧ 0 < c ∧ ∀ᶠ m in atTop,
      v+displacement u m ∈ V ∧ v-displacement u m ∈ V ∧
      c ≤ minimax (table K m p (v+displacement u m)) (table K m p (v-displacement u m)) := by
  have hv' : v ∈ Set.Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans G.critical.2⟩
  let q := group K p v
  let A := first K p v
  let R := -last p v / A
  let u := stepSize A
  let B := (3*R+4)/((1-q)/2)
  let H := 2*u/v
  let D := exp (-(H+H^2)/(q*(1-q)/2)^2)
  have hq : q ∈ Set.Ioo (0:ℝ) 1 := G.group_range hv.1
  have hq0 := hq.1
  have hq1 := sub_pos.mpr hq.2
  have hA : 0 < A := (G.sign hv).1
  have hR : 0 < R := div_pos (neg_pos.mpr (G.sign hv).2) hA
  have he : -R*A = last p v := by unfold R; field_simp
  have hu : 0 < u := add_pos (mul_pos (by norm_num) hA) (log_pos (by norm_num))
  have hB : 1 ≤ B := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hB' : 3*R+4 ≤ B*((1-q)/2) := by unfold B; rw [div_mul_cancel₀ _ (by positivity)]
  have hH : 0 < H := div_pos (by positivity) hv.1
  have hD : 0 < D := exp_pos _
  refine ⟨u,share K B D/16,hu,div_pos (share_pos K B hD) (by norm_num),?_⟩
  filter_upwards [G.alternatives hv hi hu, distance_grows K,large_distance 16,
    large_distance (8*B/((1-q)/2)),large_distance (H/(q*(1-q)/2))]
    with m hm hd hs hroom hchange
  let s := √((2:ℝ)*m+1)
  obtain ⟨hl,hr,hl',hr',hlt,hrt,hel,her⟩ := hm
  let P := G.law hd hr'
  let Q := G.law hd hl'
  have hsp : 0 < s := by unfold s; positivity
  have h1 := (div_le_iff₀ (by positivity : 0 < (1-q)/2)).mp hroom
  have h2 := (div_le_iff₀ (by positivity : 0 < q*(1-q)/2)).mp hchange
  have hf {w : ℝ} (hw : w ∈ Set.Ioo (0:ℝ) 1) (hw' : |w-v| = u/s) :
      ∀ k j : ℕ, (k:ℝ)+j=s^2 → |center q k j| ≤ s →
      D*mass q k j ≤ mass (group K p w) k j := by
    intro k j hn ht
    refine change_mass hq (G.group_range hw.1) hsp hn ht hH ?_ ?_
    · refine (mul_le_mul_of_nonneg_right (G.group_change hv' hw) hsp.le).trans ?_
      rw [hw']
      unfold H
      have hvp := hv.1
      field_simp
      exact le_rfl
    · change H ≤ s*(q*(1-q))/2
      change H ≤ s*(q*(1-q)/2) at h2
      linarith
  have ha := G.odds_growth hv' hr' hrt.le
  have hb := G.odds_growth hl' hv' hlt.le
  have hP : 0 < bayesRisk P.tab := G.pos (hV hr) m
  have hQ : 0 < bayesRisk Q.tab := G.pos (hV hl) m
  have hw : Window P Q s q A R B D := by
    refine ⟨(sq_sqrt (by positivity)).symm,hs,hq,G.group_large hv',hA,hR,hB,hB',
      ?_,ha.1,hb.1,?_,?_,hD,hP,hQ,G.normalizer hd hr' her,G.normalizer hd hl' hel,
      hf hr' ?_,hf hl' ?_⟩
    · rw [mul_comm _ s]
      exact h1
    · rw [he]
      change last p v + displacement u m ≤ last p (v+displacement u m)
      simpa using ha.2
    · rw [he]
      change last p (v-displacement u m) ≤ last p v-displacement u m
      linarith [hb.2]
    · rw [add_sub_cancel_left,abs_of_pos (show 0 < displacement u m from div_pos hu hsp)]
      rfl
    · rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos
        (show 0 < displacement u m from div_pos hu hsp)]
      rfl
  refine ⟨hr,hl,?_⟩
  change share K B D/16 ≤ minimax P.tab Q.tab
  linarith only [hw.total.trans (lower_sum P Q hP hQ)]

theorem Model.local_floor (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (hv : v ∈ Set.Ioo (0:ℝ) (cutoff K p)) (hi : V ∈ 𝓝 v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, c ≤ penalty K m p V := by
  obtain ⟨u,c,_,hc,hu⟩ := G.moving_pair_floor hV hv hi
  refine ⟨c,hc,?_⟩
  filter_upwards [hu] with m hm
  exact hm.2.2.trans (G.pair_lower hV hm.1 hm.2.1 m)

theorem Model.necessity (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (ho : Set.OrdConnected V) (hn : ∃ a ∈ V, ∃ b ∈ V, a < b)
    (h : sInf V < cutoff K p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, c ≤ penalty K m p V := by
  obtain ⟨v,hv,hi⟩ := G.interior hV ho hn h
  exact G.local_floor hV hv hi

theorem Model.liminf_pos (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (ho : Set.OrdConnected V) (hn : ∃ a ∈ V, ∃ b ∈ V, a < b)
    (h : sInf V < cutoff K p) :
    0 < liminf (fun m => ENNReal.ofReal (penalty K m p V)) atTop := by
  obtain ⟨c,hc,hu⟩ := G.necessity hV ho hn h
  exact (ENNReal.ofReal_pos.mpr hc).trans_le (le_liminf_of_le (by isBoundedDefault)
    (hu.mono fun _ h' => ENNReal.ofReal_le_ofReal h'))

/-- Both directions on the original ideal record experiment. The set can
include zero, be open or half-open, and have supremum one. -/
theorem sharp_cutoff (hk : 2 ≤ K) (hp : 0 < p) (hr : p ≤ 1/((K:ℝ)+17))
    (hV : V ⊆ Set.Ico 0 1) (ho : Set.OrdConnected V)
    (hn : ∃ a ∈ V, ∃ b ∈ V, a < b) :
    (Tendsto (fun m => penalty K m p V) atTop (𝓝 0) ↔ cutoff K p ≤ sInf V) ∧
    Tendsto (fun m => worst (Set.Ico (cutoff K p) 1) p (design K m p (cutoff K p)))
      atTop (𝓝 0) ∧
    (sInf V < cutoff K p → 0 < liminf (fun m => ENNReal.ofReal (penalty K m p V)) atTop) := by
  have G : Model K p := ⟨hk,hp,hr⟩
  have hne : V.Nonempty := by obtain ⟨a,ha,_⟩ := hn; exact ⟨a,ha⟩
  refine ⟨⟨?_,G.sufficiency hV hne⟩,G.design_limit ⟨cutoff K p,le_rfl,G.critical.2⟩
    (Set.Subset.rfl),G.liminf_pos hV ho hn⟩
  intro ht
  by_contra! h
  obtain ⟨c,hc,hu⟩ := G.necessity hV ho hn h
  exact hc.not_ge (ge_of_tendsto ht hu)

end
end RenewalQEC.Distance.Interval
