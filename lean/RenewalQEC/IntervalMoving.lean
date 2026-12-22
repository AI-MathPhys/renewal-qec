import RenewalQEC.IntervalConflict

/-! # Interior points and local alternatives in an arbitrary interval -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Filter Topology

variable {K m : ℕ} {p v u : ℝ} {V : Set ℝ}

def displacement (u : ℝ) (m : ℕ) := u / √((2:ℝ)*m+1)

theorem moving_zero (u : ℝ) : Tendsto (displacement u) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => √((2:ℝ)*m+1)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ))
      (fun m => by dsimp; linarith [Nat.cast_nonneg (α := ℝ) m]) tendsto_natCast_atTop_atTop)
  exact tendsto_const_nhds.div_atTop ht

theorem Model.interior (_G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (ho : Set.OrdConnected V) (hn : ∃ a ∈ V, ∃ b ∈ V, a < b)
    (h : sInf V < cutoff K p) :
    ∃ v ∈ Set.Ioo (0:ℝ) (cutoff K p), V ∈ 𝓝 v := by
  obtain ⟨a,ha,b,hb,hab⟩ := hn
  have hs : ∃ x ∈ V, x < min b (cutoff K p) := by
    by_contra! hx
    have hl := le_csInf (show V.Nonempty from ⟨a,ha⟩) hx
    have hu := csInf_le (show BddBelow V from ⟨0,fun _ hv => (hV hv).1⟩) ha
    exact (lt_min (hu.trans_lt hab) h).not_ge hl
  obtain ⟨x,hx,hx'⟩ := hs
  obtain ⟨v,h1,h2⟩ := exists_between hx'
  exact ⟨v,⟨(hV hx).1.trans_lt h1,h2.trans_le (min_le_right _ _)⟩,
    mem_of_superset (Ioo_mem_nhds h1 (h2.trans_le (min_le_left _ _)))
      (Set.Ioo_subset_Icc_self.trans (ho.out hx hb))⟩

theorem Model.alternatives (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) (cutoff K p))
    (hV : V ∈ 𝓝 v) (hu : 0 < u) :
    ∀ᶠ m : ℕ in atTop,
      let l := v-displacement u m
      let r := v+displacement u m
      l ∈ V ∧ r ∈ V ∧ l ∈ Set.Ioo (0:ℝ) 1 ∧ r ∈ Set.Ioo (0:ℝ) 1 ∧
      l < v ∧ v < r ∧ inner K p l < outer K p l ∧ inner K p r < outer K p r := by
  have h : V ∩ Set.Ioo 0 (cutoff K p) ∈ 𝓝 v :=
    inter_mem hV (Ioo_mem_nhds hv.1 hv.2)
  have hl : Tendsto (fun m => v-displacement u m) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).sub (moving_zero u)
  have hr : Tendsto (fun m => v+displacement u m) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).add (moving_zero u)
  filter_upwards [hl h,hr h] with m hm hn
  change v-displacement u m ∈ V ∩ Set.Ioo 0 (cutoff K p) at hm
  change v+displacement u m ∈ V ∩ Set.Ioo 0 (cutoff K p) at hn
  have hm' : v-displacement u m ∈ Set.Ioo (0:ℝ) 1 := ⟨hm.2.1,hm.2.2.trans G.critical.2⟩
  have hn' : v+displacement u m ∈ Set.Ioo (0:ℝ) 1 := ⟨hn.2.1,hn.2.2.trans G.critical.2⟩
  have hd : 0 < displacement u m := by unfold displacement; positivity
  exact ⟨hm.1,hn.1,hm',hn',sub_lt_self _ hd,lt_add_of_pos_right _ hd,
    (G.below_iff hm').mpr hm.2.2,(G.below_iff hn').mpr hn.2.2⟩

theorem Model.moving_lower (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (hv : v ∈ Set.Ioo (0:ℝ) (cutoff K p)) (hi : V ∈ 𝓝 v) (hu : 0 < u) :
    ∀ᶠ m in atTop, ∃ (hd : (K:ℝ)+1 < 2^(2*m+1))
        (hr : v+displacement u m ∈ Set.Ioo (0:ℝ) 1)
        (hl : v-displacement u m ∈ Set.Ioo (0:ℝ) 1),
      quadSum (2*m+1) (witness (G.law hd hr) (G.law hd hl)) ≤ 8*penalty K m p V := by
  filter_upwards [distance_grows K,G.alternatives hv hi hu] with m hd h
  obtain ⟨hl,hr,hl',hr',_⟩ := h
  exact ⟨hd,hr',hl',(lower_sum (G.law hd hr') (G.law hd hl') (G.pos (hV hr) m)
    (G.pos (hV hl) m)).trans (mul_le_mul_of_nonneg_left (G.pair_lower hV hr hl m) (by norm_num))⟩

end
end RenewalQEC.Distance.Interval
