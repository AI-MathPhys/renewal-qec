import RenewalQEC.GRecords

/-! # G.3. Number of independent full-width calibration records -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Filter Topology
variable {K m : ℕ} {p : ℝ} {V : Set ℝ}

def recordCost (K m : ℕ) (p : ℝ) (V : Set ℝ) (n : ℕ) :=
  cost K m p V (samples (recordLaw K m p) n)

theorem record_bracket (G : Model K p) (hV : V ⊆ Set.Ioo 0 1) (hne : V.Nonempty)
    (m n : ℕ) :
    cost K m p V (samples (source K p) ((2*m+1)*n)) ≤ recordCost K m p V n ∧
    recordCost K m p V n ≤ cost K m p V (samples (probes p) (m*n)) := by
  have hs := G.source_sampling hV
  have hv := hV.trans Set.Ioo_subset_Ico_self
  have ht : Sampling (recordLaw K m p) V := (hs.samples_ok _).map _
  obtain ⟨obs,hobs⟩ := syndrome_probes (by have := G.hk; omega : 0 < K) m p
  constructor
  · exact G.data_processing hv hne (hs.samples_ok _) ((rows_observed (source K p)
      (2*m+1) n).trans ((observes_map _ (clean (n := 2*m))).sample n)) m
  · let e : (Fin (m*n) → Bool) ≃ (Fin n → Fin m → Bool) :=
      (Equiv.arrowCongr (layout m n).symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
    have he : Observes (samples (samples (probes p) m) n) (samples (probes p) (m*n)) e.symm := by
      intro v g
      have hh := rows_observed (probes p) m n v (g ∘ e.symm)
      change (∑ x, samples (probes p) (m*n) v x * g (e.symm (e x))) = _ at hh
      simp only [Equiv.symm_apply_apply] at hh
      exact hh.symm
    exact G.data_processing hv hne (ht.samples_ok n) ((hobs.sample n).trans he) m

theorem Model.records_iff (G : Model K p) (hV : V ⊆ Set.Ioo 0 1)
    (hc : IsCompact V) (ho : Set.OrdConnected V) (hn : ∃ a ∈ V, ∃ b ∈ V, a < b)
    (h : sInf V < cutoff K p) (N : ℕ → ℕ) :
    (Tendsto (fun m => recordCost K m p V (N m)) atTop (𝓝 0) ↔ Tendsto N atTop atTop) ∧
    (Tendsto (fun m => cost K m p V (samples (source K p) ((2*m+1)*N m))) atTop (𝓝 0)
      ↔ Tendsto N atTop atTop) := by
  have hne : V.Nonempty := by obtain ⟨v,hv,_⟩ := hn; exact ⟨v,hv⟩
  have hv := hV.trans Set.Ioo_subset_Ico_self
  have hs := G.source_sampling hV
  have h0 (m : ℕ) : 0 ≤ cost K m p V (samples (source K p) ((2*m+1)*N m)) :=
    (G.cost_bounds hv hne (hs.samples_ok _) (fun _ => design K m p 0)).1
  have hb (m : ℕ) := record_bracket G hV hne m (N m)
  have hr : Tendsto (fun m => recordCost K m p V (N m)) atTop (𝓝 0) →
      Tendsto (fun m => cost K m p V (samples (source K p) ((2*m+1)*N m))) atTop (𝓝 0) :=
    fun ht => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht h0 (fun m => (hb m).1)
  have hl : Tendsto (fun m => cost K m p V (samples (source K p) ((2*m+1)*N m))) atTop (𝓝 0) →
      Tendsto N atTop atTop := by
    intro ht
    have hh := G.budget_necessary hv ho hn h hs (G.source_regular hV hc hne)
      (fun m => (2*m+1)*N m) ht
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hh.eventually (eventually_ge_atTop (b:ℝ))] with m hm
    have hx : ((↑((2*m+1)*N m):ℝ)/widthD m) = (N m:ℝ) := by
      unfold widthD; push_cast; field_simp
    rw [hx] at hm
    exact_mod_cast hm
  have hu : Tendsto N atTop atTop → Tendsto (fun m => recordCost K m p V (N m)) atTop (𝓝 0) := by
    intro ht
    have h1 : Tendsto (fun m => (↑(m*N m):ℝ)/widthD m) atTop atTop := by
      have h2 : Tendsto (fun m => (N m:ℝ)/3) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp ht).atTop_div_const (by norm_num)
      refine tendsto_atTop_mono' _ ?_ h2
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [Nat.cast_mul,div_le_div_iff₀ (by norm_num) (width_pos _)]
      unfold widthD
      have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [Nat.cast_nonneg (α := ℝ) (N m)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((G.probe_iff hV hc ho hn h (fun m => m*N m)).mpr h1)
      (fun m => (h0 m).trans (hb m).1) (fun m => (hb m).2)
  exact ⟨⟨hl ∘ hr,hu⟩,⟨hl,hr ∘ hu⟩⟩

end
end RenewalQEC.Distance.Interval
