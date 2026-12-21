import RenewalQEC.MethodsRootStability

/-! # A unique finite-rate zero converges and separates the signs on the full interval -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Polynomial
namespace Interp

variable {n : ℕ}

variable {a b x : ℝ}

theorem sign_split {g : ℝ → ℝ} (hg : Continuous g) (ha : g a < 0) (hb : 0 < g b)
    (hu : ∀ v ∈ Set.Icc a b, g v = 0 ↔ v = x) {v : ℝ} (hv : v ∈ Set.Icc a b) :
    (v < x → g v < 0) ∧ (x < v → 0 < g v) := by
  constructor
  · intro hl
    by_contra! h
    obtain ⟨u,hu',he⟩ := intermediate_value_Icc hv.1 hg.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g a) (g v) from ⟨ha.le,h⟩)
    exact (hu'.2.trans_lt hl).ne ((hu u ⟨hu'.1,hu'.2.trans hv.2⟩).mp he)
  · intro hl
    by_contra! h
    obtain ⟨u,hu',he⟩ := intermediate_value_Icc hv.2 hg.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g v) (g b) from ⟨h,hb.le⟩)
    exact (hl.trans_le hu'.1).ne ((hu u ⟨hv.1.trans hu'.1,hu'.2⟩).mp he).symm

theorem crossing {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hw : ∀ j, ∃ W : Polynomial ℝ, W.natDegree ≤ n ∧ ∀ v, f j v = W.eval v)
    (ht : ∀ v ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun j => f j v) atTop (𝓝 (F v)))
    (ha : 0 < a) (hb : b < 1) (hx : x ∈ Set.Ioo a b)
    (hfa : F a < 0) (hfb : 0 < F b)
    (hu : ∀ v ∈ Set.Icc a b, F v = 0 → v = x)
    (hd : ∃ d > 0, HasDerivAt F d x) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) ∧ ∀ᶠ j in atTop, y j ∈ Set.Ioo a b ∧
      ∀ v ∈ Set.Icc a b, (f j v = 0 ↔ v = y j) ∧
        (v < y j → f j v < 0) ∧ (y j < v → 0 < f j v) := by
  classical
  obtain ⟨hg,he⟩ := convergence hw ht
  obtain ⟨d,hpos,hd'⟩ := hd
  have hab := hx.1.trans hx.2
  have sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.le hb.le
  have hdx : HasDerivAt (value (grid n F)) d x := hd'.congr_of_eventuallyEq
    (by filter_upwards [Icc_mem_nhds hx.1 hx.2] with _ hv; exact he (sub hv))
  have hsl : 0 < slope (grid n F) x := by
    rw [(differentiate _ _).unique hdx]
    exact hpos
  have hu' : ∀ v ∈ Set.Icc a b, value (grid n F) v = 0 → v = x :=
    fun v hv h => hu v hv ((he (sub hv)).symm.trans h)
  have haa : a ∈ Set.Icc (0 : ℝ) 1 := sub ⟨le_rfl,hab.le⟩
  have hbb : b ∈ Set.Icc (0 : ℝ) 1 := sub ⟨hab.le,le_rfl⟩
  have hst := hg.eventually (stable hab.le ((he haa).trans_lt hfa)
    (hfb.trans_eq (he hbb).symm) hu' hsl)
  let R := fun j v => v ∈ Set.Icc a b ∧ f j v = 0
  have hj : ∀ᶠ j in atTop, ∃! v, R j v := by
    filter_upwards [hst] with j h
    simpa only [R,reconstruct (hw j)] using h
  let y := fun j => if h : ∃! v, R j v then h.exists.choose else x
  have hy : ∀ᶠ j in atTop, R j (y j) ∧ ∀ v, R j v → v = y j := by
    filter_upwards [hj] with j h
    simp only [y,dif_pos h]
    exact ⟨h.exists.choose_spec,fun _ hv => h.unique hv h.exists.choose_spec⟩
  have ht' : Tendsto y atTop (𝓝 x) := by
    intro U hU
    change ∀ᶠ j in atTop, y j ∈ U
    filter_upwards [hy,hg.eventually (confine hu' hU)] with j h hconf
    rw [reconstruct (hw j)] at hconf
    exact hconf _ h.1.1 h.1.2
  refine ⟨y,ht',?_⟩
  filter_upwards [hy,ht'.eventually (Ioo_mem_nhds hx.1 hx.2),
    (ht a haa).eventually_lt_const hfa,(ht b hbb).eventually_const_lt hfb] with j h hmem hl hr
  have hiff (v) (hv : v ∈ Set.Icc a b) : f j v = 0 ↔ v = y j :=
    ⟨fun e => h.2 _ ⟨hv,e⟩,fun e => e.symm ▸ h.1.2⟩
  have hc : Continuous (f j) := by
    rw [← reconstruct (hw j)]
    exact continuous_iff_continuousAt.mpr fun _ => (differentiate _ _).continuousAt
  exact ⟨hmem,fun v hv => ⟨hiff v hv,sign_split hc hl hr hiff hv⟩⟩

end Interp
end
end RenewalQEC.Methods
