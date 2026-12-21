import RenewalQEC.MethodsInterp
import Mathlib.Topology.Order.IntermediateValue

/-! # Stability of a unique simple sign change on a compact interval -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Polynomial
namespace Interp

variable {n : ℕ}

variable {c : Values n} {a b x : ℝ}

theorem local_injectivity (hd : 0 < slope c x) :
    ∃ U ∈ 𝓝 x, ∀ᶠ c' in 𝓝 c, Set.InjOn (value c') U := by
  have h : {z : Values n × ℝ | 0 < slope z.1 z.2} ∈ 𝓝 (c,x) :=
    slope_continuous.continuousAt.preimage_mem_nhds (lt_mem_nhds hd)
  obtain ⟨S,hS,T,hT,H⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨l,u,hlu,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  refine ⟨Set.Ioo l u,Ioo_mem_nhds hlu.1 hlu.2,?_⟩
  filter_upwards [hS] with c' hc
  have hc' : Continuous (value c') := continuous_iff_continuousAt.mpr fun v =>
    (differentiate c' v).continuousAt
  apply StrictMonoOn.injOn
  apply strictMonoOn_of_deriv_pos (convex_Ioo l u) hc'.continuousOn
  intro v hv
  rw [(differentiate c' v).deriv]
  exact H (show (c',v) ∈ S ×ˢ T from ⟨hc,hs (interior_subset hv)⟩)

theorem confine (hu : ∀ v ∈ Set.Icc a b, value c v = 0 → v = x)
    {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    ∀ᶠ c' in 𝓝 c, ∀ v ∈ Set.Icc a b, value c' v = 0 → v ∈ U := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro v hv
  by_cases h : value c v = 0
  · have ht : Tendsto (fun z : Values n × ℝ => z.2) (𝓝 (c,v)) (𝓝 x) := by
      rw [← hu v hv h]
      exact continuous_snd.continuousAt
    filter_upwards [ht.eventually (eventually_mem_set.mpr hU)] with z hz
    exact fun _ => hz
  · have hn : ∀ᶠ z : Values n × ℝ in 𝓝 (c,v), value z.1 z.2 ≠ 0 :=
      value_continuous.continuousAt.eventually_ne h
    filter_upwards [hn] with z hz
    exact fun he => (hz he).elim

theorem stable (hab : a ≤ b) (ha : value c a < 0) (hb : 0 < value c b)
    (hu : ∀ v ∈ Set.Icc a b, value c v = 0 → v = x) (hd : 0 < slope c x) :
    ∀ᶠ c' in 𝓝 c, ∃! v, v ∈ Set.Icc a b ∧ value c' v = 0 := by
  obtain ⟨U,hU,hi⟩ := local_injectivity hd
  have hc (v : ℝ) : Continuous (fun c' : Values n => value c' v) :=
    value_continuous.comp (continuous_id.prodMk (continuous_const (y := v)))
  filter_upwards [hi,confine hu hU,(hc a).continuousAt.eventually (gt_mem_nhds ha),
    (hc b).continuousAt.eventually (lt_mem_nhds hb)] with c' hin hc' ha' hb'
  have hcont : Continuous (value c') := continuous_iff_continuousAt.mpr fun v =>
    (differentiate c' v).continuousAt
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hab hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (value c' a) (value c' b) from ⟨le_of_lt ha',le_of_lt hb'⟩)
  exact ⟨v,⟨hv,he⟩,fun u h => hin (hc' u h.1 h.2) (hc' v hv he) (h.2.trans he.symm)⟩

end Interp
end
end RenewalQEC.Methods
