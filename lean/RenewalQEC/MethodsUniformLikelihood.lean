import RenewalQEC.MethodsLikelihood

/-! # B.2. Uniform likelihood approximation on compact sets -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


theorem on_compact {X : Type} [TopologicalSpace X] {K : Set X}
    (hc : IsCompact K) (P : ℝ → X → Prop)
    (hp : ∀ x ∈ K, ∀ᶠ z in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ K, P s x := by
  simp only [← eventually_iSup, ← hc.prod_nhdsSet_eq_biSup] at hp
  exact hp.curry.mono fun _ h => h.self_of_nhdsSet

theorem uniform_expansion (b : Bool) {K : Set (Table × Param)} (hc : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p ∈ K, |localCost b s p.1 p.2 - limitCost b p.1 p.2| < ε := by
  refine on_compact hc _ fun p _ => ?_
  let l := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 p
  have hw : Tendsto (@Prod.snd ℝ (Table × Param)) l (𝓝 p) := tendsto_snd
  have he := (expansion b (l := l) tendsto_fst hw.fst_nhds hw.snd_nhds).sub
    (((limit_cont b).tendsto p).comp hw)
  rw [sub_self] at he
  exact he.abs.eventually_lt_const (by rwa [abs_zero])

def projected (b : Bool) (w : Table) := (exactMetric b).project (location b w)

theorem continuous_projected (b : Bool) : Continuous (projected b) :=
  (exactMetric b).continuous.comp (location_cont b)

theorem shrink (b : Bool) {K : Set Param} (hc : IsCompact K)
    {P : Param → Prop} (hp : ∀ᶠ a in 𝓝 (center b), P a) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ K, P (center b + s • u) := by
  refine on_compact hc _ fun u _ => ?_
  have hs : Tendsto (fun z : ℝ × Param => center b + z.1 • z.2)
      ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 u) (𝓝 (center b + (0:ℝ) • u)) :=
    tendsto_const_nhds.add ((tendsto_fst.mono_right nhdsWithin_le_nhds).smul tendsto_snd)
  rw [zero_smul,add_zero] at hs
  exact hs.eventually hp

end Fit
end
end RenewalQEC.Methods
