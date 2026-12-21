import RenewalQEC.MethodsDressed
import RenewalQEC.MethodsSpatialRisk

/-! # A.6. Positive relative excess under independent round-dependent corrections -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Spatial

variable {n r K : ℕ} {p q : ℕ → ℝ}
variable (C : CSSCode n r) (P : C.WitnessPartition)

def floorClaim (K : ℕ) (p q : ℕ → ℝ) (b : ℕ → Fin (K+1) → Step n) (v : ℝ) : Prop :=
  ∃ c > 0, ∀ᶠ j in atTop,
    let A := mass C P K (p j) (p j) (q j) (b j)
    let B := mass C P K (p j) v (q j) (b j)
    0 < bayesRisk A ∧ 0 < bayesRisk B ∧
      ∀ δ : RandomizedDecoder (Fin (K+1) → Fin r → Bool) C.LogicalClass,
        c ≤ max ((risk A δ - bayesRisk A) / bayesRisk A)
          ((risk B δ - bayesRisk B) / bayesRisk B)

theorem survives (hK : 2 ≤ K) {b : ℕ → Fin (K+1) → Step n}
    {lam : Step n} (hl : lam ∅ = 1) (hn : ∀ s, 0 ≤ lam s) (hs : Scales p b lam)
    {κ : ℝ} (hκ : 0 ≤ κ) (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (hb : ∀ᶠ j in atTop, ∀ t s, 0 ≤ b j t s)
    {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : κ * Q_ro_corr C P K lam 0 < P0_corr C P lam 0)
    (h1 : P0_corr C P lam v < PL_corr C P lam v + κ * Q_ro_corr C P K lam v) :
    floorClaim C P K p q b v := by
  let A := fun j => mass C P K (p j) (p j) (q j) (b j)
  let B := fun j => mass C P K (p j) v (q j) (b j)
  let y := noisyWitnessRecord C P K
  let S := fun j => p j ^ (C.halfDist + 1)
  let a := (P0_corr C P lam 0 - κ * Q_ro_corr C P K lam 0) / 2
  let d := (PL_corr C P lam v + κ * Q_ro_corr C P K lam v - P0_corr C P lam v) / 2
  have ha : 0 < a := half_pos (sub_pos.mpr h0)
  have hd : 0 < d := half_pos (sub_pos.mpr h1)
  have hs' : ∀ᶠ j in atTop, 0 < S j := hp.mono fun _ hj => pow_pos hj _
  have hpp : ∀ᶠ j in atTop, p j ∈ Set.Ioo (0 : ℝ) 1 :=
    hp.and (hp0.eventually_lt_const zero_lt_one)
  have hA (ℓ : C.LogicalClass) :
      Tendsto (fun j => A j y ℓ / S j) atTop (𝓝 (coefficient C P K lam κ ℓ 0)) :=
    along C P hK hl hn hs hκ hp hp0 hq hq0 hk ℓ
      (hpp.mono fun _ h => ⟨h.1.le,h.2.le⟩) hp0
  have hB (ℓ : C.LogicalClass) :
      Tendsto (fun j => B j y ℓ / S j) atTop (𝓝 (coefficient C P K lam κ ℓ v)) :=
    along C P hK hl hn hs hκ hp hp0 hq hq0 hk ℓ
      (Eventually.of_forall fun _ => ⟨hv.1.le,hv.2.le⟩) tendsto_const_nhds
  have hA' : ∀ᶠ j in atTop, ∀ ℓ ≠ C.zeroClass,
      a * S j ≤ maxClassMass (A j) y - A j y ℓ := by
    rw [Filter.eventually_all]
    intro ℓ
    by_cases e : ℓ = C.zeroClass
    · exact Eventually.of_forall fun _ h => (h e).elim
    have hq' : 0 ≤ κ * Q_ro_corr C P K lam 0 := by
      refine mul_nonneg hκ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => hn _) (pow_nonneg (by norm_num) _))
    have hh : a < coefficient C P K lam κ C.zeroClass 0 - coefficient C P K lam κ ℓ 0 := by
      simp only [coefficient,if_true,if_neg e,PL_corr,zero_mul,zero_add]
      unfold a
      split <;> linarith
    filter_upwards [hs',((hA C.zeroClass).sub (hA ℓ)).eventually_const_lt hh] with j hj h
    intro _
    rw [← sub_div,lt_div_iff₀ hj] at h
    exact h.le.trans (sub_le_sub (le_maxClassMass _ _ _) le_rfl)
  have hB' : ∀ᶠ j in atTop, d * S j ≤ maxClassMass (B j) y - B j y C.zeroClass := by
    have hh : d < coefficient C P K lam κ C.barLClass v - coefficient C P K lam κ C.zeroClass v := by
      simp only [coefficient,if_true,if_neg C.barLClass_ne_zeroClass]
      unfold d
      linarith
    filter_upwards [hs',((hB C.barLClass).sub (hB C.zeroClass)).eventually_const_lt hh] with j hj h
    rw [← sub_div,lt_div_iff₀ hj] at h
    exact h.le.trans (sub_le_sub (le_maxClassMass _ _ _) le_rfl)
  have hmul (z : ℝ) : Tendsto (fun j => z * S j / S j) atTop (𝓝 z) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hs'] with j hj
    exact (mul_div_cancel_right₀ _ hj.ne').symm
  have hr := bounds C P hK hl hn hs hp hp0 hb
  have hBoth : ∀ᶠ j in atTop, (0 < bayesRisk (A j) ∧ 0 < bayesRisk (B j)) ∧
      (bayesRisk (A j) ≤ constant C K lam * S j ∧ bayesRisk (B j) ≤ constant C K lam * S j) := by
    filter_upwards [hr,hpp,hq,hq0.eventually_lt_const zero_lt_one] with j h hj hq' hq1
    have h1' := h _ hj _ ⟨hq',hq1.le⟩
    have h2' := h _ hv _ ⟨hq',hq1.le⟩
    exact ⟨⟨h1'.1 hq1,h2'.1 hq1⟩,h1'.2,h2'.2⟩
  have hC := constant_pos C K hn
  have H := lemma_S1_asymptotic_relative_risk A B y C.zeroClass S
    (fun j => a * S j) (fun j => d * S j) ha hd hC hs' hA' hB' (hmul a) (hmul d)
    (hBoth.mono fun _ h => h.1.1) (hBoth.mono fun _ h => h.1.2)
    (hBoth.mono fun _ h => h.2.1) (hBoth.mono fun _ h => h.2.2)
  let t := a * d / (constant C K lam * (a + d))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t/2,half_pos ht,?_⟩
  filter_upwards [hBoth,H _ (half_pos ht)] with j hj hh
  exact ⟨hj.1.1,hj.1.2,fun δ => (show t/2 ≤ t - t/2 by linarith).trans (hh δ)⟩

end Spatial
end
end RenewalQEC.Methods
