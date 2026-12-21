import RenewalQEC.MethodsSpatialFloor
import RenewalQEC.MethodsRootSlope

/-! # A.6. Instantiating the positive-risk criterion -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Spatial

variable {n r K : ℕ} {p q : ℕ → ℝ}
variable (C : CSSCode n r) (P : C.WitnessPartition)

theorem weak_or_three (hK : 2 ≤ K) {b : ℕ → Fin (K+1) → Step n}
    {lam : Step n} (hl : lam ∅ = 1) (hn : ∀ s, 0 ≤ lam s) (hs : Scales p b lam)
    {κ : ℝ} (hκ : 0 ≤ κ) (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (hb : ∀ᶠ j in atTop, ∀ t s, 0 ≤ b j t s)
    (h1 : ∀ s : Finset (Fin n), s.card = 1 → lam s = 0)
    (hc : (∀ s : Finset (Fin n), 2 ≤ s.card → lam s = 0) ∨ C.halfDist = 1)
    (hκ' : κ < kappaCrit C P K) {x v : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hr : noisyLimitingMargin C P K κ x = 0)
    (hv : v ∈ Set.Ioo x 1) :
    floorClaim C P K p q b v := by
  have h := theorem_S8_weak_or_d3_invariance C P hK hl h1 hc
  have hv' : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans hv.1,hv.2⟩
  apply survives C P hK hl hn hs hκ hp hp0 hq hq0 hk hb hv'
  · rw [(h 0).1,(h 0).2.2,sub_zero,one_pow,mul_one]
    exact (lt_div_iff₀ (Q_ro_zero_pos C P hK)).mp hκ'
  · rw [(h v).1,(h v).2.1,(h v).2.2]
    exact sub_pos.mp ((Readout.signs C P hK hκ hx hr ⟨hv'.1.le,hv'.2⟩).2 hv.1)

theorem five (hK : 2 ≤ K) {b : ℕ → Fin (K+1) → Step n}
    {lam : Step n} (hl : lam ∅ = 1) (hn : ∀ s, 0 ≤ lam s) (hs : Scales p b lam)
    {κ : ℝ} (hκ : 0 ≤ κ) (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (hb : ∀ᶠ j in atTop, ∀ t s, 0 ≤ b j t s) (hk0 : κ = 0)
    (hm : C.halfDist = 2) (h1 : ∀ s : Finset (Fin n), s.card = 1 → lam s = 0)
    (h3 : ∀ s : Finset (Fin n), 3 ≤ s.card → lam s = 0) (hR : 0 < lam P.R) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo u 1, floorClaim C P K p q b v := by
  obtain ⟨hz,_,_,_,u,hu,hs'⟩ := theorem_S8_d5_lambdaR_survival C P hm hl hn h1 h3 hR
  refine ⟨u,hu,fun v hv => survives C P hK hl hn hs hκ hp hp0 hq hq0 hk hb
    ⟨hu.1.trans hv.1,hv.2⟩ ?_ ?_⟩
  · simpa [hk0] using zero_lt_one.trans_le hz
  · simpa [hk0] using hs' v hv

theorem small (hK : 2 ≤ K) {κ v : ℝ} (hκ : κ < kappaCrit C P K)
    (hv : 0 < noisyLimitingMargin C P K κ v) :
    ∀ᶠ g : Step n in 𝓝 (fun s => if s = ∅ then 1 else 0),
      κ * Q_ro_corr C P K g 0 < P0_corr C P g 0 ∧
      P0_corr C P g v < PL_corr C P g v + κ * Q_ro_corr C P K g v := by
  let g : Step n := fun s => if s = ∅ then 1 else 0
  have hz (s : Finset (Fin n)) (hs : 0 < s.card) : g s = 0 :=
    if_neg (Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hs))
  have he := theorem_S8_weak_or_d3_invariance C P hK (lam := g) (by simp [g])
    (fun s h => hz s (by omega)) (Or.inl fun s h => hz s (by omega))
  have h0 : κ * Q_ro_corr C P K g 0 < P0_corr C P g 0 := by
    rw [(he 0).1,(he 0).2.2,sub_zero,one_pow,mul_one]
    exact (lt_div_iff₀ (Q_ro_zero_pos C P hK)).mp hκ
  have h1 : P0_corr C P g v < PL_corr C P g v + κ * Q_ro_corr C P K g v := by
    rw [(he v).1,(he v).2.1,(he v).2.2]
    exact sub_pos.mp hv
  have hc (x : ℝ) : Continuous (fun f : Step n => P0_corr C P f x) := by
    unfold P0_corr
    fun_prop
  have hq' (x : ℝ) : Continuous (fun f : Step n => κ * Q_ro_corr C P K f x) := by
    unfold Q_ro_corr
    fun_prop
  have hl' : Continuous (fun f : Step n => PL_corr C P f v) := by
    unfold PL_corr
    fun_prop
  exact (((hq' 0).tendsto g).eventually_lt ((hc 0).tendsto g) h0).and
    (((hc v).tendsto g).eventually_lt ((hl'.add (hq' v)).tendsto g) h1)

end Spatial
end
end RenewalQEC.Methods
