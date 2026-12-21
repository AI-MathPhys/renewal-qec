import RenewalQEC.MethodsNoisyCrossing
import RenewalQEC.MethodsDressed
import RenewalQEC.MethodsSpatialCost

/-! # Persistence of the unique finite-rate crossing in the invariant cases of S4(ii) -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Spatial

variable {n r K : ℕ} {p q : ℕ → ℝ}
variable (C : CSSCode n r) (P : C.WitnessPartition)

open Polynomial Readout

def normed (K : ℕ) (u w : ℝ) (g : Fin (K+1) → Step n) (v : ℝ) (ℓ : C.LogicalClass) :=
  mass C P K u v w g (noisyWitnessRecord C P K) ℓ / u ^ (C.halfDist+1)

theorem class_poly (hK : 2 ≤ K) (p q : ℝ) (g : Fin (K+1) → Step n) (ℓ : C.LogicalClass) :
    ∃ W : Polynomial ℝ, W.natDegree ≤ n ∧ ∀ v, normed C P K p q g v ℓ = W.eval v := by
  let y := noisyWitnessRecord C P K
  refine ⟨(∑ Z ∈ matching C P K ℓ, (∏ i, single p (Z.1 i)) * Polynomial.C (pathProb g Z.2) *
    Polynomial.C (noisyReadoutProb q (cumSyndromeRecord C (record Z)) y)) *
    Polynomial.C (p ^ (C.halfDist+1))⁻¹, ?_, ?_⟩
  · apply (natDegree_mul_C_le _ _).trans
    refine natDegree_sum_le_of_forall_le _ _ fun Z _ => (natDegree_mul_C_le _ _).trans
      ((natDegree_mul_C_le _ _).trans ?_)
    apply (natDegree_prod_le _ _).trans
    exact (Finset.sum_le_sum (fun i _ => single_degree p (Z.1 i))).trans (by simp)
  · intro v
    simp only [eval_mul,eval_C,eval_finsetSum,eval_prod,single_eval hK]
    exact div_eq_mul_inv _ _

def contrast (K : ℕ) (p q : ℝ) (g : Fin (K+1) → Step n) (v : ℝ) : ℝ :=
  normed C P K p q g v C.barLClass - normed C P K p q g v C.zeroClass

theorem contrast_poly (hK : 2 ≤ K) (p q : ℝ) (g : Fin (K+1) → Step n) :
    ∃ W : Polynomial ℝ, W.natDegree ≤ n ∧ ∀ v, contrast C P K p q g v = W.eval v := by
  obtain ⟨A,hA,eA⟩ := class_poly C P hK p q g C.barLClass
  obtain ⟨B,hB,eB⟩ := class_poly C P hK p q g C.zeroClass
  refine ⟨A-B,(natDegree_sub_le _ _).trans (max_le hA hB),fun v => ?_⟩
  rw [contrast,eA,eB,eval_sub]

theorem contrast_limit (hK : 2 ≤ K) {g : ℕ → Fin (K+1) → Step n}
    {lam : Step n} (hl : lam ∅ = 1) (hn : ∀ s, 0 ≤ lam s) (hs : Scales p g lam)
    {κ : ℝ} (hκ : 0 ≤ κ) (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (h1 : ∀ s : Finset (Fin n), s.card = 1 → lam s = 0)
    (hc : (∀ s : Finset (Fin n), 2 ≤ s.card → lam s = 0) ∨ C.halfDist = 1)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun j => contrast C P K (p j) (q j) (g j) v) atTop
      (𝓝 (noisyLimitingMargin C P K κ v)) := by
  have h (ℓ : C.LogicalClass) := along C P hK hl hn hs hκ hp hp0 hq hq0 hk ℓ
    (Eventually.of_forall fun _ => hv) tendsto_const_nhds
  have h' := (h C.barLClass).sub (h C.zeroClass)
  obtain ⟨h0,hL,hQ⟩ := theorem_S8_weak_or_d3_invariance C P hK hl h1 hc v
  simp only [coefficient,if_neg C.barLClass_ne_zeroClass,if_true,h0,hL,hQ] at h'
  exact h'

theorem other_classes (hK : 2 ≤ K) {g : ℕ → Fin (K+1) → Step n}
    {lam : Step n} (hl : lam ∅ = 1) (hn : ∀ s, 0 ≤ lam s) (hs : Scales p g lam)
    {κ : ℝ} (hκ : 0 ≤ κ) (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (h1 : ∀ s : Finset (Fin n), s.card = 1 → lam s = 0)
    (hc : (∀ s : Finset (Fin n), 2 ≤ s.card → lam s = 0) ∨ C.halfDist = 1)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∀ᶠ j in atTop, ∀ v ∈ Set.Icc a b, ∀ ℓ : C.LogicalClass,
      ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass →
      normed C P K (p j) (q j) (g j) v ℓ <
      normed C P K (p j) (q j) (g j) v C.zeroClass := by
  let ε := (cssMult C P C.zeroClass : ℝ) * (1 - b) ^ (C.halfDist + 1) / 2
  have hN : (0 : ℝ) < cssMult C P C.zeroClass := by exact_mod_cast cssMult_zero_pos C P
  have he : 0 < ε := half_pos (mul_pos hN (pow_pos (sub_pos.mpr hb) _))
  have H := leading C P hK hl hn hs hκ hp hp0 hq hq0 hk
  suffices hs : ∀ ℓ : C.LogicalClass, ∀ᶠ j in atTop, ∀ v ∈ Set.Icc a b,
      ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass →
      normed C P K (p j) (q j) (g j) v ℓ <
      normed C P K (p j) (q j) (g j) v C.zeroClass by
    filter_upwards [Filter.eventually_all.mpr hs] with j h
    exact fun v hv ℓ => h ℓ v hv
  intro ℓ
  filter_upwards [H ℓ ε he,H C.zeroClass ε he] with j hl' hz
  intro v hv hl0 hl1
  have hv' : v ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le.trans hv.1,hv.2.trans hb.le⟩
  specialize hl' v hv'
  specialize hz v hv'
  simp only [coefficient,(theorem_S8_weak_or_d3_invariance C P hK hl h1 hc v).1,if_neg hl0,if_neg hl1,if_true,sub_zero] at hl' hz
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hb.le)
    (sub_le_sub_left hv.2 1) (C.halfDist+1)) hN.le
  unfold ε at hl' hz
  unfold normed
  linarith [(abs_lt.mp hl').2,(abs_lt.mp hz).1]

theorem exact_crossing (hK : 2 ≤ K) {g : ℕ → Fin (K+1) → Step n}
    {lam : Step n} (hl : lam ∅ = 1) (hn : ∀ s, 0 ≤ lam s) (hs : Scales p g lam)
    {κ : ℝ} (hκ : 0 ≤ κ) (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (h1 : ∀ s : Finset (Fin n), s.card = 1 → lam s = 0)
    (hc : (∀ s : Finset (Fin n), 2 ≤ s.card → lam s = 0) ∨ C.halfDist = 1)
    (hκ' : κ < kappaCrit C P K) {a b x : ℝ}
    (ha : 0 < a) (hb : b < 1) (hx : x ∈ Set.Ioo a b)
    (hr : noisyLimitingMargin C P K κ x = 0) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) ∧ ∀ᶠ j in atTop, y j ∈ Set.Ioo a b ∧
      ∀ v ∈ Set.Icc a b, decision C v (y j)
        (mass C P K (p j) v (q j) (g j) (noisyWitnessRecord C P K)) := by
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans hx.1,hx.2.trans hb⟩
  have hsg {v : ℝ} := signs C P hK hκ hx' hr (v := v)
  have hleft := (hsg ⟨ha.le,hx.1.trans hx'.2⟩).1 hx.1
  have hu := (hsg ⟨(hx'.1.trans hx.2).le,hb⟩).2 hx.2
  have huniq (v : ℝ) (hv : v ∈ Set.Icc a b) (e : noisyLimitingMargin C P K κ v = 0) :
      v = x := (existsUnique_noisy_crossing C P hK hκ hκ').unique
    ⟨⟨ha.trans_le hv.1,hv.2.trans_lt hb⟩,e⟩ ⟨hx',hr⟩
  obtain ⟨y,hy,hj⟩ := Interp.crossing
    (fun j => contrast_poly C P hK (p j) (q j) (g j))
    (fun _ hv => contrast_limit C P hK hl hn hs hκ hp hp0 hq hq0 hk h1 hc hv) ha hb hx hleft hu huniq
    (simple C P hK hκ hx'.2 hr)
  refine ⟨y,hy,?_⟩
  filter_upwards [hj,hp,other_classes C P hK hl hn hs hκ hp hp0 hq hq0 hk h1 hc ha hb] with j h hp' ho
  refine ⟨h.1,fun v hv => ?_⟩
  have hsgn := h.2 v hv
  specialize ho v hv
  have hd := pow_pos hp' (C.halfDist+1)
  simp only [contrast,normed,sub_eq_zero,div_left_inj' hd.ne',
    sub_neg,sub_pos,div_lt_div_iff_of_pos_right hd] at hsgn ho
  refine ⟨eq_comm.trans hsgn.1,?_,?_,ho⟩
  · intro hv' ℓ hℓ
    by_cases he : ℓ = C.barLClass
    · exact he.symm ▸ hsgn.2.1 hv'
    · exact ho ℓ hℓ he
  · intro hv' ℓ hℓ
    by_cases he : ℓ = C.zeroClass
    · exact he.symm ▸ hsgn.2.2 hv'
    · exact (ho ℓ he hℓ).trans (hsgn.2.2 hv')

end Spatial
end
end RenewalQEC.Methods
