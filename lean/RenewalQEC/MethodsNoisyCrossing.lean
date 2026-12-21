import RenewalQEC.MethodsPerturbed
import RenewalQEC.MethodsRootSlope
import RenewalQEC.MethodsWitnessPoly

/-! # A.4. Exact finite-rate crossing, including competition from all logical classes -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Readout

variable {n r K : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

theorem other_classes (hK : 2 ≤ K) {p q : ℕ → ℝ} {κ : ℝ}
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∀ᶠ j in atTop, ∀ v ∈ Set.Icc a b, ∀ ℓ : C.LogicalClass,
      ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass →
      rescaledNoisyWitness C P K (p j) v (q j) ℓ <
      rescaledNoisyWitness C P K (p j) v (q j) C.zeroClass := by
  let ε := (cssMult C P C.zeroClass : ℝ) * (1 - b) ^ (C.halfDist + 1) / 2
  have hN : (0 : ℝ) < cssMult C P C.zeroClass := by exact_mod_cast cssMult_zero_pos C P
  have he : 0 < ε := half_pos (mul_pos hN (pow_pos (sub_pos.mpr hb) _))
  have H := noisy_witness_leading_limit C P hK hp hp0 hq hq0 hk
  suffices hs : ∀ ℓ : C.LogicalClass, ∀ᶠ j in atTop, ∀ v ∈ Set.Icc a b,
      ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass →
      rescaledNoisyWitness C P K (p j) v (q j) ℓ <
      rescaledNoisyWitness C P K (p j) v (q j) C.zeroClass by
    filter_upwards [Filter.eventually_all.mpr hs] with j h
    exact fun v hv ℓ => h ℓ v hv
  intro ℓ
  filter_upwards [H ℓ ε he,H C.zeroClass ε he] with j hl hz
  intro v hv hl0 hl1
  have hv' : v ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le.trans hv.1,hv.2.trans hb.le⟩
  specialize hl v hv'
  specialize hz v hv'
  simp only [if_neg hl0,if_neg hl1,if_true,sub_zero] at hl hz
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hb.le)
    (sub_le_sub_left hv.2 1) (C.halfDist+1)) hN.le
  unfold ε at hl hz
  linarith [(abs_lt.mp hl).2,(abs_lt.mp hz).1]

def decision (v y : ℝ) (W : C.LogicalClass → ℝ) : Prop :=
  (W C.zeroClass = W C.barLClass ↔ v = y) ∧
  (v < y → ∀ ℓ ≠ C.zeroClass, W ℓ < W C.zeroClass) ∧
  (y < v → ∀ ℓ ≠ C.barLClass, W ℓ < W C.barLClass) ∧
  (∀ ℓ, ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass → W ℓ < W C.zeroClass)

theorem exact_crossing (hK : 2 ≤ K) {p q : ℕ → ℝ} {κ : ℝ}
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ' : κ < kappaCrit C P K) {a b x : ℝ}
    (ha : 0 < a) (hb : b < 1) (hx : x ∈ Set.Ioo a b)
    (hr : noisyLimitingMargin C P K κ x = 0) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) ∧ ∀ᶠ j in atTop, y j ∈ Set.Ioo a b ∧
      ∀ v ∈ Set.Icc a b, decision C v (y j)
        (noisyJointMass C P K (p j) v (q j) (noisyWitnessRecord C P K)) := by
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans hx.1,hx.2.trans hb⟩
  have hs {v : ℝ} := signs C P hK hκ hx' hr (v := v)
  have hl := (hs ⟨ha.le,hx.1.trans hx'.2⟩).1 hx.1
  have hu := (hs ⟨(hx'.1.trans hx.2).le,hb⟩).2 hx.2
  have huniq (v : ℝ) (hv : v ∈ Set.Icc a b) (e : noisyLimitingMargin C P K κ v = 0) :
      v = x := (existsUnique_noisy_crossing C P hK hκ hκ').unique
    ⟨⟨ha.trans_le hv.1,hv.2.trans_lt hb⟩,e⟩ ⟨hx',hr⟩
  obtain ⟨y,hy,hj⟩ := Interp.crossing
    (fun j => contrast_poly C P hK (p j) (q j))
    (fun _ hv => contrast_limit C P hK hp hp0 hq hq0 hk hv) ha hb hx hl hu huniq
    (simple C P hK hκ hx'.2 hr)
  refine ⟨y,hy,?_⟩
  filter_upwards [hj,hp,other_classes C P hK hp hp0 hq hq0 hk ha hb] with j h hp' ho
  refine ⟨h.1,fun v hv => ?_⟩
  have hsgn := h.2 v hv
  specialize ho v hv
  have hd := pow_pos hp' (C.halfDist+1)
  simp only [contrast,rescaledNoisyWitness,sub_eq_zero,div_left_inj' hd.ne',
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

theorem law_mass (hK : 2 ≤ K) {p v : ℝ} (hp : 0 < p) (hpK : p < 1 / (K + 1 : ℝ))
    (hv : 0 ≤ v) (hv' : v < 1) (q : ℝ) (y : Fin (K+1) → Fin r → Bool) :
    noisyJointMassOfLaw C P K (deadTimeWaitingLaw hK hp hpK hv hv') q y =
      noisyJointMass C P K p v q y := by
  have hr := deadTimeWaitingLaw_rate hK hp hpK hv hv'
  have ht := deadTimeWaitingLaw_returnProb hK hp hpK hv hv'
  funext ℓ
  unfold noisyJointMassOfLaw noisyJointMass
  exact Finset.sum_congr rfl fun Z _ =>
    congrArg (· * _) (multiWordProb_deadTime_eq_cssDeadTimeRet hK _ hr ht.1 ht.2 Z)

/-- S2(ii) with stationary waiting laws. Every candidate has the same noisy calibration
distribution. On the longer witness the maximizer changes exactly once in the interval. -/
theorem stationary_crossing (hK : 2 ≤ K) {p q : ℕ → ℝ} {κ : ℝ}
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ' : κ < kappaCrit C P K) {a b x : ℝ}
    (ha : 0 < a) (hb : b < 1) (hx : x ∈ Set.Ioo a b)
    (hr : noisyLimitingMargin C P K κ x = 0) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) ∧ ∀ᶠ j in atTop, y j ∈ Set.Ioo a b ∧
      q j ∈ Set.Ico (0 : ℝ) (1/2) ∧
      ∃ W : Set.Icc a b → WaitingTimeLaw,
        (∀ v, (W v).rate = p j ∧ returnProb (W v).pmf K = v.val ∧
          ∀ k, 1 ≤ k → k < K → returnProb (W v).pmf k = 0) ∧
        (∀ u v, noisyKRoundDistOfLaw C K (W u) (q j) =
          noisyKRoundDistOfLaw C K (W v) (q j)) ∧
        ∀ v, decision C v.val (y j)
          (noisyJointMassOfLaw C P K (W v) (q j) (noisyWitnessRecord C P K)) := by
  obtain ⟨y,hy,hs⟩ := exact_crossing C P hK hp hp0 hq hq0 hk hκ hκ' ha hb hx hr
  refine ⟨y,hy,?_⟩
  filter_upwards [hs,hp,hq,hq0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hp0.eventually_lt_const (by positivity : (0 : ℝ) < 1 / (K + 1 : ℝ))]
    with j h hp' hq' hq1 hpK
  let W := fun v : Set.Icc a b => deadTimeWaitingLaw hK hp' hpK
    (ha.le.trans v.property.1) (v.property.2.trans_lt hb)
  have hw (v : Set.Icc a b) : (W v).rate = p j ∧ returnProb (W v).pmf K = v.val ∧
      ∀ k, 1 ≤ k → k < K → returnProb (W v).pmf k = 0 := by
    have ht := deadTimeWaitingLaw_returnProb hK hp' hpK
      (ha.le.trans v.property.1) (v.property.2.trans_lt hb)
    exact ⟨deadTimeWaitingLaw_rate hK hp' hpK _ _,ht.2,ht.1⟩
  refine ⟨h.1,⟨hq',hq1⟩,W,hw,?_,?_⟩
  · intro u v
    funext z
    refine noisy_k_round_indistinguishability C _ _ _ ?_ z
    intro Z
    rw [(hw u).1,(hw v).1]
    exact multiWordProb_deadTime_horizon_eq _ (hw u).2.2 (hw v).2.2 Z
  · intro v
    unfold W
    rw [law_mass]
    exact h.2 v.val v.property

end Readout
end
end RenewalQEC.Methods
