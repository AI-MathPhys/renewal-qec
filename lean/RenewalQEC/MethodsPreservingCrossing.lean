import RenewalQEC.MethodsPreserving
import RenewalQEC.MethodsSpatialCrossing

/-! # A.6. The limiting threshold and the exact decision with linear pair rates -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Preserving

variable {n r K : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

variable {E : Finset (Finset (Fin n))} {c : Finset (Fin n) → ℝ} {p q : ℕ → ℝ} {κ : ℝ}

open Readout

theorem contrast_limit (hK : 2 ≤ K) (hm : C.halfDist = 1)
    (he : ∀ s ∈ C.stabX, s.card % 2 = 0) (hE : ∀ e ∈ E, e.card = 2)
    (hd : hasEffectiveDist3 C E) (hc : ∀ e ∈ E, 0 ≤ c e)
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun j => Spatial.contrast C P K (p j) (q j)
      (fun _ => linearPairsStepProb E c (p j)) v) atTop
      (𝓝 (noisyLimitingMargin C P K κ v)) := by
  have H := leading C P hK hm he hE hd hc hp hp0 hq hq0 hk
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [H C.barLClass (ε/2) (half_pos hε), H C.zeroClass (ε/2) (half_pos hε)]
    with j ha hb
  specialize ha v hv
  specialize hb v hv
  simp only [coeff,if_neg C.barLClass_ne_zeroClass, if_true] at ha hb
  rw [Real.dist_eq,Spatial.contrast,noisyLimitingMargin]
  have e (ℓ : C.LogicalClass) :
      Spatial.normed C P K (p j) (q j) (fun _ => linearPairsStepProb E c (p j)) v ℓ =
      scaled C P K E c (p j) v (q j) ℓ := by
    unfold Spatial.normed
    rw [hm]
    rfl
  rw [e,e]
  exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp ha,abs_lt.mp hb])

theorem other_classes (hK : 2 ≤ K) (hm : C.halfDist = 1)
    (he : ∀ s ∈ C.stabX, s.card % 2 = 0) (hE : ∀ e ∈ E, e.card = 2)
    (hd : hasEffectiveDist3 C E) (hc : ∀ e ∈ E, 0 ≤ c e)
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∀ᶠ j in atTop, ∀ v ∈ Set.Icc a b, ∀ ℓ : C.LogicalClass,
      ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass →
      scaled C P K E c (p j) v (q j) ℓ <
      scaled C P K E c (p j) v (q j) C.zeroClass := by
  let ε := (cssMult C P C.zeroClass : ℝ) * (1 - b) ^ (C.halfDist + 1) / 2
  have hN : (0 : ℝ) < cssMult C P C.zeroClass := by exact_mod_cast cssMult_zero_pos C P
  have heps : 0 < ε := half_pos (mul_pos hN (pow_pos (sub_pos.mpr hb) _))
  have H := leading C P hK hm he hE hd hc hp hp0 hq hq0 hk
  suffices hs : ∀ ℓ : C.LogicalClass, ∀ᶠ j in atTop, ∀ v ∈ Set.Icc a b,
      ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass →
      scaled C P K E c (p j) v (q j) ℓ <
      scaled C P K E c (p j) v (q j) C.zeroClass by
    filter_upwards [Filter.eventually_all.mpr hs] with j h
    exact fun v hv ℓ => h ℓ v hv
  intro ℓ
  filter_upwards [H ℓ ε heps,H C.zeroClass ε heps] with j hl hz
  intro v hv hl0 hl1
  have hv' : v ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le.trans hv.1,hv.2.trans hb.le⟩
  specialize hl v hv'
  specialize hz v hv'
  simp only [coeff,if_neg hl0,if_neg hl1,if_true,sub_zero] at hl hz
  have hlow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hb.le)
    (sub_le_sub_left hv.2 1) (C.halfDist+1)) hN.le
  unfold ε at hl hz
  linarith [(abs_lt.mp hl).2,(abs_lt.mp hz).1]

/-- There is exactly one switch on any compact interior interval straddling
the subcritical root. Its finite-rate position converges to the original root.
Other logical classes are strictly suboptimal on the entire interval. -/
theorem exact_crossing (hK : 2 ≤ K) (hm : C.halfDist = 1)
    (he : ∀ s ∈ C.stabX, s.card % 2 = 0) (hE : ∀ e ∈ E, e.card = 2)
    (hd : hasEffectiveDist3 C E) (hc : ∀ e ∈ E, 0 ≤ c e)
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ' : κ < kappaCrit C P K) {a b x : ℝ}
    (ha : 0 < a) (hb : b < 1) (hx : x ∈ Set.Ioo a b)
    (hr : noisyLimitingMargin C P K κ x = 0) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) ∧ ∀ᶠ j in atTop, y j ∈ Set.Ioo a b ∧
      ∀ v ∈ Set.Icc a b, decision C v (y j)
        (combinedJointMass C P K (p j) v (q j) (linearPairsStepProb E c (p j)) (noisyWitnessRecord C P K)) := by
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans hx.1,hx.2.trans hb⟩
  have hs {v : ℝ} := signs C P hK hκ hx' hr (v := v)
  have hl := (hs ⟨ha.le,hx.1.trans hx'.2⟩).1 hx.1
  have hu := (hs ⟨(hx'.1.trans hx.2).le,hb⟩).2 hx.2
  have huniq (v : ℝ) (hv : v ∈ Set.Icc a b) (e : noisyLimitingMargin C P K κ v = 0) :
      v = x := (existsUnique_noisy_crossing C P hK hκ hκ').unique
    ⟨⟨ha.trans_le hv.1,hv.2.trans_lt hb⟩,e⟩ ⟨hx',hr⟩
  obtain ⟨y,hy,hj⟩ := Interp.crossing
    (fun j => Spatial.contrast_poly C P hK (p j) (q j) (fun _ => linearPairsStepProb E c (p j)))
    (fun _ hv => contrast_limit C P hK hm he hE hd hc hp hp0 hq hq0 hk hv) ha hb hx hl hu huniq
    (simple C P hK hκ hx'.2 hr)
  refine ⟨y,hy,?_⟩
  filter_upwards [hj,hp,other_classes C P hK hm he hE hd hc hp hp0 hq hq0 hk ha hb] with j h hp' ho
  refine ⟨h.1,fun v hv => ?_⟩
  have hsgn := h.2 v hv
  specialize ho v hv
  have hpow := pow_pos hp' 2
  have e (ℓ : C.LogicalClass) :
      Spatial.normed C P K (p j) (q j) (fun _ => linearPairsStepProb E c (p j)) v ℓ =
      scaled C P K E c (p j) v (q j) ℓ := by
    unfold Spatial.normed
    rw [hm]
    rfl
  simp only [Spatial.contrast,e,scaled,sub_eq_zero,div_left_inj' hpow.ne',
    sub_neg,sub_pos,div_lt_div_iff_of_pos_right hpow] at hsgn ho
  refine ⟨eq_comm.trans hsgn.1,?_,?_,ho⟩
  · intro hv' ℓ hℓ
    by_cases he : ℓ = C.barLClass
    · exact he.symm ▸ hsgn.2.1 hv'
    · exact ho ℓ hℓ he
  · intro hv' ℓ hℓ
    by_cases he : ℓ = C.zeroClass
    · exact he.symm ▸ hsgn.2.2 hv'
    · exact (ho ℓ he hℓ).trans (hsgn.2.2 hv')

end Preserving

end
end RenewalQEC.Methods
