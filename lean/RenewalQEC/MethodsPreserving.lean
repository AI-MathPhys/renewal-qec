import RenewalQEC.LinearCorrelatedPairsCSS

/-! # A.6. Distance-preserving pairs, including firings that cancel within a step -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Preserving

variable {n r K : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

variable {E : Finset (Finset (Fin n))} {c : Finset (Fin n) → ℝ} {p q : ℕ → ℝ} {κ : ℝ}

/-- Probability of no pair firing anywhere in the block. -/
def quiet (K : ℕ) (E : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ) (u : ℝ) :=
  (∏ e ∈ E, (1 - c e * u)) ^ (K + 1)

theorem sandwich (hc : ∀ e ∈ E, 0 ≤ c e) {u : ℝ} (hu : 0 ≤ u) (hc' : ∀ e ∈ E, c e * u ≤ 1) :
    quiet K E c u ≤ (linearPairsStepProb E c u ∅) ^ (K+1) ∧
    (linearPairsStepProb E c u ∅) ^ (K+1) ≤ 1 := by
  constructor
  · apply pow_le_pow_left₀ (Finset.prod_nonneg fun e he => sub_nonneg.mpr (hc' e he))
    have hmem : (∅ : Finset (Finset (Fin n))) ∈ E.powerset.filter (fun F => totalSymmDiff F id = ∅) := by
      simp [totalSymmDiff_empty]
    have h := Finset.single_le_sum
      (f := fun F => (∏ e ∈ F, c e * u) * (∏ e ∈ E \ F, (1 - c e * u)))
      (fun F hF => by
        have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
        exact mul_nonneg (Finset.prod_nonneg fun e he => mul_nonneg (hc e (hsub he)) hu)
          (Finset.prod_nonneg fun e he => sub_nonneg.mpr (hc' e (Finset.mem_sdiff.mp he).1))) hmem
    simpa only [Finset.prod_empty, one_mul, Finset.sdiff_empty] using h
  · apply pow_le_one₀ (linearPairsStepProb_nonneg hu hc hc' _)
    rw [← sum_linearPairsStepProb_eq_one E c u]
    exact Finset.single_le_sum (fun s _ => linearPairsStepProb_nonneg hu hc hc' s) (Finset.mem_univ _)

def scaled (K : ℕ) (E : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (u v w : ℝ) (ℓ : C.LogicalClass) : ℝ :=
  combinedJointMass C P K u v w (linearPairsStepProb E c u) (noisyWitnessRecord C P K) ℓ / u ^ 2

def coeff (K : ℕ) (κ : ℝ) (ℓ : C.LogicalClass) (v : ℝ) : ℝ :=
  if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1)
  else if ℓ = C.barLClass then
    (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist + κ * Q_ro C P K v
  else 0

theorem continuous_coeff (K : ℕ) (κ : ℝ) (ℓ : C.LogicalClass) :
    Continuous (coeff C P K κ ℓ) := by
  unfold coeff
  split_ifs
  · fun_prop
  · have h : Continuous (Q_ro C P K) := continuous_finsetSum _ fun _ _ => by fun_prop
    fun_prop
  · exact continuous_const

/-- Uniformly in v, bound the full mass shift and the mass of all histories
having at least one pair firing. No subcriticality assumption is needed. -/
theorem comparison (hK : 2 ≤ K) (hm : C.halfDist = 1)
    (he : ∀ s ∈ C.stabX, s.card % 2 = 0) (hE : ∀ e ∈ E, e.card = 2)
    (hd : hasEffectiveDist3 C E) (hc : ∀ e ∈ E, 0 ≤ c e)
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (ℓ : C.LogicalClass) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      let W := scaled C P K E c (p j) v (q j) ℓ
      let N := rescaledNoisyWitness C P K (p j) v (q j) ℓ
      |W - N| < ε ∧ 0 ≤ W - quiet K E c (p j) * N ∧ W - quiet K E c (p j) * N < ε := by
  intro ε hε
  let B := (Fintype.card ((Fin n → Fin (K+1) → Bool) × (Fin (K+1) → Finset (Fin n))) : ℝ) *
    (∑ F ∈ E.powerset, ∏ e ∈ F, c e) ^ (K+1)
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_coeff C P K κ ℓ).abs.continuousOn
  let M := |coeff C P K κ ℓ x| + 1
  have hf : Tendsto (fun j => quiet K E c (p j)) atTop (𝓝 1) := by
    have h : Tendsto (fun j => ∏ e ∈ E, (1 - c e * p j)) atTop (𝓝 1) := by
      simpa using tendsto_finsetProd E (fun e _ => (hp0.const_mul (c e)).const_sub 1)
    simpa [quiet] using h.pow (K+1)
  have hsum : Tendsto (fun j => B * (p j + q j) + (1 - quiet K E c (p j)) * M)
      atTop (𝓝 0) := by
    simpa using ((hp0.add hq0).const_mul B).add ((hf.const_sub 1).mul_const M)
  have hs : ∀ᶠ j in atTop, ∀ e ∈ E, c e * p j ≤ 1 :=
    (eventually_all_finset E).mpr fun e _ =>
      ((hp0.const_mul (c e)).eventually_lt_const (by simp : _ < (1:ℝ))).mono fun _ h => h.le
  filter_upwards [hp,hq,hp0.eventually_lt_const zero_lt_one,hq0.eventually_lt_const zero_lt_one,
    (hp0.const_mul ((K:ℝ)+1)).eventually_lt_const (by simp : _ < (1:ℝ)),hs,
    noisy_witness_leading_limit C P hK hp hp0 hq hq0 hk ℓ 1 zero_lt_one,
    hsum.eventually_lt_const hε] with j hj hqj hp1 hq1 hKj hsj hN herr
  intro v hv
  let N := rescaledNoisyWitness C P K (p j) v (q j) ℓ
  let W := scaled C P K E c (p j) v (q j) ℓ
  let z := linearPairsStepProb E c (p j) ∅ ^ (K+1)
  have hN0 : 0 ≤ N := div_nonneg
    (noisyJointMass_nonneg C P hK hj.le hKj.le hv.1 hv.2 hqj hq1.le _ _) (pow_pos hj _).le
  have hNM : N ≤ M := by
    have h : |N - coeff C P K κ ℓ v| < 1 := hN v hv
    unfold M
    linarith only [(abs_lt.mp h).2, le_abs_self (coeff C P K κ ℓ v),
      show |coeff C P K κ ℓ v| ≤ |coeff C P K κ ℓ x| from hx hv]
  have hnet : 0 ≤ W - z*N ∧ W - z*N ≤ B * (p j + q j) := by
    obtain ⟨h0,h1⟩ := linearPairs_net_remainder C P hK hm he hE hd hc hj hp1.le
      hKj.le hv.1 hv.2 hqj hq1.le hsj ℓ
    unfold W N scaled rescaledNoisyWitness
    rw [hm,← mul_div_assoc, ← sub_div]
    exact ⟨div_nonneg h0 (sq_nonneg _),h1⟩
  obtain ⟨hl,hu⟩ : quiet K E c (p j) ≤ z ∧ z ≤ 1 := sandwich hc hj.le hsj
  have hl' := mul_le_mul_of_nonneg_right hl hN0
  have hu' := mul_le_of_le_one_left hN0 hu
  have hM := mul_le_mul_of_nonneg_left hNM (sub_nonneg.mpr (hl.trans hu))
  have hb := mul_nonneg (sub_nonneg.mpr (hl.trans hu)) hN0
  change |W - N| < ε ∧ 0 ≤ W - quiet K E c (p j) * N ∧ W - quiet K E c (p j) * N < ε
  rw [abs_lt]
  constructor
  · constructor <;> linarith only [hnet.1,hnet.2,hl',hu',hM,hb,herr]
  · constructor <;> linarith only [hnet.1,hnet.2,hl',hu',hM,hb,herr]

/-- The no-firing slice removes only the case of zero activations, even if a
nonempty subset of the edges has empty symmetric difference. -/
theorem all_firings (hK : 2 ≤ K) (hm : C.halfDist = 1)
    (he : ∀ s ∈ C.stabX, s.card % 2 = 0) (hE : ∀ e ∈ E, e.card = 2)
    (hd : hasEffectiveDist3 C E) (hc : ∀ e ∈ E, 0 ≤ c e)
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    {v : ℕ → ℝ} (hv : ∀ᶠ j in atTop, v j ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun j =>
      ((∑ ℓ, combinedJointMass C P K (p j) (v j) (q j) (linearPairsStepProb E c (p j))
        (noisyWitnessRecord C P K) ℓ) -
      quiet K E c (p j) * (∑ ℓ, noisyJointMass C P K (p j) (v j) (q j)
        (noisyWitnessRecord C P K) ℓ)) / p j ^ 2) atTop (𝓝 0) := by
  have H (ℓ : C.LogicalClass) : Tendsto (fun j =>
      scaled C P K E c (p j) (v j) (q j) ℓ -
      quiet K E c (p j) * rescaledNoisyWitness C P K (p j) (v j) (q j) ℓ)
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hv,comparison C P hK hm he hE hd hc hp hp0 hq hq0 hk ℓ ε hε] with j hj h
    obtain ⟨h0,h1⟩ := (h _ hj).2
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
    exact h1
  simpa only [scaled,rescaledNoisyWitness,hm,show 1+1 = (2:ℕ) by rfl,Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const_zero,sub_div,mul_div_assoc] using
    tendsto_finsetSum Finset.univ (fun ℓ _ => H ℓ)

theorem leading (hK : 2 ≤ K) (hm : C.halfDist = 1)
    (he : ∀ s ∈ C.stabX, s.card % 2 = 0) (hE : ∀ e ∈ E, e.card = 2)
    (hd : hasEffectiveDist3 C E) (hc : ∀ e ∈ E, 0 ≤ c e)
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ))
    (ℓ : C.LogicalClass) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |scaled C P K E c (p j) v (q j) ℓ - coeff C P K κ ℓ v| < ε := by
  intro ε hε
  filter_upwards [comparison C P hK hm he hE hd hc hp hp0 hq hq0 hk ℓ (ε/2) (half_pos hε),
    noisy_witness_leading_limit C P hK hp hp0 hq hq0 hk ℓ (ε/2) (half_pos hε)] with j h h'
  intro v hv
  exact lt_of_le_of_lt (abs_sub_le _ _ _) ((add_lt_add (h v hv).1 (h' v hv)).trans_eq
    (add_halves ε))

end Preserving

end
end RenewalQEC.Methods
