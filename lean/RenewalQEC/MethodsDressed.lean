import RenewalQEC.MethodsBackgroundMass

/-! # A.6. Uniform limits for the actual perturbed noise laws in Theorem S4 -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Spatial

variable {n r K : ℕ} {p q : ℕ → ℝ}
variable (C : CSSCode n r) (P : C.WitnessPartition)

theorem leading (hK : 2 ≤ K) {b : ℕ → Fin (K+1) → Step n}
    {lam : Step n} (hl : lam ∅ = 1) (hn : ∀ s, 0 ≤ lam s) (hs : Scales p b lam)
    {κ : ℝ} (hκ : 0 ≤ κ) (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ)) (ℓ : C.LogicalClass) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |mass C P K (p j) v (q j) (b j) (noisyWitnessRecord C P K) ℓ / p j ^ (C.halfDist + 1)
        - coefficient C P K lam κ ℓ v| < ε := by
  intro ε he
  let F := coefficient C P K (ones n) κ ℓ
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_coefficient C P K (ones n) κ ℓ).abs.continuousOn
  let M := |F x| + 1
  have hM : 0 < M := by unfold M; positivity
  let δ := ε / 2 / M
  have hd : 0 < δ := by unfold δ; positivity
  have h0 := combined_witness_leading_limit C P hK hl hn hκ hp hp0 hq hq0 hk ℓ
    (ε / 2) (half_pos he)
  have h1 := combined_witness_leading_limit C P hK (lam := ones n) rfl
    (fun _ => zero_le_one) hκ hp hp0 hq hq0 hk ℓ 1 zero_lt_one
  have hkp : ∀ᶠ j in atTop, ((K : ℝ) + 1) * p j < 1 :=
    (hp0.const_mul _).eventually_lt_const (by simp)
  filter_upwards [h0,h1,hp,hq,hkp,hq0.eventually_lt_const zero_lt_one,
    deviation hp hp0 hs hl hd] with j h0' h1' hp' hq' hpK hq1 hdev
  intro v hv
  let A := fun g => combinedJointMass C P K (p j) v (q j) (bgStepProb g (p j))
    (noisyWitnessRecord C P K) ℓ / p j ^ (C.halfDist + 1)
  have hA : A (ones n) ≤ M := by
    have h : |A (ones n) - F v| < 1 := h1' v hv
    have h' : |F v| ≤ |F x| := hx hv
    unfold M
    linarith [(abs_lt.mp h).2,le_abs_self (F v)]
  refine lt_of_le_of_lt (abs_sub_le _ (A lam) _) ((add_lt_add_of_le_of_lt
    (show _ ≤ ε / 2 from ?_) (h0' v hv)).trans_eq (add_halves ε))
  have hdiff := mass_error C P hK hp'.le hpK.le hv.1 hv.2 hq' hq1.le hdev
    (noisyWitnessRecord C P K) ℓ
  unfold A
  rw [← sub_div,abs_div,abs_of_pos (pow_pos hp' _)]
  apply (div_le_div_of_nonneg_right hdiff (pow_pos hp' _).le).trans
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hA hd.le).trans_eq (div_mul_cancel₀ _ hM.ne')

theorem along (hK : 2 ≤ K) {b : ℕ → Fin (K+1) → Step n}
    {lam : Step n} (hl : lam ∅ = 1) (hn : ∀ s, 0 ≤ lam s) (hs : Scales p b lam)
    {κ : ℝ} (hκ : 0 ≤ κ) (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hq : ∀ᶠ j in atTop, 0 ≤ q j) (hq0 : Tendsto q atTop (𝓝 0))
    (hk : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ)) (ℓ : C.LogicalClass)
    {v : ℕ → ℝ} {x : ℝ} (hv : ∀ᶠ j in atTop, v j ∈ Set.Icc (0 : ℝ) 1)
    (hx : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun j => mass C P K (p j) (v j) (q j) (b j) (noisyWitnessRecord C P K) ℓ /
      p j ^ (C.halfDist + 1)) atTop (𝓝 (coefficient C P K lam κ ℓ x)) := by
  have hc := (continuous_coefficient C P K lam κ ℓ).continuousAt.tendsto.comp hx
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hv,leading C P hK hl hn hs hκ hp hp0 hq hq0 hk ℓ (ε/2) (half_pos he),
    Metric.tendsto_nhds.mp hc (ε/2) (half_pos he)] with j hj hd he'
  apply lt_of_le_of_lt (dist_triangle _ (coefficient C P K lam κ ℓ (v j)) _)
  rw [Real.dist_eq]
  exact (add_lt_add (hd _ hj) he').trans_eq (add_halves _)

end Spatial
end
end RenewalQEC.Methods
