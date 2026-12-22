import RenewalQEC.GSurface

/-! # G.4–G.5. From the rate of normalized overlap to minimax risk

Record spaces may grow with distance. No cancellation of finite-distance
logarithmic corrections is assumed. -/
namespace RenewalQEC.Distance.Comparison
noncomputable section
open Real Filter Topology

theorem risk_rate {u D d : ℕ → ℝ} {γ : ℝ}
    (hd : Tendsto d atTop atTop) (hp : ∀ i, 0 < d i) (hu : ∀ i, 0 < u i)
    (h : ∀ i, u i/2 ≤ 1+D i ∧ 0 ≤ D i ∧ D i ≤ u i)
    (ht : Tendsto (fun i => log (u i)/d i) atTop (𝓝 γ)) :
    Tendsto (fun i => log (1+D i)/d i) atTop (𝓝 (max 0 γ)) ∧
    ∀ a, exp γ < a → ∀ᶠ i in atTop, D i ^ (d i)⁻¹ < a := by
  have h2 := (tendsto_const_nhds (x := log 2)).div_atTop hd
  have h3 := (tendsto_const_nhds (x := (0:ℝ))).max ht
  have hlog (i : ℕ) : max 0 (log (u i)) = log (max 1 (u i)) := by
    rcases le_total 1 (u i) with h'|h'
    · rw [max_eq_right h',max_eq_right (log_nonneg h')]
    · rw [max_eq_left h',max_eq_left (log_nonpos (hu i).le h'),log_one]
  constructor
  · have hl := h3.sub h2
    have hh := h3.add h2
    rw [sub_zero] at hl
    rw [add_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hh ?_ ?_ <;> intro i
    · change max 0 (log (u i)/d i) - log 2/d i ≤ _
      rw [← zero_div (d i),max_div_div_right (hp i).le,← sub_div]
      apply div_le_div_of_nonneg_right _ (hp i).le
      rw [hlog i,← log_div (by positivity) (by norm_num)]
      apply log_le_log (by positivity)
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact max_le (by linarith [(h i).2.1]) (by linarith [(h i).1])
    · change _ ≤ max 0 (log (u i)/d i) + log 2/d i
      rw [← zero_div (d i),max_div_div_right (hp i).le,← add_div]
      apply div_le_div_of_nonneg_right _ (hp i).le
      rw [hlog i,← log_mul (by positivity) (by norm_num)]
      exact log_le_log (by linarith [(h i).2.1]) (by
        linarith [(h i).2.2,le_max_left 1 (u i),le_max_right 1 (u i)])
  · intro a ha
    filter_upwards [((Real.continuous_exp.tendsto γ).comp ht).eventually_lt_const ha] with i hi
    have hu' := hu i
    have hp' := hp i
    refine (rpow_le_rpow (h i).2.1 (h i).2.2 (inv_nonneg.mpr hp'.le)).trans_lt ?_
    rw [rpow_def_of_pos hu',← div_eq_mul_inv]
    exact hi

theorem experiment_rate {Y : ℕ → Type} [∀ i, Fintype (Y i)]
    (P Q : ∀ i, Y i → Bool → ℝ) {d : ℕ → ℝ} {γ : ℝ}
    (hd : Tendsto d atTop atTop) (hp : ∀ i, 0 < d i)
    (ha : ∀ i y b, 0 ≤ P i y b) (hb : ∀ i y b, 0 ≤ Q i y b)
    (hr : ∀ i, 0 < bayesRisk (P i)) (hs : ∀ i, 0 < bayesRisk (Q i))
    (hu : ∀ i, 0 < U (P i) (Q i))
    (ht : Tendsto (fun i => log (U (P i) (Q i))/d i) atTop (𝓝 γ)) :
    Tendsto (fun i => log (1+minimax (P i) (Q i))/d i) atTop (𝓝 (max 0 γ)) ∧
    ∀ a, exp γ < a → ∀ᶠ i in atTop, minimax (P i) (Q i) ^ (d i)⁻¹ < a :=
  risk_rate hd hp hu (fun i => sandwich (ha i) (hb i) (hr i) (hs i)) ht

end
end RenewalQEC.Distance.Comparison
