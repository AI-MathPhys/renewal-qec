import RenewalQEC.GMixedLower
import RenewalQEC.GUpperRisk
import RenewalQEC.GNegative
import RenewalQEC.GRiskRate

/-! # G.5. Physical P3, including convergent weights and the positive excess exponent -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {p v w q r b c : ℝ} {B C : ℕ → ℝ}

theorem physical_P3 (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1)
    (hb : Tendsto (fun m => B m/(side m:ℝ)) atTop (𝓝 b))
    (hc : Tendsto (fun m => C m/(side m:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun m => log (weighted m p v w q r (B m) (C m))/(side m:ℝ)) atTop
      (𝓝 (least (normalized (ceiling p v w q r) b c))) := by
  obtain ⟨t,ht,hm⟩ := minimum_exists (normalized_cont (ceiling_cont h hw hq hh hr) b c)
  rw [least_eq ht hm]
  refine tendsto_order.2 ⟨fun z hz => ?_,fun z hz => upper_rate h hw hq hh hr hb hc ht hz⟩
  obtain ⟨T,U,s,hs,he⟩ := select_menu (b := b) (c := c) (z := z) h hw hh hr
    (fun _ hx => hz.trans_le (hm hx))
  exact mixed_lower (T := T) (U := U) h hw hq hs hb hc he

theorem cross_eq (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) :
    crossMass m p v w q r = weighted m p v w q r
      (log (optimal m p v q r)) (log (optimal m p w q r)) := by
  unfold weighted
  rw [exp_neg,exp_neg,exp_log (optimal_pos h hq m),
    exp_log (optimal_pos {h with recur := hw} hq m),Fintype.sum_prod_type]
  unfold crossMass Comparison.U Comparison.unitMass
  simp only [div_eq_inv_mul]
  rfl

theorem cross_limit (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    (∀ m, 0 < crossMass m p v w q r) ∧
    Tendsto (fun m => log (crossMass m p v w q r)/(side m:ℝ)) atTop (𝓝 (gamma p v w q r)) := by
  simp only [cross_eq h hw hq]
  exact ⟨fun m => weighted_pos h hw m _ _,
    physical_P3 h hw hq hh hr (oracle_limit h hq hh hr)
      (oracle_limit {h with recur := hw} hq hh hr)⟩

theorem physical_excess (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    Tendsto (fun m => log (1+excess m p v w q r)/(side m:ℝ)) atTop
      (𝓝 (max 0 (gamma p v w q r))) := by
  have hd : Tendsto (fun m => (side m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun m => show m ≤ side m by unfold side; omega) tendsto_id)
  obtain ⟨hu,ht⟩ := cross_limit h hw hq hh hr
  exact (Comparison.risk_rate hd (fun m => by unfold side; positivity)
    hu (physical_sandwich h hw hq) ht).1

end
end RenewalQEC.Distance.Surface.Square
