import RenewalQEC.GProductTilt

/-! # G.5. Explicit finite loss from the ranges of the block log ratios -/
namespace RenewalQEC.Distance.Surface.Match
noncomputable section
open Real Finset
variable {I : Type} [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] {a b : ∀ i, X i → ℝ} {t B C V : ℝ}

theorem menu_floor (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, 0 ≤ b i x)
    (hs : ∀ i x, 0 < a i x ↔ 0 < b i x) (h : ∀ i, 0 < shared (a i) (b i) t)
    (ht : t ∈ rangeT) (hm : IsMinOn (objective a b B C) rangeT t)
    (hv : 0 ≤ V) (hu : ∑ i, spread (law (a i) (b i) t) (score (a i) (b i)) ≤ V) :
    exp (objective a b B C t - √V) ≤
      ∑ z, min (exp (-B)*product a z) (exp (-C)*product b z) := by
  have he := endpoints ht hm (objective_slope h)
  rw [sub_eq_add_neg,exp_add]
  refine block_floor (product_factors ha hb hs h) (product_nn fun i => law_nn (h i))
    ?_ ht he.1 he.2 (sqrt_nonneg _) ?_
  · rw [product_total]
    exact prod_eq_one fun i _ => law_total (h i)
  rw [variance_total (fun i => law_total (h i)) (fun i => score (a i) (b i)),sq_sqrt hv]
  exact hu

theorem range_floor (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, 0 ≤ b i x)
    (hs : ∀ i x, 0 < a i x ↔ 0 < b i x) (h : ∀ i, 0 < shared (a i) (b i) t)
    (ht : t ∈ rangeT) (hm : IsMinOn (objective a b B C) rangeT t)
    {l u : I → ℝ} (hu : ∀ i x, 0 < a i x → score (a i) (b i) x ∈ Set.Icc (l i) (u i))
    (hv : (∑ i, (u i-l i)^2/4) ≤ V) :
    exp (objective a b B C t - √V) ≤
      ∑ z, min (exp (-B)*product a z) (exp (-C)*product b z) := by
  refine menu_floor ha hb hs h ht hm
    ((sum_nonneg fun i _ => by positivity).trans hv) (le_trans ?_ hv)
  refine sum_le_sum fun i _ => popoviciu (law_nn (h i)) (law_total (h i)) ?_
  intro x hx
  apply hu
  by_contra hn
  simp [law,commonWeight,hn] at hx

end
end RenewalQEC.Distance.Surface.Match
