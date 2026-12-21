import RenewalQEC.SpatiallyCorrelatedCSS

/-! # A.6. Independent rounds with a different lower-order perturbation in each round -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Spatial

variable {n r K : ℕ} {p q : ℕ → ℝ}

abbrev Step (n : ℕ) := Finset (Fin n) → ℝ
abbrev Path (n K : ℕ) := Fin (K + 1) → Finset (Fin n)

def pathProb (b : Fin (K + 1) → Step n) (ζ : Path n K) := ∏ t, b t (ζ t)

def Scales (p : ℕ → ℝ) (b : ℕ → Fin (K + 1) → Step n) (lam : Step n) : Prop :=
  ∀ t s, Tendsto (fun j => b j t s / p j ^ s.card) atTop (𝓝 (lam s))

variable {b : ℕ → Fin (K+1) → Step n} {lam : Step n}

theorem path_limit (hs : Scales p b lam) (ζ : Path n K) :
    Tendsto (fun j => pathProb (b j) ζ / p j ^ bgWeight ζ) atTop
      (𝓝 (∏ t, lam (ζ t))) := by
  simpa only [pathProb, bgWeight, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum] using
    tendsto_finsetProd Finset.univ (fun t _ => hs t (ζ t))

theorem nonempty_limit (hp0 : Tendsto p atTop (𝓝 0)) (lam : Step n) :
    Tendsto (fun j => ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      lam s * p j ^ s.card) atTop (𝓝 0) := by
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Finset (Fin n))).erase ∅)]
  refine tendsto_finsetSum _ fun s h => ?_
  have hn := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp h).1)
  simpa [zero_pow hn] using (hp0.pow s.card).const_mul (lam s)

theorem canonical (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hl : lam ∅ = 1) :
    Scales (K := K) p (fun j _ => bgStepProb lam (p j)) lam := by
  intro t s
  by_cases h : s = ∅
  · simpa [bgStepProb,h,hl] using (nonempty_limit hp0 lam).const_sub 1
  · apply tendsto_const_nhds.congr'
    filter_upwards [hp] with j hj
    simp [bgStepProb,h,(pow_pos hj s.card).ne']

def ones (n : ℕ) : Step n := fun _ => 1

theorem reference_limit (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (ζ : Path n K) :
    Tendsto (fun j => bgSeqProb (bgStepProb (ones n) (p j)) ζ / p j ^ bgWeight ζ)
      atTop (𝓝 1) := by
  simpa [ones] using path_limit (canonical hp hp0 (lam := ones n) rfl) ζ

theorem deviation (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hs : Scales p b lam) (hl : lam ∅ = 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ ζ : Path n K,
      |pathProb (b j) ζ - bgSeqProb (bgStepProb lam (p j)) ζ| ≤
        ε * bgSeqProb (bgStepProb (ones n) (p j)) ζ := by
  rw [Filter.eventually_all]
  intro ζ
  have h := ((path_limit hs ζ).sub (path_limit (canonical hp hp0 hl) ζ)).abs
  rw [sub_self,abs_zero] at h
  have hb := (reference_limit hp hp0 ζ).const_mul ε
  filter_upwards [hp, h.eventually_lt hb (by simpa)] with j hj hj'
  have hpow := pow_pos hj (bgWeight ζ)
  rw [← sub_div,abs_div,abs_of_pos hpow,← mul_div_assoc,div_lt_div_iff_of_pos_right hpow] at hj'
  exact hj'.le

def budget (lam : Step n) (K : ℕ) := 1 + ∑ ζ : Path n K, ∏ t, lam (ζ t)

theorem domination (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hs : Scales p b lam) (hn : ∀ s, 0 ≤ lam s) :
    ∀ᶠ j in atTop, ∀ ζ : Path n K,
      pathProb (b j) ζ ≤ budget lam K * bgSeqProb (bgStepProb (ones n) (p j)) ζ := by
  rw [Filter.eventually_all]
  intro ζ
  have h := (reference_limit hp hp0 ζ).const_mul (budget lam K)
  have he : (∏ t, lam (ζ t)) < budget lam K * 1 := by
    rw [mul_one,budget]
    exact (Finset.single_le_sum (f := fun ξ : Path n K => ∏ t, lam (ξ t))
      (fun _ _ => Finset.prod_nonneg fun _ _ => hn _) (Finset.mem_univ ζ)).trans_lt
        (lt_one_add _)
  filter_upwards [hp,(path_limit hs ζ).eventually_lt h he] with j hj hj'
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right (pow_pos hj _)] at hj'
  exact hj'.le

end Spatial
end
end RenewalQEC.Methods
