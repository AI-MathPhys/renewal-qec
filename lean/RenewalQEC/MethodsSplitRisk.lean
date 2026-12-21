import RenewalQEC.MethodsSix

/-! # A.2. Uniformity over all randomized rules on the full record -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Rate

open AuditF

variable {K : ℕ}

def fraction (δ : RandomizedDecoder (Row K) Bool) (b : Bool) :=
  (∑ i ∈ boundarySplitRecords K, δ.prob i b) / 6

theorem complementary (hk : 2 ≤ K) (δ : RandomizedDecoder (Row K) Bool) :
    fraction δ true = 1 - fraction δ false := by
  have h : ∑ i ∈ boundarySplitRecords K, (δ.prob i true + δ.prob i false) = 6 := by
    simp_rw [← Fintype.sum_bool,δ.sum_one,Finset.sum_const,card_boundarySplitRecords hk]
    norm_num
  rw [Finset.sum_add_distrib] at h
  unfold fraction; linarith

def cost (W : Table (Row K)) (δ : RandomizedDecoder (Row K) Bool) :=
  (risk W δ - bayesRisk W) / bayesRisk W

theorem charge (W : Table (Row K)) (δ : RandomizedDecoder (Row K) Bool)
    (b : Bool) (i : Row K) (hr : 0 < bayesRisk W) :
    unitGap W b i * δ.prob i b ≤ recordExcessRisk W δ i / bayesRisk W := by
  rw [unitGap,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hr.le
  apply le_trans _ (Finset.single_le_sum (s := Finset.univ)
    (f := fun ℓ => (maxClassMass W i - W i ℓ) * δ.prob i ℓ)
    (fun ℓ _ => mul_nonneg (sub_nonneg.mpr (le_maxClassMass W i ℓ)) (δ.nonneg i ℓ))
    (Finset.mem_univ b))
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub (le_maxClassMass W i (!b)) le_rfl) (δ.nonneg i b)

theorem uniform {W : ℝ → Table (Row K)} {a : ℝ} (b : Bool)
    (ha : Regular W) (hr : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < bayesRisk (W p))
    (ht : ∀ y ∈ boundarySplitRecords K,
      Tendsto (fun p => unitGap (W p) b y) (𝓝[>] 0) (𝓝 (a/6))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ δ : RandomizedDecoder (Row K) Bool,
      a*fraction δ b - C*p ≤ cost (W p) δ := by
  let s := boundarySplitRecords K
  have h (y : Row K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝[>] (0:ℝ),
      y ∈ s → |unitGap (W p) b y - a/6| ≤ C*p := by
    by_cases hy : y ∈ s
    · obtain ⟨c,hc,hv⟩ := (((ha y (!b)).sub (ha y b)).div ha.bayes).linear (ht y hy)
      exact ⟨c,hc,hv.mono fun _ h₁ _ => h₁⟩
    · exact ⟨1,one_pos,Eventually.of_forall fun _ he => (hy he).elim⟩
  choose C hC hc using h
  refine ⟨∑ y ∈ s, C y,Finset.sum_nonneg (fun i _ => (hC i).le),?_⟩
  filter_upwards [eventually_all.mpr hc,hr,self_mem_nhdsWithin] with p hp hw hpos δ
  refine le_trans ?_ (div_le_div_of_nonneg_right (sum_recordExcessRisk_subset_le (W p) δ s) hw.le)
  unfold fraction
  rw [← mul_div_assoc,div_eq_mul_one_div,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => le_trans ?_ (charge _ _ b _ hw)
  have hf := (abs_le.mp (hp i hi)).1
  have hu : δ.prob i b ≤ 1 := by
    rw [← δ.sum_one i]
    exact Finset.single_le_sum (fun j _ => δ.nonneg i j) (Finset.mem_univ b)
  have h1 := mul_le_mul_of_nonneg_right hf (δ.nonneg i b)
  have h₂ := mul_le_of_le_one_right (mul_nonneg (hC i).le (show 0 < p from hpos).le) hu
  linarith

theorem split_risk (hk : 2 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ δ : RandomizedDecoder (Row K) Bool,
      2/((K:ℝ)+1) * fraction δ false - C*p ≤ cost (horizonLawA K p) δ ∧
      5/(8*(K:ℝ)-6) * (1-fraction δ false) - C*p ≤ cost (horizonLawB K p) δ := by
  have ha : Regular (horizonLawA K) := horizon_regular hk (.id 0)
  have hb : Regular (horizonLawB K) := horizon_regular hk (.const _ _)
  obtain ⟨u,hu,h₁⟩ := uniform false ha (horizon_pos hk |>.mono fun _ h => h.1)
    (fun _ hy => (gaps hk hy).1)
  obtain ⟨v,hv,h₂⟩ := uniform true hb (horizon_pos hk |>.mono fun _ h => h.2)
    (fun _ hy => (gaps hk hy).2)
  refine ⟨u+v,add_nonneg hu hv,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with p hp hq hpos δ
  have hp' : 0 ≤ p := (show 0 < p from hpos).le
  rw [← complementary hk δ]
  exact ⟨le_trans (by linarith [mul_nonneg hv hp']) (hp δ),
    le_trans (by linarith [mul_nonneg hu hp']) (hq δ)⟩

end Rate
end
end RenewalQEC.Methods
