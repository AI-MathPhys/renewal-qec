import RenewalQEC.DistancePairSupport

/-! # Supplement A.6. Mixture Bayes risks for any fixed horizon -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace LinearPair


variable {K : ℕ}

variable {ι : Type} {l : Filter ι} {p v q : ι → ℝ} {w : ℝ}

def lawA (K : ℕ) (p q : ℝ) (y : Rec K) (d : Bool) := table K p p q y d / p
def lawB (K : ℕ) (p q : ℝ) (y : Rec K) (d : Bool) := table K p (3/4) q y d / p

def mix (K : ℕ) (a b p q : ℝ) := mixture (lawA K p q) (lawB K p q) a b

def loss (a b : ℝ) (t : Time K) := min (a*rate 0 t + b*rate (3/4) t) (a*(1/2)+b*(1/2))

theorem table_nn (hk : 0 < K) {p q v : ℝ} (hp : 0 < p) (hp' : p < 1/((K:ℝ)+2))
    (hv : 0 < v) (hv' : v < 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (y : Rec K) (d : Bool) :
    0 ≤ table K p v q y d := by
  have he := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+2)).mp hp'
  have h1 : p < 1-K*p := by nlinarith
  have h2 : 0 < 1-p/2 := by nlinarith [show 0 ≤ (K:ℝ)*p by positivity]
  have hm (a : Atom K) : 0 ≤ mass p v a := by
    rw [← atomic_law hk]; exact renew_nn hp h1 hv hv' _
  refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ ?_
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hm _) (hm _)) (hm _)) (by positivity)
  · simp only [emission]
    split
    · exact mul_nonneg (readout_nn hq _ _) (readout_nn hq _ _)
    · exact le_rfl

theorem mix_nn (hk : 0 < K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᶠ i in l, ∀ y d, 0 ≤ mix K a b (p i) (q i) y d := by
  have hp0 := hp.mono_right nhdsWithin_le_nhds
  filter_upwards [hp.eventually self_mem_nhdsWithin,hq.eventually self_mem_nhdsWithin,
    hp0.eventually (gt_mem_nhds (by positivity : (0:ℝ)<1/((K:ℝ)+2))),
    hp0.eventually (gt_mem_nhds zero_lt_one),
    (hq.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)]
    with i h1 h2 h3 h4 h5 y d
  have h0 : 0 < p i := h1
  have hh : q i ∈ Set.Icc (0:ℝ) 1 := ⟨h2,le_of_lt h5⟩
  exact add_nonneg (mul_nonneg ha (div_nonneg (table_nn hk h0 h3 h0 h4 hh y d) h0.le))
    (mul_nonneg hb (div_nonneg (table_nn hk h0 h3 (by norm_num : (0:ℝ)<3/4)
      (by norm_num) hh y d) h0.le))

theorem mix_entry (hk : 0 < K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0))
    (a b : ℝ) (y : Rec K) (d : Bool) (hr : regular y d) :
    Tendsto (fun i => mix K a b (p i) (q i) y d) l
      (𝓝 (a*(∑ x, coeff 0 x y d)+b*(∑ x, coeff (3/4) x y d))) := by
  have hq0 := hq.mono_right nhdsWithin_le_nhds
  exact ((leading hk hp (hp.mono_right nhdsWithin_le_nhds) hq0 y d hr).const_mul a).add
    ((leading hk hp tendsto_const_nhds hq0 y d hr).const_mul b)

theorem loss_sum (hk : 0 < K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∑ t : Time K, loss a b t) =
      a*((K+1:ℝ)/2)+b*((K:ℝ)/2)+min a (b*(1/2)) := by
  have hl : (0 : Time K) ≠ Fin.last K := by simp [Fin.ext_iff,hk.ne]
  have he (t : Time K) : loss a b t = (a+b)/2 -
      (if t = 0 then (b/4 - (min a (b*(1/2)))/2) else 0) -
      (if t = Fin.last K then (b/4 - (min a (b*(1/2)))/2) else 0) := by
    have hg : min (a*(1-0)+b*(1-3/4)) (a*(1/2)+b*(1/2)) =
        (a+b)/2 - (b/4 - (min a (b*(1/2)))/2) := by
      rcases le_total a (b*(1/2)) with h|h
      · rw [min_eq_left h,min_eq_left (by linarith : a*(1-0)+b*(1-3/4) ≤ a*(1/2)+b*(1/2))]
        ring
      · rw [min_eq_right h,min_eq_right (by linarith : a*(1/2)+b*(1/2) ≤ a*(1-0)+b*(1-3/4))]
        ring
    by_cases h : t = 0
    · subst t; simpa [loss,rate,hl] using hg
    by_cases g : t = Fin.last K
    · subst t; simpa [loss,rate,hl.symm] using hg
    simp only [loss,rate,h,g,or_self,↓reduceIte,mul_one,sub_zero]
    rw [min_eq_right (by linarith : a*(1/2)+b*(1/2) ≤ a+b)]
    ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  simp; ring

theorem mixture_risk (hk : 0 < K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun i => bayesRisk (mix K a b (p i) (q i))) l
      (𝓝 (a*((K+1:ℝ)/2)+b*((K:ℝ)/2)+min a (b*(1/2)))) := by
  classical
  let F (i : ι) (y : Rec K) := min (mix K a b (p i) (q i) y false) (mix K a b (p i) (q i) y true)
  let U := Finset.univ.image (conflict (K := K))
  have h1 : Tendsto (fun i => ∑ y ∈ U, F i y) l (𝓝 (∑ t : Time K, loss a b t)) := by
    simp only [U,Finset.sum_image (distinct K).injOn]
    refine tendsto_finsetSum _ fun t _ => ?_
    have he (d) := mix_entry hk hp hq a b (conflict t) d (Or.inl (by simp [conflict]))
    simpa only [conflict_sum hk,Bool.false_eq_true,↓reduceIte,loss,F] using (he false).min (he true)
  have h2 : Tendsto (fun i => ∑ y ∈ Finset.univ \ U, F i y) l (𝓝 0) := by
    have hv (y : Rec K) (hy : y ∈ Finset.univ \ U) : Tendsto (fun i => F i y) l (𝓝 0) := by
      have hn : ¬∃ t, y = conflict t := by
        rintro ⟨t,rfl⟩; exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      have he := mix_entry hk hp hq a b y (canLose y) (regular_choice y)
      rw [other_sum hk _ _ hn,other_sum hk _ _ hn,mul_zero,mul_zero,add_zero] at he
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
      · exact (mix_nn hk hp hq ha hb).mono fun _ h => le_min (h _ _) (h _ _)
      · exact Eventually.of_forall fun _ => by
          cases canLose y
          · exact min_le_left _ _
          · exact min_le_right _ _
    simpa using tendsto_finsetSum _ hv
  rw [← loss_sum hk ha hb,← add_zero (∑ t : Time K, loss a b t)]
  refine (h1.add h2).congr fun i => ?_
  rw [add_comm,Finset.sum_sdiff (Finset.subset_univ U),bayesRisk_bool]

end LinearPair

end
end RenewalQEC.Distance
