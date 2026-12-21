import RenewalQEC.DistanceSmall

/-! # F.1. Uniform singleton records and their mass at leading order -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ}

theorem two_single (R : Finset (Places m)) (u : Mask K) : SingleOn (two R u) R := by
  constructor
  · intro i; by_cases hi : i ∈ R <;> simp [two,hi]
  · intro i hi; simp [two,hi]

theorem uni_injective (hm : 0 < m) :
    Set.InjOn (uniMap (m := m) (K := K)) (majorSets m ×ˢ singles K : Finset _) := by
  rintro ⟨R,u⟩ h1 ⟨S,v⟩ h2 h
  have hr := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h1).1).2
  have hs := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h2).1).2
  change R.card = m+1 at hr
  obtain ⟨rfl,hx⟩ := singleOn_unique hm hr hs (two_single R u) (two_single S v) h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  have he := congrFun hx i
  simp [two,hi] at he
  rw [he]

theorem uni_disjoint (hk : 0 < K) (hm : 0 < m) : Disjoint (unis K m) (splits K m) := by
  apply Finset.disjoint_left.mpr
  intro y h1 h2
  obtain ⟨⟨R,u⟩,hr,rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨⟨S,j,b⟩,hs,he⟩ := Finset.mem_image.mp h2
  obtain ⟨hS,hj,_⟩ := split_index.mp hs
  have hR := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hr).1).2
  obtain ⟨rfl,hx⟩ := singleOn_unique hm hS hR
    (mixed_single hj (flat K b) (flat K (!b))) (two_single R u) he
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (S.erase j).card by
    rw [Finset.card_erase_of_mem hj,hS]; omega)
  obtain ⟨hn,hi'⟩ := Finset.mem_erase.mp hi
  have hj' := congrFun hx j
  have hi'' := congrFun hx i
  simp [mixed,two,hj] at hj'
  simp [mixed,two,hn,hi'] at hi''
  have ht := hj'.trans hi''.symm
  cases b
  · exact flat_ne hk ht
  · exact flat_ne hk ht.symm

theorem frac_limit {v : ℝ → ℝ} {w : ℝ} (hv : Tendsto v (𝓝[>] 0) (𝓝 w)) (u : Mask K) :
    Tendsto (fun p => frac (v p) u) (𝓝[>] 0) (𝓝 (frac w u)) := by
  unfold frac single; split_ifs <;> first | exact hv.const_sub 1 | exact tendsto_const_nhds

theorem two_limit (hk : 0 < K) (hm : 0 < m) {R : Finset (Places m)} (hr : R.card = m+1)
    {u : Mask K} (hu : u ∈ singles K) {v : ℝ → ℝ} {w : ℝ}
    (hv : Tendsto v (𝓝[>] 0) (𝓝 w)) (hw : w < 1) (hn : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 ≤ v p) :
    let x := two R u
    Tendsto (fun p => scaled K m p (v p) (clean x) (label x)) (𝓝[>] 0)
      (𝓝 (frac w u ^ (m+1))) ∧
    ∀ᶠ p in 𝓝[>] (0:ℝ), scaled K m p (v p) (clean x) (label x) ≤
      scaled K m p (v p) (clean x) (!label x) := by
  classical
  let x := two R u
  let a (p : ℝ) := 1-K*p-p*(1-v p)
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ha : Tendsto a (𝓝[>] 0) (𝓝 1) := by
    simpa using ((hp.const_mul (K:ℝ)).const_sub 1).sub (hp.mul (hv.const_sub 1))
  have hf : 0 < frac w u := by
    simp only [singles,Finset.mem_filter] at hu
    unfold frac single
    split_ifs <;> first | linarith | tauto
  have he (d : Bool) (p : ℝ) :
      experiment (source K p (v p)) 0 (2*m) (clean x) (d ^^ label x) =
      ∑ z : Mask K, source K p (v p) (move z d (u,true))^(m+1) *
        source K p (v p) (move z d (flat K false,false))^m := by
    rw [moved_score]
    exact Finset.sum_congr rfl fun z _ => two_prod R hr u (fun y => source K p (v p) (move z d y))
  have ht : Tendsto (fun p => scaled K m p (v p) (clean x) (label x)) (𝓝[>] 0)
      (𝓝 (frac w u ^ (m+1))) := by
    have hc := hp.mul hv
    have hg := (((frac_limit hv u).pow (m+1)).mul (ha.pow m)).add
      (((frac_limit hv (complement u)).pow (m+1)).mul (hc.pow m))
    simp only [one_pow,mul_one,zero_mul,zero_pow hm.ne',mul_zero,add_zero] at hg
    refine hg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p h0
    have h0' : 0 < p := h0
    have he' := he false p
    simp only [Bool.false_xor] at he'
    change _ = scaled K m p (v p) (clean x) (label x)
    rw [scaled,he',sum_flats hk]
    · have hz : mx (flat K false) u = u := by funext i; simp [mx,flat]
      have ho : mx (flat K true) u = complement u := by funext i; simp [mx,flat,complement]
      simp [move,source,renewal,site,flat_mx,hz,ho,flat_ne hk,single_scale,a,mul_pow]
      field_simp
    · intro z hn hn'
      simp only [move,Bool.false_xor,source,renewal,flat_bad z false hn hn',
        zero_pow hm.ne',mul_zero]
  refine ⟨ht,?_⟩
  have hlt := (hp.mul ht).eventually_lt ((ha.pow (m+1)).mul ((frac_limit hv u).pow m))
    (by simp only [zero_mul,one_pow,one_mul]; positivity)
  filter_upwards [hlt,self_mem_nhdsWithin,ha.eventually (lt_mem_nhds zero_lt_one),
    hv.eventually (gt_mem_nhds hw),hn] with p hl h0 ha' hv' hva
  have hp0 : 0 < p := h0
  have ha0 : 0 < a p := ha'
  have hv0 : v p < 1 := hv'
  have he' := he true p
  simp only [Bool.true_xor] at he'
  let F (z : Mask K) := source K p (v p) (move z true (u,true))^(m+1) *
    source K p (v p) (move z true (flat K false,false))^m
  have hfu : F u = a p^(m+1)*(p * frac (v p) u)^m := by
    have h0 : mx u u = flat K false := by funext i; simp [mx,flat]
    simp [F,move,h0,(mx_const u).1,source,renewal,site,single_scale,a]
  have hlu : F u ≤ ∑ z, F z := by
    apply Finset.single_le_sum _ (Finset.mem_univ _)
    intro z _
    have hnn : ∀ z, 0 ≤ source K p (v p) z :=
      site_nn ha0.le (by nlinarith) (by positivity) hp0.le
    exact mul_nonneg (pow_nonneg (hnn _) _) (pow_nonneg (hnn _) _)
  rw [scaled,scaled,he']
  refine le_trans ?_ (div_le_div_of_nonneg_right hlu (by positivity))
  rw [hfu,mul_pow,pow_succ p]
  apply le_of_mul_le_mul_left _ hp0
  apply hl.le.trans
  exact le_of_eq (by field_simp)


end
end RenewalQEC.Distance
