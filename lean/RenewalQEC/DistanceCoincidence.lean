import RenewalQEC.DistanceJoint

/-! # F.3. Simultaneous majorities when the code is fixed -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


theorem endpoint_source (hk : 2 ≤ K) (x y : BitVecAt m) (p : ℝ) :
    endMass (1-K*p) p x y =
    ∏ i, source K p (3/4) (boundaryHist K (zipEnds x y) i) := by
  have hk0 : 0 < K := by omega
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [boundaryHist,Function.comp_apply,zipEnds]
  cases x i <;> cases y i <;>
    simp [source,renewal,site,single,flat_ne hk0,boundaryWord,endEntry] <;> ring

theorem active_ends (hk : 0 < K) (x y : BitVecAt m) :
    active (boundaryHist K (zipEnds x y)) = bits x ∪ bits y := by
  ext i
  simp only [active,bits,boundaryHist,Function.comp_apply,zipEnds,boundaryWord,
    Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  cases x i <;> cases y i <;> simp [flat_ne hk]

theorem both_leading (hk : 2 ≤ K) {x y : BitVecAt m} (hx : majorBit x) (hy : majorBit y)
    (hl : light (boundaryHist K (zipEnds x y))) :
    (bits x).card = m+1 ∧ y = x := by
  have hu := hl.2
  rw [active_ends (by omega : 0 < K)] at hu
  have hx' : m < (bits x).card := of_decide_eq_true hx
  have hy' : m < (bits y).card := of_decide_eq_true hy
  have he : bits x = bits x ∪ bits y :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have hf : bits y = bits x ∪ bits y :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
  exact ⟨le_antisymm (he.symm ▸ hu) hx',(subsetsOf m).injective (hf.trans he.symm)⟩

theorem diagonal_limit (K : ℕ) (x : BitVecAt m) (hx : (bits x).card = m+1) :
    Tendsto (fun p => endMass (1-K*p) p x x / p^(m+1)) (𝓝[>] 0) (𝓝 ((3/4:ℝ)^(m+1))) := by
  have ha := ((bases_one (p := fun p => p) K tendsto_id).1.pow m).const_mul ((3/4:ℝ)^(m+1))
  rw [one_pow,mul_one] at ha
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have h : 0 < p := hp
  rw [endMass,bits_product x (fun b => endEntry (1-K*p) p b b),hx,show 2*m+1-(m+1)=m by omega]
  simp only [endEntry,Bool.false_eq_true,↓reduceIte]
  rw [show 3*p/4 = 3/4*p by ring,mul_pow]
  field_simp

theorem both_pointwise (hk : 2 ≤ K) (x y : BitVecAt m) :
    Tendsto (fun p => (if majorBit x ∧ majorBit y then endMass (1-K*p) p x y else 0) / p^(m+1))
      (𝓝[>] 0) (𝓝 (if (bits x).card = m+1 ∧ y = x then (3/4:ℝ)^(m+1) else 0)) := by
  by_cases hd : (bits x).card = m+1 ∧ y = x
  · rw [if_pos hd,hd.2]
    have hx : majorBit x = true := decide_eq_true (by rw [hd.1]; omega : m < (bits x).card)
    simp only [hx,and_self,↓reduceIte]
    exact diagonal_limit K x hd.1
  rw [if_neg hd]
  by_cases h : majorBit x ∧ majorBit y
  · have hn : ¬light (boundaryHist K (zipEnds x y)) :=
      fun hl => hd (both_leading hk h.1 h.2 hl)
    simp only [if_pos h,endpoint_source hk]
    exact heavy_mass hn (tendsto_const_nhds (x := (3/4:ℝ)))
  · simp [h]

theorem both_fixed (hk : 2 ≤ K) (m : ℕ) :
    Tendsto (fun p => bothLoss m (1-K*p) p / p^(m+1)) (𝓝[>] 0)
      (𝓝 (Nrows m*(3/4:ℝ)^(m+1))) := by
  have ht := tendsto_finsetSum (Finset.univ : Finset (BitVecAt m)) (fun x _ =>
    tendsto_finsetSum Finset.univ (fun y _ => both_pointwise hk x y))
  have he (x : BitVecAt m) :
      (∑ y, if (bits x).card = m+1 ∧ y = x then (3/4:ℝ)^(m+1) else 0) =
      if (bits x).card = m+1 then (3/4:ℝ)^(m+1) else 0 := by
    by_cases hx : (bits x).card = m+1 <;> simp [hx]
  simp only [he] at ht
  have hf : (∑ x : BitVecAt m, if (bits x).card = m+1 then (3/4:ℝ)^(m+1) else 0) =
      Nrows m * (3/4:ℝ)^(m+1) := by
    change (∑ x : BitVecAt m, if (subsetsOf m x).card = m+1 then (3/4:ℝ)^(m+1) else 0) = _
    rw [(subsetsOf m).sum_comp (fun R => if R.card = m+1 then (3/4:ℝ)^(m+1) else 0),
      ← Finset.sum_filter]
    have hg : (Finset.univ : Finset (Finset (Places m))).filter (fun R => R.card = m+1) =
        majorSets m := by ext; simp [majorSets,Finset.mem_powersetCard]
    rw [hg]
    simp [majorSets,Nrows,Finset.card_powersetCard]
  rw [hf] at ht
  simpa only [bothLoss,Finset.sum_div] using ht

end
end RenewalQEC.Distance
