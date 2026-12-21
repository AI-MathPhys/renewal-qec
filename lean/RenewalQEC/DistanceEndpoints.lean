import RenewalQEC.DistanceMarkov

import RenewalQEC.SyndromeIdentification

/-! # F.2. Derivation of endpoint statistics from the full site law -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

def ends (hk : 0 < K) (z : Site K) : Boundary :=
  (z.1 ⟨0,hk⟩, z.1 ⟨K-1,by omega⟩ ^^ z.2)

def source (K : ℕ) (p v : ℝ) := renewal K (1-K*p) p v

def mid (K : ℕ) (j : Fin (K-1)) : Mask K := stepMask K (j.val+1)

theorem mid_injective (K : ℕ) : Function.Injective (mid K) := by
  intro i j h
  have hi := congrFun h ⟨i.val+1,by omega⟩
  have hj := congrFun h ⟨j.val+1,by omega⟩
  simp [mid,stepMask] at hi hj
  omega

open scoped Classical in
theorem mid_sum (f : Mask K → ℝ) :
    ∑ u : Mask K, (if interior u then f u else 0) =
      ∑ j, f (mid K j) := by
  classical
  let e : Fin (K-1) ↪ Mask K := ⟨mid K,mid_injective K⟩
  have he (u : Mask K) : interior u ↔ u ∈ Finset.univ.map e := by
    simp [interior, e, mid, eq_comm]
  simp only [he,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter, Finset.sum_map]
  rfl

theorem endpoint_law (hk : 0 < K) (p v : ℝ) (f : Boundary → ℝ) :
    ∑ z, source K p v z * f (ends hk z) =
      (1-2*p+p*v)*f (false,false) + p*(1-v)*f (true,false) +
      p*(1-v)*f (false,true) + p*v*f (true,true) := by
  classical
  let P := source K p v
  let g (u : Mask K) := P (u,true) * f (ends hk (u,true)) +
    P (u,false) * f (ends hk (u,false))
  have he (u : Mask K) : g u =
      (if u = flat K false then g (flat K false) else 0) +
      (if u = flat K true then g (flat K true) else 0) +
      (if interior u then p*f (false,false) else 0) := by
    by_cases h : u = flat K false
    · have hn : ¬ interior u := fun h' => (interior_not_flat h' hk).1 h
      simp [h,(flat_ne hk).symm,show ¬ interior (flat K false) from h ▸ hn]
    by_cases h' : u = flat K true
    · have hn : ¬ interior (flat K true) := fun he' => (interior_not_flat he' hk).2 rfl
      simp [hn,h',flat_ne hk]
    by_cases hi : interior u
    · obtain ⟨h0,h1⟩ := interior_ends hi hk
      simp [g,P,source,renewal,site,single,h,h',hi,ends,h0,h1]
    · simp [g,P,source,renewal,site,single,h,h',hi]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change ∑ u, g u = _
  rw [Finset.sum_congr rfl (fun u _ => he u), Finset.sum_add_distrib, Finset.sum_add_distrib,
    mid_sum (fun _ => p*f (false,false))]
  have h0 (b : Bool) : ends hk (flat K b,true) = (b,!b) := by cases b <;> rfl
  have h1 (b : Bool) : ends hk (flat K b,false) = (b,b) := by cases b <;> rfl
  simp [g,P,source,renewal,site,single,flat_ne hk,h0,h1,Nat.cast_sub hk]
  ring

theorem source_one (hk : 0 < K) (p v : ℝ) : ∑ z, source K p v z = 1 := by
  have h := endpoint_law hk p v (fun _ => 1)
  simp only [mul_one] at h
  linarith

theorem experiment_one {P : Site K → ℝ} (h : ∑ z, P z = 1) (q : ℝ) (n : ℕ) :
    ∑ y, ∑ b, experiment P q n y b = 1 := by
  rw [Fintype.sum_prod_type]
  apply Eq.trans _ (iid_one (n := n+1) h)
  rw [← (unpack K n).sum_comp,Fintype.sum_prod_type,← (terminalEquiv n).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold experiment
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold history
  simp only [← Finset.mul_sum,channel_sum,mul_one]
  rfl

theorem minimax_attained {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L] (A B : Y → L → ℝ) :
    ∃ δ, relative A B δ = minimax A B := by
  obtain ⟨δ,_,h⟩ := exists_min_over_randomizedDecoders
    ((((continuous_risk_table A).sub (continuous_const (y := bayesRisk A))).div_const (bayesRisk A)).max
      (((continuous_risk_table B).sub (continuous_const (y := bayesRisk B))).div_const (bayesRisk B)))
  exact ⟨δ,h⟩

variable {w : ℕ}

abbrev Block (K w : ℕ) := (Fin w → Site K) × Boundary
def blockMass (P : Site K → ℝ) (q : ℝ) (z : Block K w) :=
  iidMass P z.1 * (bern q z.2.1 * bern q z.2.2)

def blockSign (hk : 0 < K) (f : Boundary → Bool) (z : Block K w) :=
  (∏ i, paritySign (f (ends hk (z.1 i)))) * paritySign (f z.2)

def hit (hk : 0 < K) (z : Block K w) :=
  decide (blockSign hk Prod.fst z = -1 ∧ blockSign hk Prod.snd z = -1)

theorem block_expect (hk : 0 < K) (p v q : ℝ) (w : ℕ) (f : Boundary → Bool) :
    ∑ z : Block K w, blockMass (source K p v) q z * blockSign hk f z =
      ((1-2*p+p*v)*paritySign (f (false,false)) + p*(1-v)*paritySign (f (true,false)) +
       p*(1-v)*paritySign (f (false,true)) + p*v*paritySign (f (true,true)))^w *
      (∑ b : Boundary, bern q b.1*bern q b.2*paritySign (f b)) := by
  let g := fun z => source K p v z * paritySign (f (ends hk z))
  rw [← endpoint_law hk p v (fun b => paritySign (f b)), Fintype.sum_prod_type]
  have hg : (∑ z, g z)^w = ∑ x : Fin w → Site K, ∏ i, g (x i) := by
    rw [← Fintype.prod_sum (fun (_ : Fin w) => g)]
    simp
  rw [hg,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [blockMass,blockSign,iidMass,g,Finset.prod_mul_distrib]
  ring

theorem block_one {P : Site K → ℝ} (hp : ∑ z, P z = 1) (q : ℝ) (w : ℕ) :
    ∑ z : Block K w, blockMass P q z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [blockMass, ← Finset.mul_sum,← Finset.sum_mul,iid_one hp]
  simp [Fintype.sum_prod_type,bern]
  ring

theorem block_indicator (hk : 0 < K) (z : Block K w) :
    (if hit hk z then (1:ℝ) else 0) =
    (1-blockSign hk Prod.fst z-blockSign hk Prod.snd z+
      blockSign hk (fun b => b.1 ^^ b.2) z)/4 := by
  have he (f : Boundary → Bool) : blockSign hk f z = 1 ∨ blockSign hk f z = -1 := by
    have h : blockSign hk f z * blockSign hk f z = 1 := by
      unfold blockSign
      rw [mul_mul_mul_comm,← Finset.prod_mul_distrib]
      simp [paritySign_sq]
    exact sq_eq_one_iff.mp (by rwa [sq])
  have h : blockSign hk (fun b => b.1 ^^ b.2) z =
      blockSign hk Prod.fst z * blockSign hk Prod.snd z := by
    simp only [blockSign,paritySign_xor,Finset.prod_mul_distrib]; ring
  rw [h]
  rcases he Prod.fst with h1|h1 <;> rcases he Prod.snd with h2|h2 <;> norm_num [hit,h1,h2]

theorem block_endpoint (hk : 0 < K) (p v q : ℝ) (w : ℕ) (b : Bool) :
    ∑ z : Block K w, (if hit hk z = b then blockMass (source K p v) q z else 0) =
    bern (endpoint w p q v) b := by
  let P := blockMass (w := w) (source K p v) q
  have h0 : ∑ z, P z = 1 := block_one (source_one hk p v) _ _
  have h1 : ∑ z, P z * blockSign hk Prod.fst z = (1-2*p)^w*(1-2*q) := by
    apply (block_expect hk p v q w Prod.fst).trans
    simp [paritySign,Fintype.sum_prod_type,bern]; left; ring
  have h2 : ∑ z, P z * blockSign hk Prod.snd z = (1-2*p)^w*(1-2*q) := by
    apply (block_expect hk p v q w Prod.snd).trans
    simp [paritySign,Fintype.sum_prod_type,bern]; left; ring
  have h3 : ∑ z, P z * blockSign hk (fun b => b.1 ^^ b.2) z = (1-4*p+4*p*v)^w*(1-2*q)^2 := by
    apply (block_expect hk p v q w (fun b => b.1 ^^ b.2)).trans
    simp [paritySign,Fintype.sum_prod_type,bern]; ring
  have hh : ∑ z, (if hit hk z then P z else 0) = endpoint w p q v := by
    calc
      _ = ∑ z, P z * (if hit hk z then (1:ℝ) else 0) := by simp
      _ = _ := by
        simp_rw [block_indicator hk, ← mul_div_assoc, mul_add, mul_sub, mul_one,
          ← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,h0,h1,h2,h3]
        unfold endpoint; ring
  cases b
  · change ∑ z, (if hit hk z = false then P z else 0) = 1-endpoint w p q v
    rw [← h0,← hh,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by cases h : hit hk z <;> simp
  · exact hh

end
end RenewalQEC.Distance
