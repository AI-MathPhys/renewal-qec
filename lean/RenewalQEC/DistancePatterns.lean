import RenewalQEC.DistanceIdeal
import RenewalQEC.DistanceEndpoints
import RenewalQEC.DistanceCounts

/-! # F.1. Patterns of single faults on a fixed terminal support -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ}

abbrev Places (m : ℕ) := Fin (2*m+1)
abbrev Pattern (K m : ℕ) := Places m → Site K

def two (R : Finset (Places m)) (u : Mask K) : Pattern K m :=
  fun i => if i ∈ R then (u,true) else (flat K false,false)

def mixed (R : Finset (Places m)) (j : Places m) (u v : Mask K) : Pattern K m :=
  fun i => if i = j then (v,true) else two R u i

open scoped Classical in
def singles (K : ℕ) := Finset.univ.filter (fun u : Mask K =>
  u = flat K false ∨ u = flat K true ∨ interior u)

theorem two_prod (R : Finset (Places m)) (hr : R.card = m+1) (u : Mask K)
    (f : Site K → ℝ) :
    (∏ i, f (two R u i)) = f (u,true) ^ (m+1) * f (flat K false,false) ^ m := by
  have hc : (Finset.univ \ R).card = m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),hr,Finset.card_univ,Fintype.card_fin]
    omega
  rw [← Finset.prod_sdiff (Finset.subset_univ R), mul_comm (∏ i ∈ Finset.univ \ R, _)]
  congr 1
  · calc
      _ = ∏ _i ∈ R, f (u,true) := Finset.prod_congr rfl fun i hi => by simp [two,hi]
      _ = _ := by rw [Finset.prod_const,hr]
  · calc
      _ = ∏ _i ∈ Finset.univ \ R, f (flat K false,false) := Finset.prod_congr rfl
        fun i hi => by simp [two,(Finset.mem_sdiff.mp hi).2]
      _ = _ := by rw [Finset.prod_const,hc]

theorem mixed_prod (R : Finset (Places m)) (hr : R.card = m+1)
    (j : Places m) (hj : j ∈ R) (u v : Mask K) (f : Site K → ℝ) :
    (∏ i, f (mixed R j u v i)) = f (v,true) * f (u,true) ^ m * f (flat K false,false) ^ m := by
  have hc : (Finset.univ \ R).card = m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),hr,Finset.card_univ,Fintype.card_fin]
    omega
  rw [← Finset.prod_sdiff (Finset.subset_univ R), mul_comm (∏ i ∈ Finset.univ \ R, _),← Finset.mul_prod_erase _ _ hj]
  simp only [mixed,↓reduceIte]
  congr 1
  · congr 1
    calc
      _ = ∏ _i ∈ R.erase j, f (u,true) := Finset.prod_congr rfl fun i hi => by
        obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hi
        simp [two,h1,h2]
      _ = _ := by rw [Finset.prod_const,Finset.card_erase_of_mem hj,hr,Nat.add_sub_cancel]
  · calc
      _ = ∏ _i ∈ Finset.univ \ R, f (flat K false,false) := Finset.prod_congr rfl fun i hi => by
        have h := (Finset.mem_sdiff.mp hi).2
        have hn : i ≠ j := by rintro rfl; exact h hj
        simp [two,h,hn]
      _ = _ := by rw [Finset.prod_const,hc]

def move (u : Mask K) (b : Bool) (z : Site K) : Site K :=
  (mx u z.1, b ^^ z.2)

theorem moved_score (P : Site K → ℝ) (x : Fin (n+1) → Site K) (b : Bool) :
    experiment P 0 n (clean x) (b ^^ label x) =
      ∑ u : Mask K, ∏ i, P (move u b (x i)) := by
  rw [ideal_score]
  refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun i _ => ?_
  cases b <;> simp [move,terminal_flip,terminal_recover]

theorem sum_flats (hk : 0 < K) (f : Mask K → ℝ)
    (h : ∀ u, u ≠ flat K false → u ≠ flat K true → f u = 0) :
    ∑ u, f u = f (flat K false) + f (flat K true) := by
  rw [← Finset.sum_pair (flat_ne hk).symm]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  exact h _ hi.1 hi.2

theorem flat_mx (b d : Bool) : mx (flat K b) (flat K d) = flat K (b ^^ d) := rfl

theorem flat_bad (u : Mask K) (b : Bool) (h : u ≠ flat K false) (g : u ≠ flat K true)
    (a c e p : ℝ) : site K a c e p (mx u (flat K b),false) = 0 := by
  have hf (v : Bool) (he : mx u (flat K b) = flat K v) : False := by
    have : u = flat K (v ^^ b) := by
      funext i; have hi := congrFun he i
      change (u i ^^ b) = v at hi
      change u i = (v ^^ b)
      rw [← hi]; simp
    cases hv : v ^^ b <;> rw [hv] at this
    · exact h this
    · exact g this
  simp [site,show mx u (flat K b) ≠ flat K false from hf false,
    show mx u (flat K b) ≠ flat K true from hf true]

theorem mixed_scores (hk : 0 < K) (hm : 0 < m)
    (R : Finset (Places m)) (hr : R.card = m+1)
    (j : Places m) (hj : j ∈ R) (t : Bool) (a b c p : ℝ) :
    let x := mixed R j (flat K t) (flat K (!t))
    let W := experiment (site K a b c p) 0 (2*m) (clean x)
    W (label x) = b^(m+1)*(a^m+c^m) ∧
    W (!label x) = b^m*(a*c^m + a^m*c) := by
  let x := mixed R j (flat K t) (flat K (!t))
  let P := site K a b c p
  let F (d : Bool) (u : Mask K) :=
    P (move u d (flat K (!t),true)) * P (move u d (flat K t,true))^m *
      P (move u d (flat K false,false))^m
  have he (d : Bool) : experiment P 0 (2*m) (clean x) (d ^^ label x) =
      F d (flat K false) + F d (flat K true) := by
    rw [moved_score]
    refine Eq.trans (b := ∑ u, F d u) (Finset.sum_congr rfl fun u _ =>
      mixed_prod R hr j hj _ _ (fun z => P (move u d z))) ?_
    apply sum_flats hk
    intro u h g
    cases d
    · simp only [F,move,P,Bool.false_xor,flat_bad u false h g,zero_pow hm.ne',mul_zero]
    · simp only [F,move,P,Bool.true_xor,Bool.not_true,flat_bad u t h g,zero_pow hm.ne',mul_zero,zero_mul]
  have h0 := he false
  have h1 := he true
  simp only [Bool.false_xor,Bool.true_xor] at h0 h1
  change experiment P 0 (2*m) (clean x) (label x) = _ ∧
    experiment P 0 (2*m) (clean x) (!label x) = _
  rw [h0,h1]
  cases t <;> constructor <;> simp [F,P,move,flat_mx,site,single,flat_ne hk,pow_succ] <;> ring

theorem penalty_equivalent {k : ℝ} (hk : 1 < k) :
    Tendsto (fun r : ℕ => penalty k r / (4*r*(1/4:ℝ)^r/(k-1))) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have g := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have f := ((g.const_mul 2).add (h.const_mul (2*k+4))).const_add (k-1)
  have h0 : 0 < k-1 := by linarith
  have ht := (tendsto_const_nhds (x := k-1)).div f (by linarith)
  simp only [pow_one,mul_zero,add_zero,div_self h0.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hk' : 0 < k := by linarith
  simp only [Pi.div_apply,penalty,one_div,inv_pow]
  field_simp
  ring


end
end RenewalQEC.Distance
