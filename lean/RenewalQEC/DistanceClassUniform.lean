import RenewalQEC.DistanceClassCharge

/-! # F.2. The uniform bound for the manuscript's equal-prior rule -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
variable {K m n : ℕ} {p : ℝ}

namespace Law
variable (P Q : Law K m p)


theorem average_relative {a : ℝ} (ha : 0 < a) (hp : a ≤ P.a) (hq : a ≤ Q.a) :
    relative P.tab Q.tab (deterministicDecoder (average P.tab Q.tab)) ≤
      P.fee Q / topTerm m p a := by
  have ht := top_pos m P.hp ha
  have h1 := P.floor ha hp
  have h2 := Q.floor ha hq
  have he : average P.tab Q.tab = average Q.tab P.tab := by
    funext y
    rw [average_margin,average_margin,add_comm]
  apply max_le
  · exact (div_le_div_of_nonneg_right ((P.mix_damage Q).trans (P.damage_sum Q))
      (ht.le.trans h1)).trans (div_le_div_of_nonneg_left (P.fee_nn Q) ht h1)
  · rw [he,P.fee_symm Q]
    exact (div_le_div_of_nonneg_right ((Q.mix_damage P).trans (Q.damage_sum P))
      (ht.le.trans h2)).trans (div_le_div_of_nonneg_left (Q.fee_nn P) ht h2)

end Law

def averagePenalty (K m : ℕ) (p : ℝ) :=
  let U := experiment (source K p p) 0 (2*m)
  let V := experiment (source K p (3/4)) 0 (2*m)
  relative U V (deterministicDecoder (average U V))

theorem average_bound (hk : 2 ≤ K) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hp : 0 < p) (hp' : p < 1)
    (ha : 2*p < min (quietMass K p p) (quietMass K p (3/4))) :
    let a := min (quietMass K p p) (quietMass K p (3/4))
    let cost := 2*(2*(m:ℝ)+1)*markedU p*markedRho K p^(2*m)
    0 ≤ idealPenalty K m p ∧ idealPenalty K m p ≤ averagePenalty K m p ∧
    averagePenalty K m p ≤ cost / topTerm m p a ∧
    cost / topTerm m p a ≤ envelope m (markedRho K p/(2*Real.sqrt (p*a))) := by
  let P := finiteLaw hk hd hp hp hp' (ha.trans_le (min_le_left _ _))
  let Q := finiteLaw hk hd hp (by norm_num : (0:ℝ)<3/4) (by norm_num) (ha.trans_le (min_le_right _ _))
  have ht := lt_trans (by positivity : (0:ℝ)<2*p) ha
  have hm := minimax_le P.tab Q.tab (deterministicDecoder (average P.tab Q.tab))
    ((top_pos m hp ht).le.trans (P.floor ht (min_le_left _ _)))
  exact ⟨hm.1,hm.2,P.average_relative Q ht (min_le_left _ _) (min_le_right _ _),
    (uniform_bound hk hd hp hp' ha).2.2⟩

theorem Regime.average_geometric (G : Regime K m p) :
    0 ≤ averagePenalty K m p ∧ averagePenalty K m p ≤ envelope m (9/10) := by
  have hp := G.hp
  have h1 : 2*p < quietMass K p p := by linarith [G.roomA]
  have h := average_bound G.hk G.hd hp (by linarith [G.small])
    (lt_min h1 (h1.trans_le G.orderAB))
  rw [min_eq_left G.orderAB] at h
  exact ⟨h.1.trans h.2.1,h.2.2.1.trans (h.2.2.2.trans
    (envelope_mono m (by unfold markedRho markedU; positivity) G.ratio_bound))⟩

theorem average_uniform (hk : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ p : ℝ, 0 < p → p ≤ 1/((K:ℝ)+17) → |averagePenalty K m p| < ε := by
  filter_upwards [distance_grows K,(envelope_zero (by norm_num : (0:ℝ) ≤ 9/10)
    (by norm_num)).eventually (gt_mem_nhds hε)] with m hd he p hp hs
  have hh := (Regime.average_geometric (K := K) (m := m) (p := p) ⟨hk,hd,hp,hs⟩)
  rw [abs_of_nonneg hh.1]
  exact hh.2.trans_lt he

end
end RenewalQEC.Distance
