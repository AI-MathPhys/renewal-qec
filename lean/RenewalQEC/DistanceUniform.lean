import RenewalQEC.DistanceEnvelope

/-! # F.2. Uniform convergence over the whole small-rate interval -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


def finiteLaw (hk : 2 ≤ K) (hd : (K:ℝ)+1 < 2^(2*m+1)) (hp : 0 < p)
    {v : ℝ} (hv : 0 < v) (hv' : v < 1) (ha : 2*p < quietMass K p v) : Law K m p where
  a := quietMass K p v
  b := p*(1-v)
  c := p*v
  hk := hk
  hd := (mul_lt_mul_of_pos_right hd (pow_pos hp (2*m+1))).trans (by
    rw [← mul_pow]; exact pow_lt_pow_left₀ ha (by positivity) (by omega))
  hp := hp
  ha := ha
  hb := mul_pos hp (by linarith)
  hb' := by nlinarith
  hc := mul_pos hp hv
  hc' := by nlinarith

def markedU (p : ℝ) := Real.sqrt (p*p*(p*(1-3/4))) + Real.sqrt (p*(1-p)*(p*(3/4)))
def markedRho (K : ℕ) (p : ℝ) :=
  Real.sqrt (quietMass K p p*(p*(1-3/4))) + Real.sqrt (p*(1-p)*quietMass K p (3/4)) + markedU p

theorem uniform_bound (hk : 2 ≤ K) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hp : 0 < p) (hp' : p < 1)
    (ha : 2*p < min (quietMass K p p) (quietMass K p (3/4))) :
    let a := min (quietMass K p p) (quietMass K p (3/4))
    let cost := 2*(2*(m:ℝ)+1)*markedU p*markedRho K p^(2*m)
    0 ≤ idealPenalty K m p ∧ idealPenalty K m p ≤ cost / topTerm m p a ∧
    cost / topTerm m p a ≤ envelope m (markedRho K p/(2*Real.sqrt (p*a))) := by
  let P := finiteLaw hk hd hp hp hp' (ha.trans_le (min_le_left _ _))
  let Q := finiteLaw hk hd hp (by norm_num : (0:ℝ)<3/4) (by norm_num) (ha.trans_le (min_le_right _ _))
  exact P.uniform_ideal Q (lt_trans (by positivity : (0:ℝ)<2*p) ha) (min_le_left _ _) (min_le_right _ _)
    (by change p*(1-p)+p*p = p; ring) (by change p*(1-3/4)+p*(3/4) = p; ring)

structure Regime (K m : ℕ) (p : ℝ) : Prop where
  hk : 2 ≤ K
  hd : (K:ℝ)+1 < 2^(2*m+1)
  hp : 0 < p
  hs : p ≤ 1/((K:ℝ)+17)

theorem distance_grows (K : ℕ) : ∀ᶠ m : ℕ in atTop, (K:ℝ)+1 < 2^(2*m+1) := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_gt_atTop ((K:ℝ)+1))] with m hm
  exact lt_of_lt_of_le hm (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : m ≤ 2*m+1))

theorem joint_regime (hk : 2 ≤ K) {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] 0)) :
    ∀ᶠ m in atTop, Regime K m (p m) := by
  filter_upwards [distance_grows K,hp.eventually self_mem_nhdsWithin,
    (hp.mono_right nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by positivity : (0:ℝ) < 1/((K:ℝ)+17)))] with m hd h1 h2
  exact ⟨hk,hd,h1,le_of_lt h2⟩

namespace Regime
variable (G : Regime K m p)
include G

theorem room : 17*p ≤ 1-K*p := by
  have h := (le_div_iff₀ (by positivity : 0 < (K:ℝ)+17)).mp G.hs
  nlinarith

theorem small : p < 3/4 := by
  have h := G.hp
  linarith [G.room,show 0 ≤ (K:ℝ)*p by positivity]

theorem roomA : 16*p ≤ quietMass K p p := by unfold quietMass; nlinarith [G.room,sq_nonneg p]

theorem orderAB : quietMass K p p ≤ quietMass K p (3/4) := by
  unfold quietMass; nlinarith [G.small,G.hp]

theorem ratio_bound :
    markedRho K p / (2*Real.sqrt (p*quietMass K p p)) ≤ 9/10 := by
  have hp := G.hp
  have ha := G.roomA
  have h1 : 2*p < quietMass K p p := by linarith
  have h2 : 2*p < quietMass K p (3/4) := h1.trans_le G.orderAB
  have hp' : p < 1 := by linarith [G.small]
  let P := finiteLaw G.hk G.hd hp hp hp' h1
  let Q := finiteLaw G.hk G.hd hp (by norm_num : (0:ℝ)<3/4) (by norm_num) h2
  have hu : markedU p ≤ p := P.u_le Q (by change p*(1-p)+p*p = p; ring)
    (by change p*(1-3/4)+p*(3/4) = p; ring)
  have hv : 0 < p*quietMass K p p := mul_pos hp (by linarith)
  have hr := Real.sqrt_pos.mpr hv
  have he := Real.sq_sqrt hv.le
  have hb : quietMass K p (3/4) ≤ (67/64)*quietMass K p p := by
    have hy : quietMass K p (3/4) ≤ quietMass K p p + (3/4)*p := by unfold quietMass; nlinarith
    linarith
  have hra : p ≤ Real.sqrt (p*quietMass K p p)/4 := by
    nlinarith [mul_le_mul_of_nonneg_left ha hp.le]
  have hrb : Real.sqrt (quietMass K p p*(p*(1-3/4))) ≤ Real.sqrt (p*quietMass K p p)/2 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have hrc : Real.sqrt (p*(1-p)*quietMass K p (3/4)) ≤ 21/20*Real.sqrt (p*quietMass K p p) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hw := mul_le_mul_of_nonneg_right (show p*(1-p) ≤ p by nlinarith)
      (show 0 ≤ quietMass K p (3/4) by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hb hp.le]
  rw [div_le_iff₀ (by positivity)]
  unfold markedRho
  linarith

theorem geometric :
    0 ≤ idealPenalty K m p ∧ idealPenalty K m p ≤ envelope m (9/10) := by
  have hp := G.hp
  have h1 : 2*p < quietMass K p p := by linarith [G.roomA]
  have h := uniform_bound G.hk G.hd hp (by linarith [G.small])
    (lt_min h1 (h1.trans_le G.orderAB))
  rw [min_eq_left G.orderAB] at h
  exact ⟨h.1,h.2.1.trans (h.2.2.trans (envelope_mono m
    (by unfold markedRho markedU; positivity) G.ratio_bound))⟩

end Regime

theorem uniform_convergence (hk : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ p : ℝ, 0 < p → p ≤ 1/((K:ℝ)+17) → |idealPenalty K m p| < ε := by
  filter_upwards [distance_grows K,(envelope_zero (by norm_num : (0:ℝ) ≤ 9/10)
    (by norm_num)).eventually (gt_mem_nhds hε)] with m hd he p hp hs
  have hh := (Regime.geometric (K := K) (m := m) (p := p) ⟨hk,hd,hp,hs⟩)
  rw [abs_of_nonneg hh.1]
  exact hh.2.trans_lt he

theorem joint_penalty (hk : 2 ≤ K) {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] 0)) :
    Tendsto (fun m => idealPenalty K m (p m)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (envelope_zero (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num))
    ((joint_regime hk hp).mono fun _ h => h.geometric.1)
    ((joint_regime hk hp).mono fun _ h => h.geometric.2)

end
end RenewalQEC.Distance
