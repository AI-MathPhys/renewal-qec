import RenewalQEC.DistanceRateBounds

/-! # F.3. Exact risk identities in a neighborhood independent of distance -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}


def trueOracle (K m : ℕ) (p : ℝ) := oracle (source K p (3/4)) 0 (2*m)
def matchedRisk (K m : ℕ) (p : ℝ) :=
  deploy (source K p (3/4)) (markov K (1-K*p) p) 0 (2*m)
def riskRatio (K m : ℕ) (p : ℝ) := matchedRisk K m p / trueOracle K m p
def commonPart (K m : ℕ) (p : ℝ) :=
  ((K:ℝ)-1) * (majSum m p (1-K*p-p/4) + minority m p (3*p/4))
def residual (K m : ℕ) (p : ℝ) := trueOracle K m p - commonPart K m p

structure Low (K : ℕ) (p : ℝ) : Prop where
  hk : 2 ≤ K
  hp : 0 < p
  hs : p < 1/(2*(K:ℝ)+18)

theorem near_low (hk : 2 ≤ K) : ∀ᶠ p in 𝓝[>] (0:ℝ), Low K p := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(2*(K:ℝ)+18)))] with p hp hs
  exact ⟨hk,hp,hs⟩

namespace Low
variable (G : Low K p)
include G

theorem space : 17*p ≤ 1-K*p ∧ ((K:ℝ)+1)*p < 1-K*p-p := by
  have he := (lt_div_iff₀ (by positivity : 0 < 2*(K:ℝ)+18)).mp G.hs
  have hp := G.hp
  constructor <;> nlinarith [show 0 ≤ (K:ℝ)*p by positivity]

theorem positive : 0 < 1-K*p-p/4 ∧ 0 < 1-K*p := by
  constructor <;> linarith [G.hp,G.space.1]

def make (G : Low K p) (m : ℕ) {v : ℝ} (hv : 0 < v) (hv' : v < 1) : Law K m p where
  a := quietMass K p v
  b := p*(1-v)
  c := p*v
  hk := G.hk
  hp := G.hp
  ha := by unfold quietMass; nlinarith [G.space.1,G.hp]
  hb := mul_pos G.hp (by linarith)
  hb' := by nlinarith [G.hp]
  hc := mul_pos G.hp hv
  hc' := by nlinarith [G.hp]
  hd := by
    have ha : ((K:ℝ)+1)*p < quietMass K p v := by
      unfold quietMass; nlinarith [G.space.2,G.hp]
    have hb : p ≤ quietMass K p v := by unfold quietMass; nlinarith [G.space.1,G.hp]
    rw [pow_succ,pow_succ,mul_comm (p^(2*m)),← mul_assoc,mul_comm (quietMass K p v ^ _)]
    exact (mul_lt_mul_of_pos_right ha (pow_pos G.hp _)).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ G.hp.le hb _) (G.hp.le.trans hb))

def truth (G : Low K p) (m : ℕ) :=
  G.make m (by norm_num : (0:ℝ)<3/4) (by norm_num)

theorem identities (m : ℕ) :
    matchedRisk K m p = 2*(majSum m p (1-K*p) - bothLoss m (1-K*p) p) + commonPart K m p ∧
    0 ≤ residual K m p ∧ residual K m p ≤ oracleCost m * topTerm m p (1-K*p-p/4) := by
  have hp := G.hp
  have h0 := G.positive.2
  have hh : p < 1-K*p := by linarith [G.space.1]
  let P := G.truth m
  let Q := G.make m (div_pos hp (add_pos h0 hp)) ((div_lt_one (by positivity)).mpr (by linarith))
  have ha : P.a = 1-K*p-p/4 := by change quietMass K p (3/4) = _; unfold quietMass; ring
  have hb : P.b = p/4 := by change p*(1-3/4) = p/4; ring
  have hc : P.c = 3*p/4 := by change p*(3/4) = 3*p/4; ring
  have hi : P.inside = commonPart K m p := by rw [Law.inside,ha,hc,commonPart]
  constructor
  · change risk P.tab (deterministicDecoder Q.opt) = _
    rw [P.split_risk Q,hi,endpoint_risk P Q hh rfl rfl]
  · have he : residual K m p = P.boundaryLoss P.opt := by
      change bayesRisk P.tab - commonPart K m p = _
      rw [P.split_bayes,hi,add_sub_cancel_right]
    rw [he,← ha]
    exact P.boundary_small (by linarith [G.space.1]) hb (by linarith)

end Low

end
end RenewalQEC.Distance
