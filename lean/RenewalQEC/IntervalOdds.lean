import RenewalQEC.IntervalMoving
import RenewalQEC.IntervalOracle

/-! # Finite differences of the actual renewal log odds -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Filter Topology
variable {K m : ℕ} {p v w : ℝ}

def first (K : ℕ) (p v : ℝ) := log (quietMass K p v) - log (p*(1-v))
def last (p v : ℝ) := log (p*v) - log (p*(1-v))

theorem Model.sign (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) (cutoff K p)) :
    0 < first K p v ∧ last p v < 0 := by
  have hp := G.hp
  have hl := hv.1
  have ht := hv.2.trans G.cutoff_range.2
  have hb := mul_pos hp (show 0 < 1-v by linarith)
  exact ⟨sub_pos.mpr (log_lt_log hb (by nlinarith [G.quiet hl.le])),
    sub_neg.mpr (log_lt_log (mul_pos hp hl) (by nlinarith))⟩

theorem Model.odds_growth (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (h : v ≤ w) :
    first K p v ≤ first K p w ∧ last p v + (w-v) ≤ last p w := by
  have hp := G.hp
  have ha : 0 < quietMass K p v := by linarith [G.quiet hv.1.le]
  have h1 := log_le_log ha (show quietMass K p v ≤ quietMass K p w by
    unfold quietMass; nlinarith)
  have hb := log_le_log (mul_pos hp (sub_pos.mpr hw.2))
    (show p*(1-w) ≤ p*(1-v) by nlinarith)
  have hc : w-v ≤ log (p*w)-log (p*v) := by
    have hu := log_le_sub_one_of_pos (div_pos hv.1 hw.1)
    rw [log_div hv.1.ne' hw.1.ne'] at hu
    rw [log_mul hp.ne' hw.1.ne',log_mul hp.ne' hv.1.ne']
    have hm : v/w ≤ 1-(w-v) := (div_le_iff₀ hw.1).mpr (by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hw.2.le)])
    linarith
  unfold first last
  constructor <;> linarith

theorem Model.normalizer (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hv : v ∈ Set.Ioo (0:ℝ) 1) (he : inner K p v < outer K p v) :
    √((2:ℝ)*m+2)*bayesRisk (G.law hd hv).tab ≤
      (32+5*(K:ℝ))*(G.law hd hv).aff^(2*m+1) := by
  refine (G.law hd hv).oracle_cap ?_ he.le
  change 16*p ≤ quietMass K p v
  unfold quietMass
  nlinarith [G.room,G.hp,hv.1]

theorem large_distance (r : ℝ) : ∀ᶠ m : ℕ in atTop, r ≤ √((2:ℝ)*m+1) := by
  have ht : Tendsto (fun m : ℕ => √((2:ℝ)*m+1)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ))
      (fun m => by dsimp; linarith [Nat.cast_nonneg (α := ℝ) m]) tendsto_natCast_atTop_atTop)
  exact ht.eventually (eventually_ge_atTop r)

end
end RenewalQEC.Distance.Interval
