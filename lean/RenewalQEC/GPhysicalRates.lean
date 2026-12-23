import RenewalQEC.GPhysicalP3
import RenewalQEC.GPositive
import RenewalQEC.GCorrection

/-! # G.5. Three individual log corrections and the growth of excess -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
variable {p v w q r : ℝ}

def affinity (m : ℕ) (p v q r : ℝ) := H m p v v q r (1/2)
def halfCross (m : ℕ) (p v w q r : ℝ) :=
  weighted m p v w q r (log (affinity m p v q r)) (log (affinity m p w q r))
def singleCost (m : ℕ) (p v q r : ℝ) := log (affinity m p v q r/(2*optimal m p v q r))
def crossCost (m : ℕ) (p v w q r : ℝ) := log (Z m p v w q r/halfCross m p v w q r)

theorem affinity_pos (h : Params p v q r) (m : ℕ) : 0 < affinity m p v q r :=
  H_pos h h.recur (by constructor <;> norm_num) m

theorem single_small (h : Params p v q r) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    Tendsto (fun m => singleCost m p v q r/(side m:ℝ)) atTop (𝓝 0) := by
  have ht : (1/2:ℝ) ∈ rangeT := by constructor <;> norm_num
  refine sublinear_ratio (X := fun m => affinity m p v q r) (Y := fun m => 2*optimal m p v q r)
    (affinity_pos h) (fun m => mul_pos (by norm_num) (optimal_pos h hq m))
    (physical_P4 h h.recur hq hh hr ht) ?_
  have hl := ((tendsto_const_nhds (x := log 2)).div_atTop side_large).add
    (oracle_limit h hq hh hr)
  rw [zero_add] at hl
  exact hl.congr (fun m => by rw [log_mul (by norm_num) (optimal_pos h hq m).ne',add_div])

theorem cross_small (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    Tendsto (fun m => crossCost m p v w q r/(side m:ℝ)) atTop (𝓝 0) := by
  have ht : (1/2:ℝ) ∈ rangeT := by constructor <;> norm_num
  obtain ⟨hz,hu⟩ := Z_limit h hw hq hh hr
  refine sublinear_ratio (X := fun m => Z m p v w q r) (Y := fun m => halfCross m p v w q r)
    hz (fun m => weighted_pos h hw m _ _) hu ?_
  exact physical_P3 (B := fun m => log (affinity m p v q r))
    (C := fun m => log (affinity m p w q r)) h hw hq hh hr
    (physical_P4 h h.recur hq hh hr ht) (physical_P4 {h with recur := hw} hw hq hh hr ht)

theorem positive_rate (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1)
    (hg : 0 < gamma p v w q r) :
    (∀ᶠ m in atTop, 1 < excess m p v w q r) ∧
    Tendsto (fun m => log (excess m p v w q r)/(side m:ℝ)) atTop (𝓝 (gamma p v w q r)) ∧
    Tendsto (fun m => excess m p v w q r ^ (side m:ℝ)⁻¹) atTop (𝓝 (exp (gamma p v w q r))) := by
  have he := physical_excess h hw hq hh hr
  rw [max_eq_right hg.le] at he
  exact growing (fun m => (physical_sandwich h hw hq m).2.1) hg he

end
end RenewalQEC.Distance.Surface.Square
