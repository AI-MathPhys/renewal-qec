import RenewalQEC.GCheckMax

/-! # G.4. First all-ones row with integer data and certified irrational weights -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Check
noncomputable section
open Real Finset
variable {A B D m S l u x y a b : ℕ} {t : ℝ}
open Lattice
open scoped Classical
variable {V W R Q n : ℕ} {v w q r : ℝ} {b : Bool}

theorem start_ints (hR : 0 < R) (n : ℕ) (b : Bool) :
    ints (unitPoint n (1/(R:ℝ)) b).val = fun _ => n^4 := by
  funext j
  have he : Active (1/(R:ℝ)) b j := .inl (by positivity)
  simp only [ints,unitPoint,if_pos he,Fin.val_last]

def firstPeak (V R Q n : ℕ) (s : Symbol) :=
  peak (Integer.update V R Q (fun _ => n^4) s)

theorem start_step (hn : 0 < n) (hv : Valid (V/1000) (1/Q) (1/R))
    (hw : Valid (W/1000) (1/Q) (1/R)) (hV : V ≤ 1000) (hW : W ≤ 1000) (hR : 0 < R)
    (hQ : 0 < Q) (pow b : Bool) (t : ℝ) :
    (grid hn hv hw pow).graph.step t (fun _ => 1) (startNode n _ b) =
    ∑ s, Surface.weight t (firstPeak V R Q n s / (Integer.den R Q n:ℝ))
      (firstPeak W R Q n (reverse s) / (Integer.den R Q n:ℝ)) := by
  rw [unit_row _ _ _ (grid_mass hn hv hw pow _)]
  refine sum_congr rfl fun s _ => ?_
  change Surface.weight t (decompose hn hv pow (unitPoint n _ b) s).scale
    (decompose hn hw pow (unitPoint n _ (!b)) (reverse s)).scale = _
  rw [noisy_scale hn hv hV hR hQ,noisy_scale hn hw hW hR hQ,start_ints hR,start_ints hR]
  rfl

def down (s : Symbol) : ℕ :=
  if s.2 0 then if s.2 1 then 1805899702048302 else 73291387928779
  else if s.2 1 then 1807703792237045 else 1805899702048302

def startOK (s : Symbol) :=
  let x := firstPeak 30 125 1000 14 s
  let y := firstPeak 30 125 1000 14 (reverse s)
  Nat.ble 1 x && Nat.ble 1 y &&
    tiltOK x y (Integer.den 125 1000 14) 128 (10^16) (down s) (down s+1)

set_option maxHeartbeats 3000000 in
theorem check_all : ∀ s : Symbol, startOK s = true := by
  decide +kernel

theorem symbol_sum (f : Symbol → ℕ) :
    ∑ s, f s = ∑ i : Bool, ∑ j : Bool × Bool, f (i,(finTwoArrowEquiv Bool).symm j) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl (fun i _ => ((finTwoArrowEquiv Bool).symm.sum_comp (fun u => f (i,u))).symm)

theorem first_row (b : Bool) (pow : Bool) :
    Bounds (10^16) 10985589168524856 10985589168524864
      ((grid (show 0 < 14 by decide)
        (show Valid ((30:ℕ)/1000) (1/(1000:ℕ)) (1/(125:ℕ)) by constructor <;> norm_num)
        (show Valid ((30:ℕ)/1000) (1/(1000:ℕ)) (1/(125:ℕ)) by constructor <;> norm_num)
        pow).graph.step (1/2) (fun _ => 1) (startNode 14 _ b)) := by
  rw [start_step (V := 30) (W := 30) (R := 125) (Q := 1000)
    _ _ _ (by decide) (by decide) (by decide) (by decide)]
  have hl : ∑ s, down s = 10985589168524856 := by rw [symbol_sum];decide +kernel
  have hu : ∑ s, (down s+1) = 10985589168524864 := by rw [symbol_sum];decide +kernel
  rw [← hl,← hu,show (1:ℝ)/2=(↑(128:ℕ):ℝ)/256 by norm_num]
  refine Bounds.sum fun s => ?_
  have he := check_all s
  simp only [startOK,Bool.and_eq_true,Nat.ble_eq] at he
  exact power_bounds (by decide) he.1.1 he.1.2 (by decide) he.2

end
end RenewalQEC.Distance.Surface.Line.Grid.Check
