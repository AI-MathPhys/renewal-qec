import RenewalQEC.GCheckMarginal

/-! # G.4. Nonconstant-vector check on the first physical row in both orientations -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Check
noncomputable section
open Real Finset
variable {A B D m S l u x y a b : ℕ} {t : ℝ}
open Lattice
open scoped Classical
variable {V W R Q n : ℕ} {v w q r : ℝ} {b : Bool}

theorem first_weight (pow b : Bool) (s : Symbol) :
    Bounds (10^16) (down s) (down s+1)
      (Surface.weight (1/2) ((demo pow).A (startNode 14 _ b) s)
        ((demo pow).B (startNode 14 _ b) s)) := by
  have he := check_all s
  simp only [startOK,Bool.and_eq_true,Nat.ble_eq] at he
  have hn : 0 < 14 := by decide
  let p := unitPoint 14 (1/(125:ℕ))
  change Bounds _ _ _ (Surface.weight (1/2) (decompose hn valid_sample pow (p b) s).scale
    (decompose hn valid_sample pow (p (!b)) (reverse s)).scale)
  unfold p
  rw [noisy_scale (V := 30) (R := 125) (Q := 1000) hn valid_sample
    (by decide) (by decide) (by decide),
    noisy_scale (V := 30) (R := 125) (Q := 1000) hn valid_sample
    (by decide) (by decide) (by decide),
    start_ints (by decide : 0 < 125),start_ints (by decide : 0 < 125),
    show (1:ℝ)/2=(↑(128:ℕ):ℝ)/256 by norm_num]
  exact power_bounds (by decide) he.1.1 he.1.2 (by decide) he.2

theorem row_test (pow b : Bool) :
    Bounds (10^16*10^16)
      (∑ s, marg pow s * down s)
      (∑ s, (marg pow s+1)*(down s+1))
      ((demo pow).graph.step (1/2) (indexVec 2) (startNode 14 _ b)) := by
  rw [Mesh.action]
  refine Bounds.sum fun s => ?_
  have hh := (marginal_bound pow b s).mul (first_weight pow b s)
  refine Eq.mp (congrArg (Bounds _ _ _) ?_) hh
  rw [sum_mul]
  exact sum_congr rfl fun j _ => mul_right_comm _ _ _

theorem ordinary_demo (b : Bool) :
    Bounds (10^32) 746849550106318930474381983507152 746849550106319626451941952163018
      ((demo false).graph.step (1/2) (indexVec 2) (startNode 14 _ b)) := by
  have hh := row_test false b
  rw [symbol_sum,symbol_sum] at hh
  exact hh

theorem powered_demo (b : Bool) :
    Bounds (10^32) 755822504322708219486583017359968 755822504322708920684458254691660
      ((demo true).graph.step (1/2) (indexVec 2) (startNode 14 _ b)) := by
  have hh := row_test true b
  rw [symbol_sum,symbol_sum] at hh
  exact hh

end
end RenewalQEC.Distance.Surface.Line.Grid.Check
