import RenewalQEC.GCellWeights

/-! # G.4. Two independent interpolation axes on each side of the comparison -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
noncomputable section
open Real Finset
variable {a b c d e f x y z u v w : ℝ}


structure Axis where
  l : ℝ
  r : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  ok : Between l r x y z

def Axis.wt (a : Axis) := fraction a.l a.r
def Axis.pt (a : Axis) := endpt a.x a.y

abbrev Bits := Bool × Bool
abbrev Corners := Bits × Bits
abbrev Chart := Bool → Axis

def coeff (P : Chart) (i : Bits) := (P false).wt i.1*(P true).wt i.2

theorem coeff_nn (P : Chart) (i : Bits) : 0 ≤ coeff P i :=
  mul_nonneg ((P false).ok.nn _) ((P true).ok.nn _)

theorem coeff_sum (P : Chart) : ∑ i, coeff P i = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [coeff,Axis.wt,← mul_sum,(P true).ok.unit,mul_one,(P false).ok.unit]

inductive Coordinate (P : Chart) : (Bits → ℝ) → ℝ → Prop
  | fixed (u : ℝ) : Coordinate P (fun _ => u) u
  | first : Coordinate P (fun i => (P false).pt i.1) (P false).z
  | second : Coordinate P (fun i => (P true).pt i.2) (P true).z

theorem barycenter {P : Chart} {f : Bits → ℝ} (h : Coordinate P f x) :
    ∑ i, coeff P i*f i = x := by
  cases h with
  | fixed => rw [← sum_mul,coeff_sum,one_mul]
  | first =>
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ (P false).ok.mean
    refine sum_congr rfl fun j _ => ?_
    simp only [coeff,Axis.wt,Axis.pt,← sum_mul,← mul_sum,(P true).ok.unit,mul_one]
  | second =>
    rw [Fintype.sum_prod_type,sum_comm]
    refine Eq.trans ?_ (P true).ok.mean
    refine sum_congr rfl fun j _ => ?_
    simp only [coeff,Axis.wt,Axis.pt,← sum_mul,(P false).ok.unit,one_mul]

def joint (P Q : Chart) (j : Corners) := coeff P j.1*coeff Q j.2

theorem joint_mean {P Q : Chart} {f g : Bits → ℝ}
    (h : Coordinate P f x) (k : Coordinate Q g y) :
    ∑ j, joint P Q j*(f j.1*g j.2) = x*y := by
  rw [Fintype.sum_prod_type,← barycenter h,← barycenter k,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by unfold joint; ring

end
end RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
