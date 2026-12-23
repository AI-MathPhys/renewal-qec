import RenewalQEC.GCorner

/-! # G.4. Lifting independent coordinate checks to the mesh moment identities -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
noncomputable section
open Real Finset
variable {a b c d e f x y z u v w : ℝ}

variable {I : Type} {q r : ℝ}

def coord (powered : Bool) (x : ℝ) := if powered then √x else x

structure Cell (M : Mesh I Corners) (v w q r : ℝ) (powered : Bool) (i : I) (s : Symbol) where
  P : Chart
  Q : Chart
  weights : ∀ j, M.d i s j = joint P Q j
  X : Mask 2 → Bits → ℝ
  Y : Mask 2 → Bits → ℝ
  lx : ∀ h, Coordinate P (X h)
    (coord powered (forward v q r s (M.x i) h / M.A i s))
  ly : ∀ k, Coordinate Q (Y k)
    (coord powered (forward w q r (reverse s) (M.y i) k / M.B i s))
  nx : ∀ j, M.d i s j ≠ 0 → ∀ h, coord powered (M.x (M.dest i s j) h) = X h j.1
  ny : ∀ j, M.d i s j ≠ 0 → ∀ k, coord powered (M.y (M.dest i s j) k) = Y k j.2

variable {M : Mesh I Corners}

theorem ordinary_mesh (cells : ∀ i s, Cell M v w q r false i s) : M.Ordinary v w q r := by
  constructor
  · intro i s h
    let T := cells i s
    have hh := joint_mean (T.lx h) (Coordinate.fixed (P := T.Q) 1)
    simp only [coord,Bool.false_eq_true,if_false,mul_one] at hh
    rw [mul_comm,← div_eq_iff (M.posA i s).ne']
    rw [← hh]
    refine sum_congr rfl fun j _ => ?_
    rw [← T.weights]
    by_cases hz : M.d i s j = 0
    · simp [hz]
    exact congrArg (_ * ·) (T.nx j hz h).symm
  · intro i s h
    let T := cells i s
    have hh := joint_mean (Coordinate.fixed (P := T.P) 1) (T.ly h)
    simp only [coord,Bool.false_eq_true,if_false,one_mul] at hh
    rw [mul_comm,← div_eq_iff (M.posB i s).ne',← hh]
    refine sum_congr rfl fun j _ => ?_
    rw [← T.weights]
    by_cases hz : M.d i s j = 0
    · simp [hz]
    exact congrArg (_ * ·) (T.ny j hz h).symm

theorem powered_mesh (hv : Valid v q r) (hw : Valid w q r)
    (cells : ∀ i s, Cell M v w q r true i s) : M.Powered v w q r := by
  intro i s h k
  let T := cells i s
  have hh := joint_mean (T.lx h) (T.ly k)
  have hx := forward_nn hv s (M.left i) h
  have hy := forward_nn hw (reverse s) (M.right i) k
  simp only [coord,if_true,sqrt_div hx,sqrt_div hy,div_mul_div_comm] at hh
  have hp := mul_pos (sqrt_pos.mpr (M.posA i s)) (sqrt_pos.mpr (M.posB i s))
  rw [(div_eq_iff hp.ne').mp hh.symm,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← T.weights]
  by_cases hz : M.d i s j = 0
  · simp [hz]
  have he : Surface.weight (1/2) (M.A i s) (M.B i s) = √(M.A i s)*√(M.B i s) := by
    rw [Surface.weight,show (1:ℝ)-1/2=1/2 by norm_num,← sqrt_eq_rpow,← sqrt_eq_rpow]
  rw [he,show √(M.x (M.dest i s j) h) = _ from T.nx j hz h,
    show √(M.y (M.dest i s j) k) = _ from T.ny j hz k]
  ring

end
end RenewalQEC.Distance.Surface.Line.Grid.Arithmetic
