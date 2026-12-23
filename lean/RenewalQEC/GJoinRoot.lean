import RenewalQEC.GJoinEdge
import Mathlib.Algebra.Ring.BooleanRing

/-! # G.5. Sharp two-sided affinity comparison, conditional on both pieces -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


theorem ends_nn (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (z : PairH n k) (y : Mask 2) :
    0 ≤ ends q z y := by
  unfold ends edge
  exact prod_nonneg fun _ _ => bern_nn hq _

theorem join_lower (hv : Valid v q r) (hw : Valid w q r)
    (a c : Word (n+1)) (b d : Record k) :
    bridge q*√((F v q r a*joint v q r b)*(F w q r c*joint w q r d)) ≤
      ∑ y, √(F v q r (segment a b y)*F w q r (segment c d y)) := by
  have h (x y : PairH n k) : bridge q ≤ ∑ i, √(ends q x i*ends q y i) :=
    edge_lower hv.early _ _ _ _
  have ha : 0 < ∑ z, pieces v q r a b z := by
    rw [pieces_total]; exact mul_pos (F_pos hv _) (joint_pos hv _)
  have hb : 0 < ∑ z, pieces w q r c d z := by
    rw [pieces_total]; exact mul_pos (F_pos hw _) (joint_pos hw _)
  simpa only [pieces_total,← disintegrate] using mix_lower
    (pieces_nn hv a b) (pieces_nn hw c d) (ends_nn hv.early) (ends_nn hv.early) ha hb h

theorem join_total (v q r : ℝ) (a : Word (n+1)) (b : Record k) :
    ∑ y, F v q r (segment a b y) = F v q r a*joint v q r b := by
  simp only [disintegrate]
  rw [sum_comm]
  simp only [← mul_sum,ends,edge_one,mul_one,pieces_total]

theorem join_upper (hv : Valid v q r) (hw : Valid w q r)
    (a c : Word (n+1)) (b d : Record k) (s : Mask 2) :
    (∑ y, √(F v q r (segment a b y)*F w q r (segment c d (y-s)))) ≤
      √((F v q r a*joint v q r b)*(F w q r c*joint w q r d)) := by
  have hh := cs_root (fun y => (F_pos hv (segment a b y)).le)
    (fun y => (F_pos hw (segment c d (y-s))).le)
  have he : ∑ y, F w q r (segment c d (y-s)) = ∑ y, F w q r (segment c d y) :=
    Equiv.sum_comp (Equiv.subRight s) (fun y => F w q r (segment c d y))
  rw [he,join_total,join_total] at hh
  exact hh

theorem root_factor (hv : Valid v q r) (hw : Valid w q r)
    (a c : Word (n+1)) (b d : Record k) :
    √((F v q r a*joint v q r b)*(F w q r c*joint w q r d)) =
      √(F v q r a*F w q r c)*√(joint v q r b*joint w q r d) := by
  rw [mul_mul_mul_comm,sqrt_mul (mul_pos (F_pos hv _) (F_pos hw _)).le]

end
end RenewalQEC.Distance.Surface.Line
