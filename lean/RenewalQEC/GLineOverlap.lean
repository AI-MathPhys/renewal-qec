import RenewalQEC.GLineLimit
import RenewalQEC.GLineRecord

/-! # G.4. Removing a dummy observation in testing and passing to the exact line limit -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

def test (n : ℕ) (v w q r B C : ℝ) :=
  ∑ z : Word n, min (exp (-B)*F v q r z) (exp (-C)*F w q r (flip z))

theorem test_joint (v w q r B C : ℝ) (n : ℕ) :
    test (n+1) v w q r B C = ∑ z : Record n,
      min (exp (-B)*joint v q r z) (exp (-C)*joint w q r (opposite z)) := by
  unfold test
  rw [← (augment n).sum_comp (fun z => min (exp (-B)*F v q r z)
    (exp (-C)*F w q r (flip z))),
    ← erase_mask (fun z => min (exp (-B)*joint v q r z) (exp (-C)*joint w q r (opposite z)))]
  refine sum_congr rfl ?_
  rintro ⟨a,z⟩ _
  rw [augment_flip,F_augment,F_augment,mul_left_comm (exp (-B)),mul_left_comm (exp (-C)),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/4)]

theorem joint_limit (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT) :
    Tendsto (fun n : ℕ =>
      (∑ z : Record n, (joint v q r z)^t*(joint w q r (opposite z))^(1-t)) ^
        ((↑(n+1:ℕ):ℝ)⁻¹)) atTop (𝓝 (L v w q r t)) := by
  refine ((line_limit hv hw ht).comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
  simp only [Function.comp_apply,H_joint hv hw ht]

theorem H_swap (n : ℕ) (v w q r t : ℝ) :
    H n v w q r t = H n w v q r (1-t) := by
  unfold H
  rw [← Equiv.sum_comp (flip_twice (n := n)).toPerm
    (fun z => (F w q r z)^(1-t)*(F v q r (flip z))^(1-(1-t)))]
  refine sum_congr rfl fun z _ => ?_
  change _ = (F w q r (flip z))^(1-t)*(F v q r (flip (flip z)))^(1-(1-t))
  rw [flip_twice z,sub_sub_cancel,mul_comm]

theorem slope_swap (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT) :
    slope v w q r t = slope w v q r (1-t) := by
  have he : 1-t ∈ rangeT := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact tendsto_nhds_unique (slope_limit hv hw ht).1
    ((slope_limit hw hv he).1.congr (fun n => by rw [H_swap n v w q r t]))

end
end RenewalQEC.Distance.Surface.Line
