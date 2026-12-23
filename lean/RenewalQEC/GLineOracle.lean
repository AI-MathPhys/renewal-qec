import RenewalQEC.GLineDecision
import RenewalQEC.GLineShift

/-! # G.4. The oracle exponent and the actual normalized cross-law overlap -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

def d (n : ℕ) := (↑(n+1:ℕ):ℝ)
def gamma (v w q r : ℝ) := rate v w q r (slope v v q r (1/2)) (slope w w q r (1/2))
def B (v w q r : ℝ) := exp (gamma v w q r)

theorem d_pos (n : ℕ) : 0 < d n := by unfold d; positivity

theorem d_large : Tendsto d atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

theorem self_rate (hv : Valid v q r) : rate v v q r 0 0 = slope v v q r (1/2) := by
  have he : normalized (slope v v q r) 0 0 = slope v v q r := by
    funext x; simp [normalized]
  rw [rate,he]
  exact Square.least_eq (by constructor <;> norm_num) (half_min hv)

theorem oracle_limit (hv : Valid v q r) :
    Tendsto (fun n => log (oracle n v q r)/d n) atTop (𝓝 (slope v v q r (1/2))) := by
  have hh := ((line_overlap hv hv 0 0).comp (tendsto_add_atTop_nat 1)).sub
    ((tendsto_const_nhds (x := log 2)).div_atTop d_large)
  rw [self_rate hv,sub_zero] at hh
  refine hh.congr (fun n => ?_)
  simp only [Function.comp_apply,mul_zero,twice,log_mul (by norm_num : (2:ℝ) ≠ 0)
    (oracle_pos hv n).ne',d,add_div,add_sub_cancel_left]

theorem U_limit (hv : Valid v q r) (hw : Valid w q r) :
    (∀ n, 0 < U n v w q r) ∧
    Tendsto (fun n => log (U n v w q r)/d n) atTop (𝓝 (gamma v w q r)) := by
  simp only [U_eq hv hw]
  exact ⟨fun n => test_pos hv hw _ _ _,changing_test (B := fun n => log (oracle n v q r))
    (C := fun n => log (oracle n w q r)) hv hw (oracle_limit hv) (oracle_limit hw)⟩

theorem relative_limit (hv : Valid v q r) (hw : Valid w q r) :
    Tendsto (fun n => log (1+risk n v w q r)/d n) atTop (𝓝 (max 0 (gamma v w q r))) ∧
    ∀ a, B v w q r < a → ∀ᶠ n in atTop, risk n v w q r ^ (d n)⁻¹ < a := by
  obtain ⟨hu,ht⟩ := U_limit hv hw
  exact Comparison.experiment_rate (fun n => table n v q r) (fun n => table n w q r)
    d_large d_pos (fun _ _ _ => (joint_pos hv _).le) (fun _ _ _ => (joint_pos hw _).le)
    (oracle_pos hv) (oracle_pos hw) hu ht

end
end RenewalQEC.Distance.Surface.Line
