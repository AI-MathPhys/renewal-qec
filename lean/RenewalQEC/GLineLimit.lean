import RenewalQEC.GLineMoment
import RenewalQEC.GAlmostAdd

/-! # G.4. The reference-line limit at every tilt, with an explicit finite-size enclosure -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

def slope (v w q r t : ℝ) :=
  limUnder atTop (fun n : ℕ => log (H n v w q r t)/(n:ℝ))

def L (v w q r t : ℝ) := exp (slope v w q r t)

theorem log_cut (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT) (n k : ℕ) :
    log (H (n+k) v w q r t) ∈ Set.Icc
      (log (H n v w q r t)+log (H k v w q r t)+log (4*q^2))
      (log (H n v w q r t)+log (H k v w q r t)+log (4*(1-q)^2)) := by
  have h0 := hv.early.1
  have h1 : 0 < 1-q := by linarith [hv.early.2]
  have hm := H_pos hv hw n t
  have hn := H_pos hv hw k t
  obtain ⟨hl,hu⟩ := H_cut hv hw ht n k
  have ha := log_le_log (by positivity) hl
  have hb := log_le_log (H_pos hv hw (n+k) t) hu
  rw [log_mul (by positivity) (by positivity),log_mul hm.ne' hn.ne'] at ha hb
  exact ⟨by linarith,by linarith⟩

theorem slope_limit (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT) :
    Tendsto (fun n : ℕ => log (H n v w q r t)/(n:ℝ)) atTop (𝓝 (slope v w q r t)) ∧
      ∀ k : ℕ, 0 < k → slope v w q r t ∈ Set.Icc
        ((log (H k v w q r t)+log (4*q^2))/k)
        ((log (H k v w q r t)+log (4*(1-q)^2))/k) := by
  have h0 := hv.early.1
  have hl : log (4*q^2) ≤ log (4*(1-q)^2) :=
    log_le_log (by positivity) (by nlinarith [hv.early.2])
  obtain ⟨l,h,he⟩ := defect_limit (f := fun n => log (H n v w q r t)) hl (log_cut hv hw ht)
  unfold slope
  rw [h.limUnder_eq]
  exact ⟨h,he⟩

theorem line_limit (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT) :
    Tendsto (fun n : ℕ => H n v w q r t ^ (n:ℝ)⁻¹) atTop (𝓝 (L v w q r t)) := by
  refine ((continuous_exp.tendsto _).comp (slope_limit hv hw ht).1).congr (fun n => ?_)
  rw [rpow_def_of_pos (H_pos hv hw _ _),← div_eq_mul_inv]
  rfl

end
end RenewalQEC.Distance.Surface.Line
