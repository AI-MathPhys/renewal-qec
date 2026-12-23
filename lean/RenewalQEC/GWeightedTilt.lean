import RenewalQEC.GUniformTilt
import RenewalQEC.GTransfer

/-! # G.5. Normalized tilt objectives with convergent weights -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
variable {p v w q r : ℝ}

theorem weight_uniform {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {B C : ℕ → ℝ} {b c : ℝ} (h : TendstoUniformlyOn F f atTop rangeT)
    (hb : Tendsto B atTop (𝓝 b)) (hc : Tendsto C atTop (𝓝 c)) :
    TendstoUniformlyOn (fun n => normalized (F n) (B n) (C n)) (normalized f b c)
      atTop rangeT := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have hp : 0 < ε/3 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ hp,Metric.tendsto_nhds.mp hb _ hp,
    Metric.tendsto_nhds.mp hc _ hp] with n hn hu hv
  intro x hx
  have h1 := hn x hx
  rw [Real.dist_eq,abs_lt] at h1 hu hv ⊢
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := hx
  have h2 := mul_le_mul_of_nonneg_left hu.1.le hx'.1
  have h3 := mul_le_mul_of_nonneg_left hu.2.le hx'.1
  have h4 := mul_le_mul_of_nonneg_left hv.1.le (sub_nonneg.mpr hx'.2)
  have h5 := mul_le_mul_of_nonneg_left hv.2.le (sub_nonneg.mpr hx'.2)
  unfold normalized
  constructor <;> linarith

theorem normalized_cont {f : ℝ → ℝ} (h : ContinuousOn f rangeT) (b c : ℝ) :
    ContinuousOn (normalized f b c) rangeT :=
  (h.sub (continuousOn_id.mul continuousOn_const)).sub
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)

theorem minimum_exists {f : ℝ → ℝ} (h : ContinuousOn f rangeT) :
    ∃ t ∈ rangeT, IsMinOn f rangeT t :=
  isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) h

def logTilt (m : ℕ) (p v w q r t : ℝ) := normLog m p v w r t q

theorem logTilt_cont (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) : ContinuousOn (logTilt m p v w q r) rangeT := by
  have hn : 0 ≤ bound v w r :=
    (ratio_nonneg h.recur hw h.late).trans (le_max_left _ _)
  refine LipschitzOnWith.continuousOn (K := ⟨bound v w r,hn⟩) ?_
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t ht u hu
  rw [Real.dist_eq,Real.dist_eq]
  exact tilt_lip h hw hq m ht hu

def gammaObj (p v w q r : ℝ) :=
  normalized (ceiling p v w q r) (ceiling p v v q r (1/2)) (ceiling p w w q r (1/2))

def zObj (m : ℕ) (p v w q r : ℝ) :=
  normalized (logTilt m p v w q r) (logTilt m p v v q r (1/2)) (logTilt m p w w q r (1/2))

def zRatio (m : ℕ) (p v w q r t : ℝ) :=
  H m p v w q r t / ((H m p v v q r (1/2))^t*(H m p w w q r (1/2))^(1-t))

theorem z_uniform (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    TendstoUniformlyOn (fun m => zObj m p v w q r) (gammaObj p v w q r) atTop rangeT := by
  have ht : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  exact weight_uniform (physical_uniform h hw hq hh hr)
    (physical_P4 h h.recur hq hh hr ht) (physical_P4 {h with recur := hw} hw hq hh hr ht)

theorem z_algebra {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (t d : ℝ) :
    0 < x/(y^t*z^(1-t)) ∧
    log (x/(y^t*z^(1-t)))/d = log x/d-t*(log y/d)-(1-t)*(log z/d) := by
  refine ⟨by positivity,?_⟩
  rw [log_div hx.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_rpow hy,log_rpow hz]
  ring

theorem z_identity (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (m : ℕ) {t : ℝ} (ht : t ∈ rangeT) :
    0 < zRatio m p v w q r t ∧
      log (zRatio m p v w q r t)/(side m:ℝ) = zObj m p v w q r t := by
  have ha : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hv := H_pos h h.recur ha m
  have hw' := H_pos {h with recur := hw} hw ha m
  have hp := H_pos h hw ht m
  exact z_algebra hp hv hw' t (side m)

end
end RenewalQEC.Distance.Surface.Square
