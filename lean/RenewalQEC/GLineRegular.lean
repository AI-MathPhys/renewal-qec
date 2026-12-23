import RenewalQEC.GLineRepeat

/-! # G.4. Uniform convergence and attainment for all weighted tilt objectives -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

def atSize (n : ℕ) (v w q r t : ℝ) := log (H n v w q r t)/(n:ℝ)
def rate (v w q r b c : ℝ) := Square.least (normalized (slope v w q r) b c)

theorem line_uniform (hv : Valid v q r) (hw : Valid w q r) :
    TendstoUniformlyOn (fun n => atSize n v w q r) (slope v w q r) atTop rangeT := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have hd : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := log (4*q^2))).div_atTop hd
  have hu := (tendsto_const_nhds (x := log (4*(1-q)^2))).div_atTop hd
  filter_upwards [hl.eventually_const_lt (neg_lt_zero.mpr he),hu.eventually_lt_const he,
    eventually_gt_atTop 0] with n hn hm hp
  intro t ht
  obtain ⟨h1,h2⟩ := (slope_limit hv hw ht).2 n hp
  rw [add_div] at h1 h2
  rw [Real.dist_eq,abs_lt]
  unfold atSize
  constructor <;> linarith

theorem slope_cont (hv : Valid v q r) (hw : Valid w q r) :
    ContinuousOn (slope v w q r) rangeT :=
  (line_uniform hv hw).continuousOn
    (Eventually.of_forall (fun n => ((H_cont hv hw n).div_const _).continuousOn)).frequently

theorem rate_at (hv : Valid v q r) (hw : Valid w q r) (b c : ℝ) :
    ∃ t ∈ rangeT, IsMinOn (normalized (slope v w q r) b c) rangeT t ∧
      rate v w q r b c = normalized (slope v w q r) b c t := by
  obtain ⟨t,ht,hm⟩ := Square.minimum_exists (Square.normalized_cont (slope_cont hv hw) b c)
  exact ⟨t,ht,hm,Square.least_eq ht hm⟩

theorem slope_convex (hv : Valid v q r) (hw : Valid w q r) :
    ConvexOn ℝ rangeT (slope v w q r) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro t ht u hu a b ha hb he
  have hz : a • t+b • u ∈ rangeT := convex_Icc (0:ℝ) 1 ht hu ha hb he
  simp only [smul_eq_mul] at hz ⊢
  refine le_of_tendsto_of_tendsto (slope_limit hv hw hz).1
    (((slope_limit hv hw ht).1.const_mul a).add ((slope_limit hv hw hu).1.const_mul b))
    (Eventually.of_forall fun n => ?_)
  have hp : 0 < shared (@F n v q r) (fun z => F w q r (flip z)) 0 := by
    rw [shared_H hv hw]; exact H_pos hv hw n 0
  have hl := (shared_convex hp).2 ht hu ha hb he
  simp only [smul_eq_mul,shared_H hv hw] at hl
  simpa only [add_div,mul_div_assoc] using div_le_div_of_nonneg_right hl (Nat.cast_nonneg n)

theorem half_min (hv : Valid v q r) : IsMinOn (slope v v q r) rangeT (1/2) := by
  intro t ht
  have hu : 1-t ∈ rangeT := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have he := (slope_convex hv hv).2 ht hu
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,show 1/2*t+1/2*(1-t) = 1/2 by ring] at he
  rw [← slope_swap hv hv ht] at he
  change slope v v q r (1/2) ≤ slope v v q r t
  linarith

end
end RenewalQEC.Distance.Surface.Line
