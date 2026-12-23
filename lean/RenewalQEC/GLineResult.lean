import RenewalQEC.GLineOracle

/-! # G.4. Root limits and the attained normalized comparison base -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

def ratio (v w q r t : ℝ) :=
  L v w q r t / (L v v q r (1/2)^t*L w w q r (1/2)^(1-t))

theorem ratio_eq (v w q r t : ℝ) :
    ratio v w q r t = exp (normalized (slope v w q r) (slope v v q r (1/2))
      (slope w w q r (1/2)) t) := by
  simp only [ratio,L,normalized,← exp_mul,← exp_add,← exp_sub]
  congr 1
  ring

theorem base_at (hv : Valid v q r) (hw : Valid w q r) :
    ∃ t ∈ rangeT, IsMinOn (ratio v w q r) rangeT t ∧ B v w q r = ratio v w q r t := by
  obtain ⟨t,ht,hm,he⟩ := rate_at hv hw (slope v v q r (1/2)) (slope w w q r (1/2))
  refine ⟨t,ht,?_,by rw [ratio_eq,B,gamma,he]⟩
  intro u hu
  change ratio v w q r t ≤ ratio v w q r u
  rw [ratio_eq,ratio_eq,exp_le_exp]
  exact hm hu

theorem oracle_root (hv : Valid v q r) :
    Tendsto (fun n => oracle n v q r ^ (d n)⁻¹) atTop (𝓝 (L v v q r (1/2))) := by
  refine ((continuous_exp.tendsto _).comp (oracle_limit hv)).congr (fun n => ?_)
  rw [rpow_def_of_pos (oracle_pos hv _),← div_eq_mul_inv]
  rfl

theorem risk_nn (hv : Valid v q r) (hw : Valid w q r) (n : ℕ) : 0 ≤ risk n v w q r :=
  (Comparison.sandwich (P := table n v q r) (Q := table n w q r)
    (fun _ _ => (joint_pos hv _).le) (fun _ _ => (joint_pos hw _).le)
    (oracle_pos hv n) (oracle_pos hw n)).2.1

theorem line_result (hv : Valid v q r) (hw : Valid w q r) :
    Tendsto (fun n => oracle n v q r ^ (d n)⁻¹) atTop (𝓝 (L v v q r (1/2))) ∧
    Tendsto (fun n => (1+risk n v w q r) ^ (d n)⁻¹) atTop (𝓝 (max 1 (B v w q r))) ∧
    ∀ a, B v w q r < a → ∀ᶠ n in atTop, risk n v w q r ^ (d n)⁻¹ < a := by
  obtain ⟨hl,hu⟩ := relative_limit hv hw
  refine ⟨oracle_root hv,?_,hu⟩
  have he := (continuous_exp.tendsto _).comp hl
  rw [exp_strictMono.monotone.map_max,exp_zero] at he
  refine he.congr (fun n => ?_)
  rw [rpow_def_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (risk_nn hv hw _)),← div_eq_mul_inv]
  rfl

theorem decay (hv : Valid v q r) (hw : Valid w q r) (h : B v w q r < 1) :
    ∃ a ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ n in atTop, risk n v w q r < a^(n+1) := by
  obtain ⟨a,ha,hu⟩ := exists_between h
  refine ⟨a,⟨(exp_pos _).trans ha,hu⟩,?_⟩
  filter_upwards [(relative_limit hv hw).2 a ha] with n hn
  have hi := rpow_lt_rpow (rpow_nonneg (risk_nn hv hw n) _) hn (d_pos n)
  rw [rpow_inv_rpow (risk_nn hv hw n) (d_pos _).ne',d,rpow_natCast] at hi
  exact hi

end
end RenewalQEC.Distance.Surface.Line
