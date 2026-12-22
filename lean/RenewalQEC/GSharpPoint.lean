import RenewalQEC.GHalfFamily

/-! # G.3. A sharp bound for a pair, including all calibration outcomes -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {m : ℕ} {v w e C : ℝ}

set_option maxHeartbeats 1200000 in
theorem sharp_point (hC : 0 < C) (huC : UniformHalf C) (hv : v ∈ J) (hw : w ∈ J) (hd : (↑(2:ℕ):ℝ)+1 < 2^(2*m+1))
    (h : Box e (model.law hd (interiorJ hv))) (g : Cal m → Row 2 m → Bool)
    (hf : ∀ x, follows (model.law hd (interiorJ hv)) (model.law hd (interiorJ hw))
      (cal m v x) (cal m w x) (g x)) :
    paid 0.03 (cal m) (fun x => deterministicDecoder (g x)) v ≤
      128*C/Box.oracleConst e 0.03*decay v w^(2*m+1) := by
  let P := model.law hd (interiorJ hv)
  let Q := model.law hd (interiorJ hw)
  let s := √((2:ℝ)*m+2)
  let c := Box.oracleConst e 0.03
  let z := Z 2 0.03 v w (1/2)
  have hc : 0 < c := Box.const_pos h.eps h.unit model.hp
  have hz : 0 < z := by unfold z; rw [cosh_pair hv hw]; exact cosh_pos _
  have hp := P.base_pos
  have hr := (top_pos m P.hp P.posA).trans_le (P.floor P.posA le_rfl)
  have hu (x : Cal m) : cal m v x*excess 0.03 (deterministicDecoder (g x)) v ≤
      √(cal m v x*cal m w x)*(2*C*z^(2*m+1)/c) := by
    have ha := (sampling m v hv).1 x
    have hb := (sampling m w hw).1 x
    let a := risk P.tab (deterministicDecoder (g x))-bayesRisk P.tab
    have hh : s*(cal m v x*(a/P.base^(2*m+1))) ≤ √(cal m v x*cal m w x)*(2*C*z^(2*m+1)) := by
      refine (mul_le_mul_of_nonneg_left (weighted_min P Q ha hb (hf x)) (sqrt_nonneg _)).trans ?_
      rw [mul_sum]
      have hs (t : Bool) (_ : t ∈ univ) := huC v hv w hw t _ _ ha hb (2*m+1)
      have hcast : ((↑(2*m+1):ℝ)+1) = 2*m+2 := by push_cast; ring
      simp only [hcast] at hs
      refine (sum_le_sum (s := univ) hs).trans_eq ?_
      rw [Fintype.sum_bool]; unfold z; ring
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
    change cal m v x*(a/bayesRisk P.tab) ≤ _
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hr hc]
    apply le_of_mul_le_mul_right _ (show 0 < s*P.base^(2*m+1) from mul_pos (by unfold s; positivity) (by positivity))
    have hl : c*P.base^(2*m+1) ≤ s*bayesRisk P.tab := h.oracle_sharp.1
    linarith only [mul_le_mul_of_nonneg_right hh
      (show 0 ≤ c*P.base^(2*m+1) by positivity),
      mul_le_mul_of_nonneg_right hl (show 0 ≤
        √(cal m v x*cal m w x)*(2*C*z^(2*m+1))*P.base^(2*m+1) by positivity)]
  refine (sum_le_sum (s := univ) fun x _ => hu x).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (calibration_cap hv hw m) (by positivity :
    0 ≤ 2*C*z^(2*m+1)/c)).trans ?_
  have hpos : 0 < rho v w := lt_of_lt_of_le (by norm_num) (rho_floor hv hw)
  have hz' : z*rho v w^2 ≤ decay v w := by
    rw [decay,← log_le_iff_le_exp (by positivity)]
    exact (G3 hv hw).1.trans (G3 hv hw).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity : 0 ≤ z*rho v w^2) hz' (2*m+1)) (by positivity : 0 ≤ 128*C/c))
  rw [mul_pow]
  unfold c
  exact le_of_eq (by ring)

end
end RenewalQEC.Distance.TwoRecords
