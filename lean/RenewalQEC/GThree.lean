import RenewalQEC.GCoordinates

/-! # G.3. The two-record affinity estimate (G3) for the full interval -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset SuppG Interval
variable {v w : ℝ}

def H (v : ℝ) := 2*R v*(U v+V v)

theorem quiet (v : ℝ) : quietMass 2 0.03 v = 0.91+0.03*v := by
  unfold quietMass; norm_num; ring

theorem H_pos (hv : v ∈ J) : 0 < H v := by
  obtain ⟨_,_,_,ha,hb,hc,_⟩ := coords hv
  unfold H; positivity

theorem active (hv : v ∈ J) : inner 2 0.03 v < outer 2 0.03 v := by
  have G : Model 2 0.03 := ⟨by decide,by norm_num,by norm_num⟩
  have h0 : v ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  rw [G.below_iff h0]
  have h1 : scale 2 0.03 = 94/3 := by norm_num [scale]
  have h2 : 0.06 ≤ root (scale 2 0.03) := by
    rw [h1,root,le_div_iff₀ (by positivity)]
    have hs : √((94/3:ℝ)^2+8*(94/3)) ≤ 35.2 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    linarith
  unfold cutoff
  rw [lt_sub_comm,div_lt_iff₀ (by have := G.root_bounds.1; positivity)]
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+0.06) (add_le_add_right h2 1) 2
  nlinarith [mul_le_mul (show 0.9 ≤ 1-v by linarith [hv.2]) h3 (by norm_num)
    (by linarith [hv.2])]

theorem scaled (hv : v ∈ J) (i : Boundary) :
    A 2 0.03 v i = edgePair (U v^2) (R v^2) (V v^2) i / H v := by
  obtain ⟨h1,h2,h3,_⟩ := coords hv
  unfold A
  have hh := active hv
  unfold Interval.inner outer at hh
  rw [max_eq_right hh.le,quiet,h1,h2,h3]
  rfl

theorem half (hv : v ∈ J) (hw : w ∈ J) :
    Z 2 0.03 v w (1/2) = ((U v+V v)*R w+(U w+V w)*R v)/(√(H v)*√(H w)) := by
  obtain ⟨_,_,_,ha,hb,hc,_⟩ := coords hv
  obtain ⟨_,_,_,hd,he,hf,_⟩ := coords hw
  have hp := H_pos hv
  have hq := H_pos hw
  unfold Z moment
  simp only [show (1:ℝ)-1/2=1/2 by norm_num,← sqrt_eq_rpow]
  simp [Fintype.sum_prod_type,scaled hv,scaled hw,edgePair,toggle,sqrt_div (sq_nonneg _),
    sqrt_sq ha.le,sqrt_sq hb.le,sqrt_sq hc.le,sqrt_sq hd.le,sqrt_sq he.le,sqrt_sq hf.le]
  ring

theorem exp_pair (hv : v ∈ J) (hw : w ∈ J) :
    exp ((F v-F w)/2) = 2*(U v+V v)*R w/(√(H v)*√(H w)) := by
  obtain ⟨_,_,_,ha,hb,hc,_⟩ := coords hv
  obtain ⟨_,_,_,hd,he,hf,_⟩ := coords hw
  have hp := H_pos hv
  have hq := H_pos hw
  apply (sq_eq_sq₀ (exp_pos _).le (by positivity)).mp
  rw [sq,← exp_add,add_halves,F,F,exp_sub,exp_log (by positivity),exp_log (by positivity),
    div_pow,mul_pow (√(H v)),sq_sqrt hp.le,sq_sqrt hq.le,H,H]
  field_simp

theorem cosh_pair (hv : v ∈ J) (hw : w ∈ J) :
    Z 2 0.03 v w (1/2) = cosh ((F v-F w)/2) := by
  rw [half hv hw,cosh_eq,← neg_div,neg_sub,exp_pair hv hw,exp_pair hw hv]
  ring

theorem var_eq (hv : v ∈ J) (hw : w ∈ J) : variance v w = 2*(1-rho v w) := by
  obtain ⟨a,b,c,_⟩ := coords hv
  obtain ⟨d,e,f,_⟩ := coords hw
  unfold variance rho
  linarith

theorem var_floor (hv : v ∈ J) (hw : w ∈ J) : 0.03/4*(v-w)^2 ≤ variance v w := by
  have h1 := (coords hv).2.2.1
  have h2 := (coords hw).2.2.1
  have h3 : (V v+V w)^2 ≤ 4*0.03 := by
    nlinarith [sq_nonneg (V v-V w),hv.2,hw.2]
  have h4 : 0.03*(v-w) = (V v-V w)*(V v+V w) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (V v-V w))
  rw [← mul_pow,← h4,mul_pow] at h5
  unfold variance
  linarith [sq_nonneg (U v-U w),sq_nonneg (R v-R w)]

theorem G3 (hv : v ∈ J) (hw : w ∈ J) :
    log (Z 2 0.03 v w (1/2)*rho v w^2) ≤ -0.03*variance v w ∧
      -0.03*variance v w ≤ -(0.03*0.03/4)*(v-w)^2 := by
  obtain ⟨_,_,_,a,b,c,_⟩ := coords hv
  obtain ⟨_,_,_,d,e,f,_⟩ := coords hw
  have hp : 0 < rho v w := by unfold rho; positivity
  have hl := log_le_log (cosh_pos _) (cosh_le_exp_half_sq ((F v-F w)/2))
  rw [log_exp] at hl
  rw [cosh_pair hv hw,log_mul (cosh_pos _).ne' (pow_pos hp _).ne',log_pow]
  push_cast
  constructor
  · linarith [F_square hv hw,var_eq hv hw,log_le_sub_one_of_pos hp]
  · linarith [var_floor hv hw]

end
end RenewalQEC.Distance.TwoRecords
