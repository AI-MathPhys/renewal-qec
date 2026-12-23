import RenewalQEC.GNarrowFamily
import RenewalQEC.GMesh

/-! # G.2. Lower supporting exponentials on the narrow interval

The site probabilities are affine. The oracle base on J is the outer
affinity, which has an affine upper support from the tilt identity. -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG
variable {v w : ℝ} {m : ℕ}

def Supports (v c : ℝ) (f : ℝ → ℝ) :=
  0 ≤ f v ∧ ∃ b : ℝ, ∀ w ∈ J,
    f v*exp (b*(w-v)-c*(w-v)^2) ≤ f w

theorem Supports.mul {c d : ℝ} {f g : ℝ → ℝ}
    (hf : Supports v c f) (hg : Supports v d g) :
    Supports v (c+d) (fun x => f x*g x) := by
  obtain ⟨hp,a,ha⟩ := hf
  obtain ⟨hq,b,hb⟩ := hg
  refine ⟨mul_nonneg hp hq,a+b,fun w hw => ?_⟩
  have h := mul_le_mul (ha w hw) (hb w hw) (by positivity) ((by positivity :
    0 ≤ f v*exp (a*(w-v)-c*(w-v)^2)).trans (ha w hw))
  rw [mul_mul_mul_comm,← exp_add] at h
  exact le_trans (le_of_eq (by ring_nf)) h

theorem Supports.prod {I : Type} {c : ℝ} {f : I → ℝ → ℝ} (s : Finset I)
    (hf : ∀ i, Supports v c (f i)) :
    Supports v (s.card*c) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp,0,by simp⟩
  | @insert i s hi ih =>
    simpa only [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm _ c,
      prod_insert hi] using (hf i).mul ih

theorem affine_support {f : ℝ → ℝ} {b : ℝ} (h : ∀ w ∈ J, f w = f v+b*(w-v))
    (hb : |b| ≤ 0.03) (hp : ∀ w ∈ J, 0.00001 ≤ f w) (hv : v ∈ J) :
    Supports v 10000000 f := by
  have hp' (x) (hx : x ∈ J) : 0 < f x := lt_of_lt_of_le (by norm_num) (hp x hx)
  refine ⟨(hp' _ hv).le,b/f v,fun w hw => ?_⟩
  have hv' := hp' v hv
  have hw' := hp' w hw
  rw [← le_div_iff₀' hv',← le_log_iff_exp_le (by positivity)]
  have hu := log_le_sub_one_of_pos (show 0 < (f w/f v)⁻¹ by positivity)
  rw [log_inv,inv_div] at hu
  have h1 : b^2 ≤ 10000000*(f v*f w) := by
    have hh := mul_le_mul (hp v hv) (hp w hw) (by norm_num) hv'.le
    nlinarith [sq_abs b,abs_nonneg b]
  have he : b/f v*(w-v) + f v/f w - 1 = b^2*(w-v)^2/(f v*f w) := by
    field_simp
    rw [h w hw]
    ring
  have h2 : b^2*(w-v)^2/(f v*f w) ≤ 10000000*(w-v)^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (w-v))]
  linarith only [he,h2,hu]

def prior (v : ℝ) := source 2 0.03 v

theorem site_support (hv : v ∈ J) (i : Site 2) :
    Supports v 10000000 (fun u => prior u i) := by
  have h1 : Supports v 10000000 (fun u => 1-((2:ℕ):ℝ)*0.03-0.03*(1-u)) := by
    refine affine_support (b := 0.03) (fun w _ => by ring) (by norm_num)
      (fun w hw => ?_) hv
    push_cast; linarith [hw.1]
  have h2 : Supports v 10000000 (fun u => 0.03*(1-u)) :=
    affine_support (b := -0.03) (fun _ _ => by ring) (by norm_num)
      (fun w hw => by linarith [hw.2]) hv
  have h3 : Supports v 10000000 (fun u => 0.03*u) :=
    affine_support (b := 0.03) (fun _ _ => by ring) (by norm_num)
      (fun w hw => by linarith [hw.1]) hv
  have h4 : Supports v 10000000 (fun _ => 0.03) :=
    affine_support (b := 0) (fun _ _ => by ring) (by norm_num) (fun _ _ => by norm_num) hv
  have h5 : Supports v 10000000 (fun _ => 0) := ⟨le_rfl,0,by simp⟩
  classical
  unfold prior source renewal site single
  split_ifs <;> assumption

theorem mass_support (hv : v ∈ J) {n : ℕ} (x : Fin n → Site 2) :
    Supports v ((n:ℝ)*10000000) (fun u => iidMass (prior u) x) := by
  simpa only [card_univ,Fintype.card_fin] using Supports.prod (f := fun i u => prior u (x i))
    univ (fun i => site_support hv (x i))

def base (x : ℝ) := outer 2 0.03 x

theorem base_pos (hv : v ∈ J) : 0 < base v := by
  rw [base,outer,TwoRecords.quiet]
  exact pos_E hv

theorem base_support (hv : v ∈ J) (n : ℕ) :
    Supports v 0 (fun x => (base x ^ n)⁻¹) := by
  have h1 := base_pos hv
  let b := Interval.slope 2 0.03 v / base v
  refine ⟨by positivity,(n:ℝ)*b,fun w hw => ?_⟩
  obtain ⟨m,hd⟩ := (distance_grows 2).exists
  let P := model.law hd (interiorJ hw)
  let Q := model.law hd (interiorJ hv)
  have hn : P.aff ≤ P.tiltSum Q := by
    rw [← sub_nonneg,P.single_gap]
    exact add_nonneg (gap_nn P.posA.le P.hb.le Q.posA Q.hb)
      (gap_nn P.hc.le P.hb.le Q.hc Q.hb)
  have hl : P.tiltSum Q+Interval.slope 2 0.03 v*(w-v) = base v :=
    model.linear hd (interiorJ hw) (interiorJ hv)
  have hu : base w ≤ exp (-(b*(w-v)))*base v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) h1.le)
    change P.aff ≤ _
    have he : b*base v = Interval.slope 2 0.03 v := div_mul_cancel₀ _ h1.ne'
    linarith only [hn,hl,congrArg (fun r => r*(w-v)) he]
  dsimp only
  rw [zero_mul,sub_zero,mul_assoc,exp_nat_mul,← inv_pow,← mul_pow,← inv_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h2 := base_pos hw
  rw [exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _)] at hu
  rw [← div_eq_inv_mul,inv_eq_one_div,div_le_div_iff₀ h1 h2,one_mul,mul_comm]
  exact hu

end
end RenewalQEC.Distance.Narrow
