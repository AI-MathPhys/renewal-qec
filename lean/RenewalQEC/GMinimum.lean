import RenewalQEC.GList

/-! # G.1. Interiority for all physical pairs and both endpoint shifts -/
namespace RenewalQEC.Distance
noncomputable section
open Real Finset SuppG
variable {K m : ℕ} {p h : ℝ}

namespace Law
variable {P Q : Law K m p}

structure Physical (P : Law K m p) (h : ℝ) : Prop where
  large : 17*p ≤ h
  ab : P.a+P.b = h
  bc : P.b+P.c = p

namespace Physical
theorem largeA (u : P.Physical h) : 16*p ≤ P.a := by linarith [u.ab,u.large,P.hb']

theorem cap (u : P.Physical h) : P.base ≤ 2*√(h*p) := by
  apply max_le
  · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by nlinarith [u.ab,P.hb,P.hp])) (by norm_num)
  have hp := P.hp
  have hh : 0 < h := by linarith [u.large]
  have hd := affinity_deficit (b := P.b) P.posA.le P.hc.le
  rw [u.ab,u.bc] at hd
  unfold aff
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt P.hb.le,sq_sqrt (by positivity)]
  linarith [sq_nonneg (√P.a * √P.c - P.b)]

theorem endpoint (u : P.Physical h) : 2 < ∑ i, P.scaled i := by
  have hp := P.hp
  have hh : 0 < h := by linarith [u.large]
  have hl : 4*√(h*p) < h := by
    apply lt_of_pow_lt_pow_left₀ 2 hh.le
    rw [mul_pow,sq_sqrt (by positivity)]
    nlinarith [u.large]
  simp only [scaled,← sum_div]
  rw [lt_div_iff₀ P.base_pos]
  simp [atoms,edgePair,Fintype.sum_prod_type]
  linarith [u.ab,u.bc,u.cap]

theorem mixed (u : P.Physical h) (v : Q.Physical h)
    {x y : ℝ} (hx : x ≤ h) (hy : y ≤ p) (hy' : 0 ≤ y) :
    √(x/P.base*(y/Q.base)) ≤ 3/5 := by
  have hp := P.hp
  have h1 : P.base*Q.base ≥ 4*p*(h-p) := by
    have hh : 0 ≤ h-p := by linarith [u.large]
    have aux {R : Law K m p} (r : R.Physical h) : 2*√(p*(h-p)) ≤ R.base :=
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (show h-p ≤ R.a by linarith [r.ab,R.hb']) hp.le)) (by norm_num : (0:ℝ) ≤ 2)).trans
        (le_max_left _ _)
    have hl := mul_le_mul (aux u) (aux v) (by positivity) P.base_pos.le
    rw [← sq,mul_pow,sq_sqrt (by positivity)] at hl
    linarith
  rw [sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos P.base_pos Q.base_pos)]
  have hh : 0 < h := by linarith [u.large]
  nlinarith [mul_le_mul hx hy hy' hh.le,mul_le_mul_of_nonneg_right u.large hp.le]

theorem small (u : P.Physical h) (v : Q.Physical h)
    {x y : ℝ} (hx : x ≤ p) (hy : y ≤ p) (hy' : 0 ≤ y) :
    √(x/P.base*(y/Q.base)) ≤ 1/8 := by
  have hp := P.hp
  have aux {R : Law K m p} (r : R.Physical h) : 8*p ≤ R.base := by
    refine le_trans ?_ (le_max_left _ _)
    change 8*p ≤ 2*√(p*R.a)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow 2,sq_sqrt (mul_nonneg hp.le R.posA.le)]
    nlinarith [r.largeA]
  rw [sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos P.base_pos Q.base_pos)]
  nlinarith [mul_le_mul hx hy hy' hp.le,mul_le_mul (aux u) (aux v) (by positivity) P.base_pos.le]

theorem middle (u : P.Physical h) (v : Q.Physical h) (s : Bool) :
    moment P.scaled (Q.scaled ∘ toggle s) (1/2) < 2 := by
  have h1 := mixed u v (show P.a ≤ h by linarith [u.ab,P.hb]) Q.hb' Q.hb.le
  have h2 := mixed v u (show Q.a ≤ h by linarith [v.ab,Q.hb]) P.hb' P.hb.le
  have h3 := small u v P.hc'.le Q.hb' Q.hb.le
  have h4 := small u v P.hb' Q.hc'.le Q.hc.le
  rw [mul_comm (Q.a/Q.base)] at h2
  unfold moment
  simp only [show (1:ℝ)-1/2=1/2 by norm_num,← sqrt_eq_rpow]
  simp_rw [← sqrt_mul (P.scaled_pos _).le]
  cases s <;> simp [Fintype.sum_prod_type,scaled,atoms,toggle,edgePair] <;> linarith

theorem interior (u : P.Physical h) (v : Q.Physical h) (s : Bool) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1,
      moment P.scaled (Q.scaled ∘ toggle s) t ≤ moment P.scaled (Q.scaled ∘ toggle s) w := by
  let F := moment P.scaled (Q.scaled ∘ toggle s)
  have h0 : 2 < F 0 := by
    let e : Boundary ≃ Boundary := (show Function.Involutive (toggle s) from twice s).toPerm
    simp only [F,moment,rpow_zero,sub_zero,rpow_one,one_mul,Function.comp_apply]
    exact v.endpoint.trans_eq (e.sum_comp Q.scaled).symm
  have h1 : 2 < F 1 := by simpa [F,moment] using u.endpoint
  have hc : Continuous F := by
    unfold F moment
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const.rpow continuous_id (fun _ => Or.inl (P.scaled_pos i).ne')).mul
        (continuous_const.rpow (continuous_const.sub continuous_id)
          (fun _ => Or.inl (Q.scaled_pos (toggle s i)).ne'))
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hc.continuousOn
  have hl : F t < 2 := (hm (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)).trans_lt
    (u.middle v s)
  exact ⟨t,⟨lt_of_le_of_ne ht.1 (by rintro rfl; linarith),lt_of_le_of_ne ht.2
    (by rintro rfl; linarith)⟩,fun _ hw => hm hw⟩

end Physical
end Law

theorem Interval.Model.physical (G : Interval.Model K p) {v : ℝ}
    (hd : (K:ℝ)+1 < 2^(2*m+1)) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    (G.law hd hv).Physical (1-K*p) :=
  ⟨G.room,by change quietMass K p v+p*(1-v)=_; unfold quietMass; ring,
   by change p*(1-v)+p*v=p; ring⟩

end
end RenewalQEC.Distance
