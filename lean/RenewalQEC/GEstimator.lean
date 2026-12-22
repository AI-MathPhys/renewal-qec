import RenewalQEC.GConverse

/-! # G.3. Finite-sample cost of estimating a scalar parameter -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter Topology SuppG
variable {X : Type} [Fintype X] {p : ℝ} {V : Set ℝ} {K m N : ℕ}
variable {A : ℝ → X → ℝ}

theorem scalar_moment {C d u v s : ℝ} (hc : 0 < C) (hd : 0 < d)
    (hu : 0 < u) (hu' : u ≤ 1) (_hs : 0 ≤ s)
    (hv : √d*|v| ≤ u*s) (hh : C*u^2 ≤ 1/32) :
    C*exp (C*d*v^2)*(√d*|v|+d*v^2) ≤ 65*C*u*exp (s^2/16) := by
  have h1 := pow_le_pow_left₀ (by positivity) hv 2
  rw [mul_pow,sq_sqrt hd.le,sq_abs,mul_pow] at h1
  have h2 : C*d*v^2 ≤ s^2/32 := by
    linarith only [mul_le_mul_of_nonneg_left h1 hc.le,mul_le_mul_of_nonneg_right hh (sq_nonneg s)]
  have h3 : √d*|v|+d*v^2 ≤ u*(1+2*s^2) := by
    nlinarith [mul_le_mul_of_nonneg_left (show s ≤ 1+s^2 by nlinarith [sq_nonneg (s-1)]) hu.le,
      mul_le_mul_of_nonneg_right (show u^2 ≤ u by nlinarith) (sq_nonneg s)]
  have h4 : 1+2*s^2 ≤ 65*exp (s^2/32) := by linarith [add_one_le_exp (s^2/32),sq_nonneg s]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h2) hc.le)
    (h3.trans (mul_le_mul_of_nonneg_left h4 hu.le)) (by positivity) (by positivity)).trans_eq ?_
  rw [show s^2/16 = s^2/32+s^2/32 by ring,exp_add]
  ring

def Predicts (A : ℝ → X → ℝ) (V : Set ℝ) :=
  ∃ L : ℝ, 0 < L ∧ ∀ N : ℕ, 0 < N → ∃ est : (Fin N → X) → ℝ,
    (∀ x, est x ∈ V) ∧ ∀ v ∈ V, ∃ f : X → ℝ, (∀ i, |f i| ≤ 1) ∧
      (∑ i, A v i*f i = 0) ∧ ∀ x, |v-est x| ≤ L*|SuppG.total f x|/N

theorem Model.budget_sufficient (G : Model K p) (hV : V ⊆ Set.Ioo 0 1)
    (hc : IsCompact V) (hne : V.Nonempty) (ha : Sampling A V) (hp : Predicts A V)
    (N : ℕ → ℕ) (ht : Tendsto (fun m => (N m:ℝ)/widthD m) atTop atTop) :
    Tendsto (fun m => cost K m p V (samples A (N m))) atTop (𝓝 0) := by
  obtain ⟨L,hL,hl⟩ := hp
  obtain ⟨C,hC,hs⟩ := G.G1 hc hV
  let u := fun m => L*√(widthD m/(N m))
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (ht.inv_tendsto_atTop.sqrt).const_mul L
    simpa [u,inv_div] using h
  have hu' : Tendsto (fun m => C*(u m)^2) atTop (𝓝 0) := by
    simpa using (hu.pow 2).const_mul C
  have hv : V ⊆ Set.Ico (0:ℝ) 1 := hV.trans Set.Ioo_subset_Ico_self
  have hn : ∀ᶠ m in atTop, 0 < N m := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m h
    have h' := (lt_div_iff₀ (width_pos m)).mp h
    simpa using h'
  have he : Tendsto (fun m => 65*C*u m*exp 1) atTop (𝓝 0) := by
    simpa using (hu.const_mul (65*C)).mul_const (exp 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · exact Eventually.of_forall fun m =>
      (G.cost_bounds hv hne (ha.samples_ok (N m)) (fun _ => design K m p 0)).1
  filter_upwards [hn,hs,hu.eventually_lt_const one_pos,hu'.eventually_lt_const
    (by norm_num : (0:ℝ)<1/32)] with m hN h1 h2 h3
  obtain ⟨est,hest,h4⟩ := hl (N m) hN
  let δ := fun x => design K m p (est x)
  refine (G.cost_bounds hv hne (ha.samples_ok (N m)) δ).2.trans
    (csSup_le (hne.image _) (Set.forall_mem_image.mpr ?_))
  intro v hvm
  obtain ⟨f,hb,hz,hh⟩ := h4 v hvm
  have hd := width_pos m
  have hup : 0 < u m := by unfold u; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (square_moment (ha v hvm).1 (ha v hvm).2 hz hb hN) (by positivity : 0 ≤ 65*C*u m))
  rw [paid,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm _ (iidMass _ x)]
  refine mul_le_mul_of_nonneg_left ((h1 v hvm (est x) (hest x)).2.trans ?_)
    ((ha.samples_ok _ v hvm).1 x)
  let s := |SuppG.total f x|/√(N m:ℝ)
  have heq : (SuppG.total f x)^2/(16*N m) = s^2/16 := by
    unfold s; rw [div_pow,sq_abs,sq_sqrt (by positivity)]; ring
  rw [heq]
  apply scalar_moment hC hd hup h2.le (by unfold s; positivity) _ h3.le
  refine (mul_le_mul_of_nonneg_left (hh x) (sqrt_nonneg _)).trans_eq ?_
  unfold u s
  rw [sqrt_div hd.le]
  field_simp
  simp [sq_sqrt]

end
end RenewalQEC.Distance.Interval
