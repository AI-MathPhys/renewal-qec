import RenewalQEC.GWeightedMoment

/-! # G.3. Finite-sample relative risk for the fitted rule -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter Topology SuppG
variable {X : Type} [Fintype X] {A : ℝ → X → ℝ} {K N m : ℕ}
variable {L p v s C : ℝ} {V : Set ℝ}

theorem ordinary_cost (hL : 0 < L) (hN : 0 < N) {est : (Fin N → X) → ℝ}
    (h : Accurate A L v est) (hp : ∀ i, 0 ≤ A v i) (hn : ∑ i, A v i = 1)
    (hC : 0 < C) (hu : L*√(widthD m/N) ≤ 1)
    (hr : C*(L*√(widthD m/N))^2 ≤ 1/32)
    (he : ∀ x, excess p (design K m p (est x)) v ≤ C*exp (C*widthD m*(v-est x)^2)*
      (√(widthD m)*|v-est x|+widthD m*(v-est x)^2)) (T : Finset (Fin N → X)) :
    (∑ x ∈ T, iidMass (A v) x * excess p (design K m p (est x)) v) ≤
      65*C*L*exp 1*√(widthD m/N) := by
  obtain ⟨f,hb,hz,hh⟩ := h
  have hd := width_pos m
  let u := L*√(widthD m/N)
  have hup : 0 < u := by unfold u; positivity
  rw [show 65*C*L*exp 1*√(widthD m/N) = 65*C*u*exp 1 by unfold u; ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (square_moment hp hn hz hb hN) (by positivity : 0 ≤ 65*C*u))
  rw [mul_sum]
  have h0 (x : Fin N → X) : 0 ≤ iidMass (A v) x := prod_nonneg fun _ _ => hp _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun x _ _ => mul_nonneg (by positivity) (mul_nonneg (h0 x) (exp_pos _).le)))
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm _ (iidMass _ x)]
  refine mul_le_mul_of_nonneg_left ((he x).trans ?_) (h0 x)
  let y := |SuppG.total f x|/√(N:ℝ)
  have heq : (SuppG.total f x)^2/(16*N) = y^2/16 := by
    unfold y; rw [div_pow,sq_abs,sq_sqrt (by positivity)]; ring
  rw [heq]
  apply scalar_moment hC hd hup hu (by unfold y; positivity) _ hr
  refine (mul_le_mul_of_nonneg_left (hh x) (sqrt_nonneg _)).trans_eq ?_
  unfold u y
  rw [sqrt_div hd.le]
  field_simp
  simp [sq_sqrt]

end
end RenewalQEC.Distance.Interval
