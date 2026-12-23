import RenewalQEC.GDeviation

/-! # G.3. Weighted moments through order two and the large-error part -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter Topology SuppG
variable {X : Type} [Fintype X] {A : ℝ → X → ℝ} {K N m : ℕ}
variable {L p v s C : ℝ} {V : Set ℝ}


theorem estimatePower_pos (hL : 0 < L) : 0 < estimatePower L := by
  unfold estimatePower; positivity

theorem weighted_moments (hL : 0 < L) (hN : 0 < N)
    {est : (Fin N → X) → ℝ} (h : Accurate A L v est)
    (hp : ∀ i, 0 ≤ A v i) (hn : ∑ i, A v i = 1) :
    let c := estimatePower L
    let Y := fun x => √(N:ℝ)*|v-est x|
    (∑ x, iidMass (A v) x * ((1+Y x+(Y x)^2)*exp (c*(Y x)^2/2))) ≤
      2*(2+4/c) := by
  intro c Y
  have hc : 0 < c := estimatePower_pos hL
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (small_mgf hL hN h hp hn) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  have hy : Y x ^ 2 = (N:ℝ)*(v-est x)^2 := by
    unfold Y; rw [mul_pow,sq_sqrt (by positivity),sq_abs]
  have hb : 1+Y x+(Y x)^2 ≤ (2+4/c)*exp (c*(Y x)^2/2) := by
    have hd : 0 ≤ c*(Y x)^2/2 := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    have hf : 0 ≤ 4/c := by positivity
    have hr : 4/c*(c*(Y x)^2/2) = 2*(Y x)^2 := by field_simp; ring
    rw [mul_add,add_mul,hr,mul_one]
    nlinarith only [hd,hf,sq_nonneg (Y x-1/2)]
  rw [mul_assoc (iidMass _ _) (exp _) _]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans_eq ?_)
    (prod_nonneg fun _ _ => hp _)
  rw [mul_assoc,← exp_add,hy,mul_comm (exp _)]
  congr 2
  change c*_ / 2 + c*_ / 2 = c*_*_
  ring

theorem far_cost (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hL : 0 < L) (hN : 0 < N) {est : (Fin N → X) → ℝ} (h : Accurate A L v est)
    (hp : ∀ i, 0 ≤ A v i) (hn : ∑ i, A v i = 1) (hs : 0 ≤ s)
    (δ : (Fin N → X) → Rule K m) :
    (∑ x with s < |v-est x|, iidMass (A v) x * excess p (δ x) v) ≤
      2*exp (log (2/p)*widthD m-estimatePower L*N*s^2) := by
  have h0 := G.hp
  have ho : 1/(p^(2*m+1)/2) ≤ exp (log (2/p)*widthD m) := by
    rw [widthD,show (2:ℝ)*m+1 = ↑(2*m+1:ℕ) by push_cast; ring,mul_comm (log _),
      exp_nat_mul,exp_log (by positivity),div_pow,div_div_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    ((G.bounds (Set.Ioo_subset_Ico_self hv) (δ x)).2.trans ho)
    (prod_nonneg fun _ _ => hp _)) ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (tail_mgf hL hN h hp hn hs) (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add,add_comm (-_),sub_eq_add_neg]

end
end RenewalQEC.Distance.Interval
