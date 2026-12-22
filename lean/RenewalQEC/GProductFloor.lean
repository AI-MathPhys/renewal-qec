import RenewalQEC.GReference

/-! # G.3. Product overlap from a common reference and two lower scores -/
namespace RenewalQEC.Distance.OneRecord
noncomputable section
open Real Finset SuppG TwoRecords Filter
variable {X : Type} [Fintype X] {μ f g a b : X → ℝ} {l ε : ℝ}

def fluctuation (μ f : X → ℝ) (i : X) := f i - ∑ j, μ j*f j

theorem below_tail (hp : ∀ i, 0 ≤ μ i) (ha : ∀ i, μ i*exp (f i) ≤ a i)
    (hf : l ≤ ∑ i, μ i*f i) (he : 0 < ε) {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    iidMass μ x*(1-(total (fluctuation μ f) x)^2/((n:ℝ)*ε)^2)*exp ((n:ℝ)*(l-ε)) ≤
      iidMass a x := by
  have hw : 0 ≤ iidMass μ x := prod_nonneg fun _ _ => hp _
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : iidMass μ x*exp (total f x) ≤ iidMass a x := by
    unfold total iidMass
    rw [exp_sum,← prod_mul_distrib]
    exact prod_le_prod (fun i _ => mul_nonneg (hp _) (exp_pos _).le) fun i _ => ha _
  refine le_trans ?_ hu
  rcases le_total ((n:ℝ)*(l-ε)) (total f x) with h|h
  · exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hw (sub_le_self _ (by positivity))) (exp_pos _).le |>.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hw)
  have hh : total (fluctuation μ f) x ≤ -((n:ℝ)*ε) := by
    simp only [total,fluctuation,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold total at h
    linarith [mul_le_mul_of_nonneg_left hf hn'.le]
  have hv : ((n:ℝ)*ε)^2 ≤ (total (fluctuation μ f) x)^2 := by
    rw [← neg_sq (total _ _)]
    gcongr
    linarith
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw
    (sub_nonpos.mpr ((one_le_div (by positivity)).mpr hv))) (exp_pos _).le) (by positivity)

theorem moment_tail (hn : ∑ i, μ i = 1) (he : 0 < ε) (f : X → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∑ x : Fin n → X, iidMass μ x *
      ((total (fluctuation μ f) x)^2/((n:ℝ)*ε)^2) ≤ 1/4 := by
  let V := ∑ i, μ i*(fluctuation μ f i)^2
  have hz : ∑ i, μ i*fluctuation μ f i = 0 := by
    simp only [fluctuation,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul,sub_self]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*V/ε^2)),
      eventually_gt_atTop 0] with n h hn'
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  simp only [← mul_div_assoc,← sum_div]
  change avg μ (fluctuation μ f) n (fun s => s^2)/_ ≤ _
  rw [second hn hz,div_le_iff₀ (by positivity)]
  have hs : 4*V ≤ (n:ℝ)*ε^2 := (div_le_iff₀ (by positivity)).mp h
  change (n:ℝ)*V ≤ _
  linarith only [mul_le_mul_of_nonneg_left hs hp.le]

theorem product_floor (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (ha : ∀ i, μ i*exp (f i) ≤ a i) (hb : ∀ i, μ i*exp (g i) ≤ b i)
    (hf : l ≤ ∑ i, μ i*f i) (hg : l ≤ ∑ i, μ i*g i) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (l-ε)^n/2 ≤ overlap a b n := by
  filter_upwards [moment_tail hn he f,moment_tail hn he g,eventually_gt_atTop 0]
    with n h1 h2 hn'
  let U (u : X → ℝ) (x : Fin n → X) := iidMass μ x *
    ((total (fluctuation μ u) x)^2/((n:ℝ)*ε)^2)
  have hu (u : X → ℝ) (x : Fin n → X) : 0 ≤ U u x :=
    mul_nonneg (prod_nonneg fun _ _ => hp _) (by positivity)
  rw [← exp_nat_mul]
  let e := exp ((n:ℝ)*(l-ε))
  have hh (x : Fin n → X) : (iidMass μ x-U f x-U g x)*e ≤
      min (iidMass a x) (iidMass b x) := by
    have ht (u) : iidMass μ x*(1-(total (fluctuation μ u) x)^2/((n:ℝ)*ε)^2) =
        iidMass μ x-U u x := by rw [mul_sub,mul_one]
    refine le_min (le_trans ?_ (below_tail hp ha hf he hn' x))
      (le_trans ?_ (below_tail hp hb hg he hn' x)) <;> rw [ht] <;>
      exact mul_le_mul_of_nonneg_right (by linarith [hu f x,hu g x]) (exp_pos _).le
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => hh i)
  rw [← sum_mul,sum_sub_distrib,sum_sub_distrib,iid_one hn]
  change ∑ x, U f x ≤ 1/4 at h1
  change ∑ x, U g x ≤ 1/4 at h2
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

end
end RenewalQEC.Distance.OneRecord
