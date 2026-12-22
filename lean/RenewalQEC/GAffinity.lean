import RenewalQEC.GCalibration

/-! # G.3. Loss retained by overlapping calibration experiments -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter Topology
variable {K m : ℕ} {p v w : ℝ} {V : Set ℝ}
variable {X : Type} [Fintype X] {A : ℝ → X → ℝ}

def samples (A : ℝ → X → ℝ) (n : ℕ) (v : ℝ) := fun x : Fin n → X => iidMass (A v) x

theorem Sampling.samples_ok (ha : Sampling A V) (n : ℕ) : Sampling (samples A n) V :=
  fun v hv => ⟨fun x => prod_nonneg (s := univ) (f := fun i => A v (x i)) fun i _ => (ha v hv).1 (x i),iid_one (ha v hv).2⟩

theorem affinity_min {a b : X → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (na : ∑ i, a i = 1) (nb : ∑ i, b i = 1) :
    siteAffinity a b ^2 ≤ 2*∑ i, min (a i) (b i) := by
  let f i := min (a i) (b i)
  let g i := max (a i) (b i)
  have hf i : 0 ≤ f i := le_min (ha _) (hb _)
  have hg i : 0 ≤ g i := (ha _).trans (le_max_left _ _)
  have hu : ∑ i, g i ≤ 2 := by
    have h := sum_le_sum (s := univ) fun i _ =>
      (show g i ≤ a i + b i from max_le (le_add_of_nonneg_right (hb _)) (le_add_of_nonneg_left (ha _)))
    rw [sum_add_distrib,na,nb] at h
    linarith
  have he (i) : √(a i*b i) = √(f i)*√(g i) := by
    rw [← sqrt_mul (hf _)]
    unfold f g
    rw [min_mul_max]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => √(f i)) (fun i => √(g i))
  simp only [sq_sqrt (hf _),sq_sqrt (hg _)] at h
  simp only [siteAffinity,he]
  exact h.trans ((mul_le_mul_of_nonneg_left hu (sum_nonneg fun i _ => hf i)).trans_eq (by rw [mul_comm]))

theorem product_affinity {a b : X → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    siteAffinity (fun z : Fin n → X => iidMass a z) (fun z => iidMass b z) =
      siteAffinity a b ^ n := by
  simp only [siteAffinity,iidMass,← prod_mul_distrib,sqrt_prod _ (fun _ _ =>
    mul_nonneg (ha _) (hb _))]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun i => √(a i*b i))]
  simp

/-- The quadratic affinity deficit holds, for example, for a finite positive
alphabet with uniformly Lipschitz square-root probabilities. -/
def Regular (A : ℝ → X → ℝ) (V : Set ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ v ∈ V, ∀ w ∈ V, 1-C*(v-w)^2 ≤ siteAffinity (A v) (A w)

theorem regular_of_bounds (ha : Sampling A V) {L : ℝ} (hl : 0 < L)
    (h : ∀ v ∈ V, ∀ w ∈ V, ∀ i, (√(A v i)-√(A w i))^2 ≤ L*(v-w)^2) :
    Regular A V := by
  refine ⟨1+Fintype.card X*L,by positivity,?_⟩
  intro v hv w hw
  have hh := sum_le_sum (s := univ) fun i _ => h v hv w hw i
  have he (i : X) : (√(A v i)-√(A w i))^2 = A v i + A w i - 2*√(A v i*A w i) := by
    rw [sub_sq,sq_sqrt ((ha v hv).1 _),sq_sqrt ((ha w hw).1 _),sqrt_mul ((ha v hv).1 _)]
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,(ha v hv).2,(ha w hw).2,
    sum_const,card_univ,nsmul_eq_mul] at hh
  unfold siteAffinity
  linarith only [hh,sq_nonneg (v-w),mul_nonneg (by positivity : 0 ≤ (Fintype.card X:ℝ)*L) (sq_nonneg (v-w))]

theorem affinity_power {x C d B : ℝ} (hc : 0 < C) (hd : 0 < d) (h : 2*C ≤ d)
    (hx : 1-C/d ≤ x) {n : ℕ} (hn : (n:ℝ) ≤ B*d) : exp (-(2*C*B)) ≤ x^n := by
  have ht : 0 ≤ C/d := by positivity
  have hu : C/d ≤ 1/2 := by rw [div_le_iff₀ hd]; linarith
  have he : exp (-(2*C/d)) ≤ x := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    have hx' : 1/2 ≤ x := by linarith
    have hh := mul_le_mul hx (add_one_le_exp (2*C/d)) (by positivity) (by linarith)
    rw [mul_div_assoc] at hh ⊢
    nlinarith [mul_le_mul_of_nonneg_left hu ht]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le he n)
  rw [← exp_nat_mul,exp_le_exp]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hn hc.le]

end
end RenewalQEC.Distance.Interval
