import RenewalQEC.GProbe
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # G.3. Tails and weighted moments of the calibration error -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter Topology SuppG
variable {X : Type} [Fintype X] {A : ℝ → X → ℝ} {K N m : ℕ}
variable {L p v s C : ℝ} {V : Set ℝ}

def estimatePower (L : ℝ) := 1/(32*L^2)

def Accurate (A : ℝ → X → ℝ) (L v : ℝ) (est : (Fin N → X) → ℝ) :=
  ∃ f : X → ℝ, (∀ i, |f i| ≤ 1) ∧ (∑ i, A v i*f i = 0) ∧
    ∀ x, |v-est x| ≤ L*|SuppG.total f x|/N

theorem small_mgf (hL : 0 < L) (hN : 0 < N)
    {est : (Fin N → X) → ℝ} (h : Accurate A L v est)
    (hp : ∀ i, 0 ≤ A v i) (hn : ∑ i, A v i = 1) :
    (∑ x, iidMass (A v) x * exp (estimatePower L*N*(v-est x)^2)) ≤ 2 := by
  obtain ⟨f,hb,hz,he⟩ := h
  have ha : ∑ x : Fin N → X, iidMass (A v) x = 1 := by
    have hs : Sampling A {v} := by simpa [Sampling] using And.intro hp hn
    exact (hs.samples_ok N v rfl).2
  have hh := square_moment hp hn hz hb hN
  calc
    _ ≤ ∑ x : Fin N → X, (iidMass (A v) x + iidMass (A v) x *
        exp ((SuppG.total f x)^2/(16*N)))/2 := by
      refine sum_le_sum fun x _ => ?_
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (he x) 2
      rw [sq_abs,div_pow,mul_pow,sq_abs] at h1
      have h2 : estimatePower L*N*(v-est x)^2 ≤ (SuppG.total f x)^2/(32*N) := by
        unfold estimatePower
        refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1/(32*L^2)*N)).trans_eq ?_
        field_simp
      have h3 : exp ((SuppG.total f x)^2/(32*N))^2 = exp ((SuppG.total f x)^2/(16*N)) := by
        rw [sq,← exp_add]; congr 1; ring
      rw [← mul_one_add, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => hp _)
      exact (exp_le_exp.mpr h2).trans (by
        nlinarith [sq_nonneg (exp ((SuppG.total f x)^2/(32*N))-1)])
    _ ≤ _ := by rw [← sum_div,sum_add_distrib,ha]; linarith [exp_one_lt_d9]

theorem tail_mgf (hL : 0 < L) (hN : 0 < N)
    {est : (Fin N → X) → ℝ} (h : Accurate A L v est)
    (hp : ∀ i, 0 ≤ A v i) (hn : ∑ i, A v i = 1) (hs : 0 ≤ s) :
    (∑ x with s < |v-est x|, iidMass (A v) x) ≤
      2*exp (-(estimatePower L*N*s^2)) := by
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),sum_mul]
  refine le_trans ?_ (small_mgf hL hN h hp hn)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => s < |v-est x|) univ)
    (fun x _ _ => mul_nonneg (prod_nonneg fun _ _ => hp _) (exp_pos _).le))
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (prod_nonneg fun _ _ => hp _)
  have ht := pow_le_pow_left₀ hs (mem_filter.mp hx).2.le 2
  rw [sq_abs] at ht
  exact mul_le_mul_of_nonneg_left ht (by unfold estimatePower; positivity)

end
end RenewalQEC.Distance.Interval
