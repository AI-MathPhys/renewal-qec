import RenewalQEC.GCertificate

/-! # G.3. A score witness bounds all tilts at once -/
namespace RenewalQEC.Distance.OneRecord
noncomputable section
open Finset Real SuppG TwoRecords
variable {X : Type} [Fintype X] {μ f g a b : X → ℝ} {l t : ℝ}

theorem tilted_score (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (ha : ∀ i, μ i*exp (f i) ≤ a i) (hb : ∀ i, μ i*exp (g i) ≤ b i)
    (hf : l ≤ ∑ i, μ i*f i) (hg : l ≤ ∑ i, μ i*g i) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    exp l ≤ moment a b t := by
  let u i := t*f i+(1-t)*g i
  have hu : l ≤ ∑ i, μ i*u i := by
    simp only [u,mul_add,sum_add_distrib,mul_left_comm (μ _) t,mul_left_comm (μ _) (1-t),← mul_sum]
    linarith [mul_le_mul_of_nonneg_left hf ht.1,mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht.2)]
  calc
    _ ≤ ∑ i, μ i*((u i-l)+1)*exp l := by
      rw [← sum_mul]
      simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul,hn,one_mul]
      exact le_mul_of_one_le_left (exp_pos _).le (by linarith)
    _ ≤ moment a b t := by
      refine sum_le_sum fun i _ => ?_
      have hi := hp i
      have hx := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_one_le_exp (u i-l)) hi) (exp_pos l).le
      rw [mul_assoc _ (exp _) _,← exp_add,sub_add_cancel] at hx
      refine hx.trans ?_
      have hv := sub_nonneg.mpr ht.2
      have h1 := mul_le_mul (rpow_le_rpow (by positivity) (ha i) ht.1)
        (rpow_le_rpow (by positivity) (hb i) hv) (by positivity)
        (rpow_nonneg (le_trans (by positivity) (ha i)) _)
      rw [mul_rpow hi (exp_pos _).le,mul_rpow hi (exp_pos _).le,mul_mul_mul_comm,
        ← rpow_add_of_nonneg hi ht.1 hv,show t+(1-t)=1 by ring,rpow_one,
        ← exp_mul,← exp_mul,← exp_add,mul_comm (f i),mul_comm (g i)] at h1
      exact h1

theorem base_floor : exp 0.00046 ≤ pairBase 2 0.03 0.03 0.10 := by
  obtain ⟨t,ht,he,_⟩ := pair_min model (interiorJ leftJ) (interiorJ rightJ)
  rw [← he]
  exact tilted_score witness_nn witness_one left_site right_site left_mean right_mean
    ⟨ht.1.le,ht.2.le⟩

end
end RenewalQEC.Distance.OneRecord
