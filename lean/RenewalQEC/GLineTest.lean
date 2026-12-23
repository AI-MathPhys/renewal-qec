import RenewalQEC.GLineOverlap

/-! # G.4. Weighted tests are supermultiplicative up to one cut factor -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

variable {B C : ℝ}

theorem test_pos (hv : Valid v q r) (hw : Valid w q r) (n : ℕ) (a b : ℝ) :
    0 < test n v w q r a b :=
  sum_pos (fun _ _ => lt_min (mul_pos (exp_pos _) (F_pos hv _))
    (mul_pos (exp_pos _) (F_pos hw _))) univ_nonempty

theorem test_upper (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT)
    (n : ℕ) (a b : ℝ) :
    log (test n v w q r a b) ≤ normalized (fun t => log (H n v w q r t)) a b t := by
  have hu : test n v w q r a b ≤ exp (-(t*a+(1-t)*b))*H n v w q r t := by
    unfold test H
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    have ha := F_pos hv z
    have hb := F_pos hw (flip z)
    refine (between ht (mul_nonneg (exp_pos (-a)).le ha.le)
      (mul_nonneg (exp_pos (-b)).le hb.le)).1.trans_eq ?_
    rw [Surface.weight,mul_rpow (exp_pos _).le ha.le,mul_rpow (exp_pos _).le hb.le,
      rpow_def_of_pos (exp_pos _),rpow_def_of_pos (exp_pos _),log_exp,log_exp,
      mul_mul_mul_comm,← exp_add]
    ring_nf
  have hh := log_le_log (test_pos hv hw _ _ _) hu
  rw [log_mul (exp_pos _).ne' (H_pos hv hw n t).ne',log_exp] at hh
  simp only [normalized]
  linarith

theorem cut_sum (hv : Valid v q r) (hw : Valid w q r) (n k : ℕ) (B C : ℝ)
    (f : ℝ → ℝ → ℝ)
    (hf : ∀ a b c d, 0 ≤ a → 0 ≤ b → 4*q^2*a ≤ c → 4*q^2*b ≤ d →
      4*q^2*f a b ≤ f c d) :
    4*q^2*(∑ z : Word n, ∑ y : Word k, f (exp (-B)*(F v q r z*F v q r y))
      (exp (-C)*(F w q r (flip z)*F w q r (flip y)))) ≤
    ∑ u : Word (n+k), f (exp (-B)*F v q r u) (exp (-C)*F w q r (flip u)) := by
  rw [← (join n k).sum_comp (fun u => f (exp (-B)*F v q r u) (exp (-C)*F w q r (flip u))),
    Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  change _ ≤ f (exp (-B)*F v q r (Fin.append z y)) (exp (-C)*F w q r (flip (Fin.append z y)))
  rw [flip_append]
  refine hf _ _ _ _ (mul_nonneg (exp_pos _).le (mul_nonneg (F_pos hv _).le (F_pos hv _).le))
    (mul_nonneg (exp_pos _).le (mul_nonneg (F_pos hw _).le (F_pos hw _).le)) ?_ ?_
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (F_cut hv z y).1 (exp_pos _).le
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (F_cut hw _ _).1 (exp_pos _).le

theorem test_cut (hv : Valid v q r) (hw : Valid w q r) (n k : ℕ) (a b c d : ℝ) :
    4*q^2*(test n v w q r a b*test k v w q r c d) ≤ test (n+k) v w q r (a+c) (b+d) := by
  have he := cut_sum hv hw n k (a+c) (b+d) min (fun _ _ _ _ _ _ h h' => by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 4*q^2)]
    exact min_le_min h h')
  refine le_trans ?_ he
  unfold test
  rw [sum_mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => sum_le_sum fun y _ => ?_) (by positivity)
  have h1 := F_pos hv y
  have h2 := F_pos hw (flip y)
  have h3 := F_pos hv z
  have h4 := F_pos hw (flip z)
  rw [neg_add,neg_add,exp_add,exp_add,mul_mul_mul_comm (exp (-a)),mul_mul_mul_comm (exp (-b))]
  exact le_min (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (by positivity)
    (by positivity)) (by positivity)) (mul_le_mul (min_le_right _ _) (min_le_right _ _)
    (le_min (by positivity) (by positivity)) (by positivity))

end
end RenewalQEC.Distance.Surface.Line
