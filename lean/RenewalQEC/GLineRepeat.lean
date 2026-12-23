import RenewalQEC.GLineTest

/-! # G.4. Repeating identical blocks, paying only for the joins -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


def copies (k : ℕ) (v w q r B C : ℝ) (j : ℕ) :=
  ∑ z : Fin j → Word k, min (exp (-B)*Match.product (fun _ => @F k v q r) z)
    (exp (-C)*Match.product (fun _ : Fin j => fun x : Word k => F w q r (flip x)) z)

theorem repeat_test (hv : Valid v q r) (hw : Valid w q r) (k j : ℕ) (B C : ℝ) :
    (4*q^2)^j*copies k v w q r B C j ≤ test (k*j) v w q r B C := by
  induction j generalizing B C with
  | zero =>
    simp [copies,test,Match.product,F,weight,Hidden,Word]
  | succ j ih =>
    have he := cut_sum hv hw k (k*j) B C min (fun _ _ _ _ _ _ h h' => by
      rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 4*q^2)]
      exact min_le_min h h')
    rw [Nat.mul_succ,Nat.add_comm (k*j) k]
    refine le_trans ?_ he
    rw [pow_succ',mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold copies
    rw [← (Fin.consEquiv (n := j) (fun _ => Word k)).sum_comp,Fintype.sum_prod_type,mul_sum]
    refine sum_le_sum fun z _ => ?_
    have hl : exp (-(B-log (F v q r z))) = exp (-B)*F v q r z := by
      rw [neg_sub,sub_eq_neg_add,exp_add,exp_log (F_pos hv _)]
    have hr : exp (-(C-log (F w q r (flip z)))) = exp (-C)*F w q r (flip z) := by
      rw [neg_sub,sub_eq_neg_add,exp_add,exp_log (F_pos hw _)]
    have hi := ih (B-log (F v q r z)) (C-log (F w q r (flip z)))
    unfold copies test at hi
    simp only [hl,hr,mul_assoc] at hi
    refine Eq.trans_le ?_ hi
    refine congrArg (_ * ·) (sum_congr rfl fun x _ => ?_)
    change min (exp (-B)*(∏ i : Fin (j+1), F v q r ((Fin.cons z x : Fin (j+1) → Word k) i)))
      (exp (-C)*(∏ i : Fin (j+1), F w q r (flip ((Fin.cons z x : Fin (j+1) → Word k) i)))) = _
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Match.product]

theorem shared_H (hv : Valid v q r) (hw : Valid w q r) (n : ℕ) (t : ℝ) :
    shared (@F n v q r) (fun z => F w q r (flip z)) t = H n v w q r t := by
  refine sum_congr rfl fun z _ => ?_
  exact if_pos ⟨F_pos hv z,F_pos hw _⟩

theorem H_cont (hv : Valid v q r) (hw : Valid w q r) (n : ℕ) :
    Continuous (fun t => log (H n v w q r t)) := by
  simp only [← shared_H hv hw]
  exact shared_log_cont (t := 0) (by rw [shared_H hv hw]; exact H_pos hv hw _ _)

end
end RenewalQEC.Distance.Surface.Line
