import RenewalQEC.GStripProduct

/-! # G.5. An exponential bound for errors of the nearest-mean rule -/
namespace RenewalQEC.Distance.Surface.Square.Strip
noncomputable section
open Real Finset Methods.Patch Column
open scoped Classical
variable {m n : ℕ} {p v w q r : ℝ}

def bit (b : Bool) : ℝ := if b then 1 else 0
def total (x : Fin n → Bool) := ∑ i, bit (x i)

theorem centered {a t : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) :
    ∑ b, bern a b * exp (t*(bit b-a)) ≤ exp (t^2) := by
  have he (b : Bool) : exp (t*(bit b-a)) ≤ 1+t*(bit b-a)+t^2 := by
    have hw : |bit b-a| ≤ 1 := by
      cases b <;> simp only [bit,Bool.false_eq_true,if_false,ite_true,abs_le] <;>
        constructor <;> linarith [ha.1,ha.2]
    have hl : |t*(bit b-a)| ≤ |t| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hw
    have hs := sq_le_sq.mpr hl
    linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le (hl.trans ht))).2]
  refine (sum_le_sum (s := univ) fun b _ => mul_le_mul_of_nonneg_left (he b)
    (show 0 ≤ bern a b by cases b; exact sub_nonneg.mpr ha.2; exact ha.1)).trans ?_
  simp [bern,bit]
  linarith [add_one_le_exp (t^2)]

def oneTail (a t : ℝ) (x : Fin n → Bool) :=
  exp (t*(total x-n*a)-2*n*t^2)

theorem tail_sum {a t : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) (n : ℕ) :
    ∑ x : Fin n → Bool, trials n a x * oneTail a t x ≤ exp (-(t^2))^n := by
  have he (x : Fin n → Bool) :
      oneTail a t x = (∏ i, exp (t*(bit (x i)-a))) * exp (-2*n*t^2) := by
    rw [← exp_sum,← exp_add,← mul_sum,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    unfold oneTail total
    ring_nf
  simp only [he,← mul_assoc,← sum_mul,trials,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun b => bern a b * exp (t*(bit b-a))),
    prod_const,card_univ,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ (centered ha ht) n)
    (exp_pos _).le).trans_eq ?_
  · refine sum_nonneg fun b _ => mul_nonneg ?_ (exp_pos _).le
    cases b; exact sub_nonneg.mpr ha.2; exact ha.1
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
  ring_nf

theorem both_tails {a t : ℝ} (x : Fin n → Bool) (ht : 0 < t)
    (h : 2*n*t ≤ |total x-n*a|) :
    1 ≤ oneTail a t x + oneTail a (-t) x := by
  unfold oneTail
  rcases le_abs.mp h with he|he
  · refine (one_le_exp_iff.mpr ?_).trans (le_add_of_nonneg_right (exp_pos _).le)
    nlinarith [mul_le_mul_of_nonneg_left he ht.le]
  refine (one_le_exp_iff.mpr ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
  nlinarith [mul_le_mul_of_nonneg_left he ht.le]

end
end RenewalQEC.Distance.Surface.Square.Strip
