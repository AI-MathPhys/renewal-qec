import RenewalQEC.GStability

/-! # G.3. A finite-sample quadratic exponential moment

The proof uses a shrinking coefficient at successive observations. This
bypasses both tail integration and asymptotic uniform integrability. -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset
variable {X : Type} [Fintype X] {μ f : X → ℝ}

theorem mgf (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hz : ∑ i, μ i*f i = 0) (hb : ∀ i, |f i| ≤ 1) (t : ℝ) :
    (∑ i, μ i*exp (t*f i)) ≤ exp (t^2) := by
  by_cases h : |t| ≤ 1
  · have hu (i : X) : exp (t*f i) ≤ (t^2+1)+t*f i := by
      have hh : |t*f i| ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hb i)
      have h1 := (abs_le.mp (abs_exp_sub_one_sub_id_le (hh.trans h))).2
      linarith [sq_le_sq.mpr hh]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hp i)).trans ?_
    simp only [mul_add, mul_one,sum_add_distrib,show ∀ i, μ i*(t*f i) = t*(μ i*f i)
      from fun i => by ring,← mul_sum,← sum_mul,hz,hn]
    linarith [add_one_le_exp (t^2)]
  · have hu (i : X) : exp (t*f i) ≤ exp (t^2) := by
      rw [exp_le_exp]
      refine (abs_test (hb i) (s := t)).trans ?_
      nlinarith [lt_of_not_ge h,sq_abs t]
    simpa only [← sum_mul,hn,one_mul] using
      sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hu i) (hp i)

def temp (N k : ℕ) : ℝ := 1/(8*((N:ℝ)+k))

theorem cooling {N : ℕ} (hN : 0 < N) (k : ℕ) :
    temp N (k+1)+4*temp N (k+1)^2 ≤ temp N k ∧ temp N (k+1) ≤ 1/N := by
  unfold temp
  push_cast
  constructor <;> field_simp <;> nlinarith [show (0:ℝ) < N by positivity,
    Nat.cast_nonneg (α := ℝ) k]

theorem quadratic_mgf (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hz : ∑ i, μ i*f i = 0) (hb : ∀ i, |f i| ≤ 1)
    {N : ℕ} (hN : 0 < N) (k : ℕ) :
    avg μ f k (fun s => exp (temp N k*s^2)) ≤ exp ((k:ℝ)/N) := by
  induction k with
  | zero => simp [avg,total,iidMass]
  | succ k ih =>
    let a := temp N (k+1)
    have ha : 0 ≤ a := by unfold a temp; positivity
    have h (s : ℝ) : (∑ i, μ i*exp (a*(s+f i)^2)) ≤
        exp (1/(N:ℝ))*exp (temp N k*s^2) := by
      calc
        _ ≤ exp (a+a*s^2) * ∑ i, μ i * exp (2*a*s*f i) := by
          rw [mul_sum]
          refine sum_le_sum fun i _ => ?_
          rw [mul_left_comm _ (μ i),← exp_add]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hp i)
          have hh : (f i)^2 ≤ 1 := by nlinarith [hb i,sq_abs (f i),abs_nonneg (f i)]
          linarith [mul_le_mul_of_nonneg_left hh ha]
        _ ≤ exp (a+a*s^2) * exp ((2*a*s)^2) :=
          mul_le_mul_of_nonneg_left (mgf hp hn hz hb _) (exp_pos _).le
        _ ≤ _ := by
          rw [← exp_add,← exp_add,exp_le_exp]
          obtain ⟨h1,h2⟩ := cooling hN k
          unfold a
          linarith only [h2,mul_le_mul_of_nonneg_right h1 (sq_nonneg s)]
    rw [step]
    refine (mono (n := k) (l := f) hp h).trans ?_
    rw [show avg μ f k (fun s => exp (1/(N:ℝ))*exp (temp N k*s^2)) =
      exp (1/(N:ℝ))*avg μ f k (fun s => exp (temp N k*s^2)) by
        rw [avg,avg,mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    refine (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq ?_
    rw [← exp_add,Nat.cast_add,Nat.cast_one,add_comm (k:ℝ),add_div]

theorem square_moment (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hz : ∑ i, μ i*f i = 0) (hb : ∀ i, |f i| ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    (∑ z : Fin N → X, iidMass μ z * exp ((total f z)^2/(16*N))) ≤ exp 1 := by
  have h := quadratic_mgf hp hn hz hb hN N
  rw [div_self (by positivity : (N:ℝ) ≠ 0)] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun x _ => by unfold temp; ring_nf

end
end RenewalQEC.Distance.SuppG
