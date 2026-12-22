import RenewalQEC.IntervalTypes

/-! # Sharp central estimates and a binomial window lower bound -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset

theorem central_cap (n : ℕ) :
    √((n:ℝ)+1)*n.centralBinom ≤ (4:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ((n:ℝ)+1)*(n+1).centralBinom =
        2*(2*(n:ℝ)+1)*n.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hu : 2*(2*(n:ℝ)+1)*√((n:ℝ)+1+1) ≤ 4*((n:ℝ)+1)*√((n:ℝ)+1) := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0),
        mul_pow,mul_pow (4*_) (√_),sq_sqrt (by positivity),sq_sqrt (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    push_cast
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 4))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
    linarith [mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ n.centralBinom by positivity),
      congrArg (fun a => a * √((n:ℝ)+1+1)) h]

theorem choose_cap (n i : ℕ) :
    √((n:ℝ)+1) * (n.choose i:ℝ) ≤ 2*2^n := by
  obtain ⟨m,hm⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2,by omega⟩
  have ht : √((2:ℝ)*m+2) ≤ 2*√((m:ℝ)+1) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0),
      mul_pow (2:ℝ) (√_),sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc (j : ℕ) : ((2*m).choose j : ℝ) ≤ m.centralBinom :=
    by exact_mod_cast Nat.choose_le_centralBinom j m
  have he : (2:ℝ)^(2*m) = 4^m := by rw [pow_mul]; norm_num
  rcases hm with rfl | rfl
  · push_cast
    rw [he]
    refine (mul_le_mul ((sqrt_le_sqrt (by linarith :
      (2:ℝ)*m+1 ≤ 2*m+2)).trans ht) (hc i) (by positivity) (by positivity)).trans ?_
    linarith [central_cap m]
  · have hr : ((2*m+1).choose i : ℝ) ≤ 2*(m.centralBinom:ℝ) := by
      have h := central_max m i
      rw [Nrows,Nat.choose_succ_succ',Nat.cast_add] at h
      linarith [hc m,hc (m+1)]
    push_cast
    rw [pow_succ,he,show (2:ℝ)*m+1+1=2*m+2 by ring]
    refine (mul_le_mul ht hr (by positivity) (by positivity)).trans ?_
    linarith [central_cap m]

theorem peak_floor (n : ℕ) :
    (2:ℝ)^n ≤ 4*√((n:ℝ)+1)*n.choose (n/2) := by
  let m := n/2
  have hh : 2*m ≤ n := by unfold m; omega
  have h1 : (m.centralBinom:ℝ) ≤ n.choose (n/2) := by
    exact_mod_cast Nat.choose_le_choose m hh
  have h2 : √(4*(m:ℝ)+1) ≤ 2*√((n:ℝ)+1) := by
    have h3 : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0),
      mul_pow (2:ℝ) (√_),sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith
  have ht := (binomial m).trans (mul_le_mul h2 h1 (by positivity) (by positivity))
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show n ≤ 2*m+1 by unfold m; omega)).trans ?_
  rw [pow_succ,pow_mul,show (2:ℝ)^2=4 by norm_num]
  linarith

/-- Each step away from the middle loses at most an explicit exponential factor. -/
theorem local_step {n i : ℕ} {r : ℝ} (hi : i < n) (_hr : 0 ≤ r)
    (hh : (i:ℝ)+1 ≤ (1+r)*((n:ℝ)-i)) :
    (n.choose i:ℝ) ≤ exp r * n.choose (i+1) := by
  have h : (n.choose (i+1):ℝ)*((i:ℝ)+1) = (n.choose i:ℝ)*((n:ℝ)-i) := by
    rw [← Nat.cast_sub hi.le]
    exact_mod_cast Nat.choose_succ_right_eq n i
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (show (i:ℝ) < n by exact_mod_cast hi))
  rw [← h]
  have he : 1+r ≤ exp r := by linarith [add_one_le_exp r]
  rw [mul_comm (exp r),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right he
    (sub_nonneg.mpr (by exact_mod_cast hi.le)))) (by positivity)

theorem window_steps {n j : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hh : ∀ i : ℕ, n/2 ≤ i → i < n/2+j →
      i < n ∧ (i:ℝ)+1 ≤ (1+r)*((n:ℝ)-i)) :
    (n.choose (n/2):ℝ) ≤ exp (j*r)*n.choose (n/2+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hi,ht⟩ := hh (n/2+j) (by omega) (by omega)
    refine (ih (fun i h h' => hh i h (by omega))).trans ?_
    have he := mul_le_mul_of_nonneg_left (local_step hi hr ht) (exp_pos ((j:ℝ)*r)).le
    rw [Nat.cast_succ,add_mul,one_mul,exp_add,mul_assoc]
    exact he

theorem window_floor {n j : ℕ} {B : ℝ} (hn : 0 < n) (hj : (j:ℝ) ≤ B*√(n:ℝ))
    (hb : 1 ≤ B) (hu : 4*B ≤ √(n:ℝ)) :
    (2:ℝ)^n ≤ 4*exp (12*B^2)*√((n:ℝ)+1)*n.choose (n/2+j) := by
  have hB : 0 < B := by linarith
  have hs : 0 < √(n:ℝ) := by positivity
  have hn' := sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have ht : B*√(n:ℝ) ≤ (n:ℝ)/4 := by nlinarith
  have hw : (n.choose (n/2):ℝ) ≤ exp ((j:ℝ)*(12*B/√(n:ℝ)))*n.choose (n/2+j) := by
    apply window_steps (by positivity)
    intro i _ hi
    have hx : (i:ℝ) < ↑(n/2:ℕ)+(j:ℝ) := by exact_mod_cast hi
    have hy : (2:ℝ)*↑(n/2:ℕ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    have hn0 : (0:ℝ) < n := by positivity
    have hm : (n:ℝ)/4 ≤ (n:ℝ)-i := by linarith
    refine ⟨by exact_mod_cast (show (i:ℝ) < n by linarith),?_⟩
    have hq := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 12*B/√(n:ℝ))
    have he : 12*B/√(n:ℝ)*((n:ℝ)/4) = 3*B*√(n:ℝ) := by
      field_simp
      linarith
    rw [he] at hq
    nlinarith
  have he : (j:ℝ)*(12*B/√(n:ℝ)) ≤ 12*B^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_right hj hB.le]
  refine (peak_floor n).trans ?_
  have hc := hw.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (by positivity))
  linarith [mul_le_mul_of_nonneg_left hc (sqrt_nonneg ((n:ℝ)+1))]

end
end RenewalQEC.Distance.Interval
