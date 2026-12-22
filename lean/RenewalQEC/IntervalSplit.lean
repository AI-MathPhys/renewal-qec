import RenewalQEC.IntervalOracle
import RenewalQEC.IntervalMoving

/-! # Finite binomial averaging and concentration -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset

def mass (q : ℝ) (a b : ℕ) := q^a*(1-q)^b

def avg (n : ℕ) (q : ℝ) (f : ℕ → ℕ → ℝ) :=
  split n fun a b => mass q a b * f a b

theorem avg_step (n : ℕ) (q : ℝ) (f : ℕ → ℕ → ℝ) :
    avg (n+1) q f = (1-q)*avg n q (fun i j => f i (j+1)) +
      q*avg n q (fun i j => f (i+1) j) := by
  rw [avg,split_step]
  unfold avg split mass
  rw [mul_sum,mul_sum]
  congr 1 <;> refine sum_congr rfl fun _ _ => ?_ <;> ring

theorem avg_one (n : ℕ) (q : ℝ) : avg n q (fun _ _ => 1) = 1 := by
  simp only [avg,mass,mul_one,bin_sum,add_sub_cancel,one_pow]

def center (q : ℝ) (i j : ℕ) : ℝ := i*(1-q)-j*q

theorem centered_avg (n : ℕ) (q x : ℝ) :
    avg n q (fun i j => (center q i j+x)^2) = n*q*(1-q)+x^2 := by
  induction n generalizing x with
  | zero => simp [avg,split,center,mass]
  | succ n ih =>
    rw [avg_step]
    have hr (i j : ℕ) : center q i (j+1)+x = center q i j+(x-q) := by
      unfold center; push_cast; ring
    have hl (i j : ℕ) : center q (i+1) j+x = center q i j+(x+1-q) := by
      unfold center; push_cast; ring
    simp only [hl,hr,ih]
    push_cast
    ring

theorem avg_lower {n : ℕ} {q c : ℝ} (hn : 0 < n)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hc : 0 < c) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i j, i+j=n → 0 ≤ f i j)
    (hl : ∀ i j, i+j=n → |center q i j| ≤ √(n:ℝ) → c ≤ f i j) :
    c/2 ≤ avg n q f := by
  have hp := hq.1
  have ht := sub_pos.mpr hq.2
  have hs : 0 < (n:ℝ) := by positivity
  have h : c*n*avg n q (fun _ _ => 1) ≤
      n*avg n q f + c*avg n q (fun i j => (center q i j+0)^2) := by
    unfold avg split
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have he := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
    have hu : c*n ≤ (n:ℝ)*f i (n-i)+c*(center q i (n-i)+0)^2 := by
      by_cases h : |center q i (n-i)| ≤ √(n:ℝ)
      · nlinarith [mul_le_mul_of_nonneg_left (hl _ _ he h) hs.le,
          mul_nonneg hc.le (sq_nonneg (center q i (n-i)))]
      have h' := (sqrt_lt hs.le (abs_nonneg (center q i (n-i)))).mp (lt_of_not_ge h)
      rw [sq_abs] at h'
      nlinarith [mul_nonneg hs.le (hf _ _ he)]
    have hw : 0 ≤ (n.choose i:ℝ)*mass q i (n-i) := by unfold mass; positivity
    linarith only [mul_le_mul_of_nonneg_left hu hw]
  rw [avg_one,centered_avg] at h
  apply le_of_mul_le_mul_left _ hs
  linarith [mul_pos hc hs,mul_nonneg (mul_pos hc hs).le (sq_nonneg (q-1/2))]

theorem avg_scale (n : ℕ) (q : ℝ) (f : ℕ → ℕ → ℝ) (c : ℝ) :
    avg n q (fun i j => c*f i j) = c*avg n q f := by
  unfold avg split
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem split_swap (k j : ℕ) (f : Counts → ℝ) :
    block k j f = split j fun c d => split k fun a b => f (a,b,c,d) := by
  unfold block split
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

theorem block_lower {k j : ℕ} {f : Counts → ℝ} {c : ℝ} (_h : 0 < c)
    (hf : ∀ r, 0 ≤ f r)
    (s : Finset ℕ) (hs : ∀ t ∈ s, t ≤ j)
    (hg : ∀ t ∈ s, ∃ i ≤ k, c ≤ (j.choose t:ℝ)*k.choose i*f (i,k-i,t,j-t)) :
    s.card*c ≤ block k j f := by
  rw [split_swap,split,← nsmul_eq_mul,← sum_const]
  unfold split
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := s)
    (fun t ht => mem_range.mpr (Nat.lt_succ_of_le (hs t ht)))
    (fun _ _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => mul_nonneg (by positivity) (hf _))))
  refine sum_le_sum fun t ht => ?_
  obtain ⟨i,hi,hr⟩ := hg t ht
  rw [mul_assoc] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (single_le_sum (f := fun a =>
    (k.choose a:ℝ)*f (a,k-a,t,j-t)) (fun _ _ => mul_nonneg (by positivity) (hf _))
    (mem_range.mpr (Nat.lt_succ_of_le hi))) (by positivity))

end
end RenewalQEC.Distance.Interval
