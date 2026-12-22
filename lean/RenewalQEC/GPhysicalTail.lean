import RenewalQEC.GPathCover

/-! # G.5. A physical exponential disagreement tail under P1

Use well-separated path roots instead of a grid of coloured boxes. The
cost per selected path is polynomial in L times rho^L, with the same
strict sufficient condition rho < 1. -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter Topology
variable {p v w q r t : ℝ} {m n k : ℕ}

def penalty (x : ℝ) (L : ℕ) := 100*8^12*(L:ℝ)^14*x^L

theorem pick_length {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    ∃ n : ℕ, penalty x (2^n) ≤ exp (-1) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 14 hx hu).const_mul (100*8^12)
  rw [mul_zero] at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually_lt_const (exp_pos (-1)))
  exact ⟨N,le_trans (by unfold penalty; ring_nf; exact le_rfl)
    (hN (2^N) (Nat.lt_two_pow_self.le)).le⟩

theorem absorb (x : ℝ) (n k : ℕ) :
    (8:ℝ)^(4*((n+3)*k))*(100*(↑(2^n:ℕ):ℝ)^2*x^(2^n:ℕ))^k = penalty x (2^n)^k := by
  have he : (8:ℝ)^(4*(n+3)) = 8^12*(↑(2^n:ℕ):ℝ)^12 := by
    push_cast
    rw [show 4*(n+3) = 12 + 4*n by omega,pow_add,show (8:ℝ)=2^3 by norm_num,
      ← pow_mul,← pow_mul,← pow_mul]
    ring_nf
  rw [← mul_assoc,pow_mul,he,← mul_pow]
  unfold penalty
  congr 1
  ring

theorem exponential {d C a : ℝ} (hd : 1 ≤ d) (hk : (2*C+2)*d ≤ k)
    (ha : 0 ≤ a) (hu : a ≤ exp (-1)) :
    2*exp (2*C*d)*a^k ≤ exp (-d) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hu k) (by positivity :
    0 ≤ 2*exp (2*C*d))).trans ?_
  rw [← exp_nat_mul,mul_assoc,← exp_add]
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1])
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

theorem tail_raw (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hh : bulk p r < 1/2) (hk : side m ≤ k) (n : ℕ) :
    (∑ z : Out m × Pair m,
      if (2*side m+k)*(4*2^n+1)^2 < disagreements (coupled z.2)
      then tiltMass m p v w q r t z else 0) ≤
      2*exp (2*bound v w r*(side m:ℝ))*penalty (rho p r) (2^n)^k := by
  rw [← absorb,← mul_assoc]
  exact square_P6 h hw ht hh (fun x : ↥(witnessSet m (2^n) k) => x.val)
    (fun x => (witness_valid x).1) (fun x => (witness_valid x).2)
    (fun z => (2*side m+k)*(4*2^n+1)^2 < disagreements z)
    (fun _ hc hd => witness_cover hc hd) (dyadic_count hk n)

theorem physical_tail (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ∃ C : ℕ, ∀ m : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∑ z : Out m × Pair m, if C*side m < disagreements (coupled z.2)
        then tiltMass m p v w q r t z else 0) ≤ exp (-(side m:ℝ)) := by
  have hp : 0 ≤ rho p r := by unfold rho; positivity
  obtain ⟨n,hn⟩ := pick_length hp hr
  obtain ⟨a,ha⟩ := exists_nat_gt (2*bound v w r+2)
  have hb : 0 ≤ bound v w r := (ratio_nonneg h.recur hw h.late).trans (le_max_left _ _)
  have h1 : 1 ≤ a := by exact_mod_cast (show (1:ℝ) ≤ (a:ℝ) by linarith)
  refine ⟨(2+a)*(4*2^n+1)^2,fun m t ht => ?_⟩
  have hk : side m ≤ a*side m := by simpa using Nat.mul_le_mul_right (side m) h1
  have hd : (1:ℝ) ≤ (side m:ℝ) := by exact_mod_cast (show 1 ≤ side m by unfold side; omega)
  have he : (2+a)*(4*2^n+1)^2*side m = (2*side m+a*side m)*(4*2^n+1)^2 := by ring
  rw [he]
  refine (tail_raw h hw ht hh hk n).trans (exponential hd ?_ ?_ hn)
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right ha.le (by positivity)
  · unfold penalty; positivity

end
end RenewalQEC.Distance.Surface.Square
