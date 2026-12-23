import RenewalQEC.GOppositeSecant

/-! # G.4. Growth rate of a finite nonnegative transition system -/
namespace RenewalQEC.Distance.Surface.Line.Grid
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
variable {v w q r t u a b c : ℝ}

structure Graph (I J : Type) where
  next : I → J → I
  coeff : ℝ → I → J → ℝ
  nn : ∀ t i j, 0 ≤ coeff t i j

namespace Graph
variable (G : Graph I J)

def step (t : ℝ) (z : I → ℝ) (i : I) := ∑ j, G.coeff t i j * z (G.next i j)
def walk (t : ℝ) : ℕ → I → ℝ
  | 0 => fun _ => 1
  | n+1 => G.step t (walk t n)

def bounds (t : ℝ) : Set ℝ := {a | 0 ≤ a ∧ ∃ C : ℝ, 0 < C ∧
    ∀ n i, G.walk t n i ≤ C*a^n}
def radius (t : ℝ) := sInf (G.bounds t)

omit [Fintype I] [Nonempty I] in
theorem monotone (t : ℝ) {x y : I → ℝ} (h : ∀ i, x i ≤ y i) (i : I) :
    G.step t x i ≤ G.step t y i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (G.nn t i j)

omit [Fintype I] [Nonempty I] in
theorem linear (t a : ℝ) (x : I → ℝ) (i : I) :
    G.step t (fun j => a * x j) i = a * G.step t x i := by
  unfold step; rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype I] [Nonempty I] in
theorem walk_nn (t : ℝ) (n : ℕ) (i : I) : 0 ≤ G.walk t n i := by
  induction n generalizing i with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk]; exact sum_nonneg fun j _ => mul_nonneg (G.nn _ _ _) (ih _)

theorem upper {z : I → ℝ} (hz : ∀ i, 0 < z i) (ha : 0 ≤ a)
    (h : ∀ i, G.step t z i ≤ a*z i) : a ∈ G.bounds t := by
  obtain ⟨l,_,hl⟩ := exists_min_image univ z univ_nonempty
  obtain ⟨k,_,hk⟩ := exists_max_image univ z univ_nonempty
  refine ⟨ha,z k/z l,div_pos (hz k) (hz l),fun n i => ?_⟩
  have he (n : ℕ) (i : I) : G.walk t n i ≤ (a^n/z l)*z i := by
    induction n generalizing i with
    | zero =>
      rw [walk,pow_zero,one_div,le_inv_mul_iff₀ (hz l),mul_one]; exact hl i (mem_univ i)
    | succ n ih =>
      rw [walk]
      refine (G.monotone t ih i).trans ?_
      rw [G.linear]
      refine (mul_le_mul_of_nonneg_left (h i) (div_nonneg (pow_nonneg ha _) (hz l).le)).trans_eq ?_
      rw [pow_succ]; ring
  exact (he _ i).trans ((mul_le_mul_of_nonneg_left (hk i (mem_univ i))
    (div_nonneg (pow_nonneg ha _) (hz l).le)).trans_eq (by ring))

theorem inhabited_bounds (t : ℝ) : (G.bounds t).Nonempty := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (G.step t (fun _ => 1)) univ_nonempty
  refine ⟨max 0 (G.step t (fun _ => 1) k),G.upper (z := fun _ => 1) (fun _ => one_pos)
    (le_max_left _ _) (fun i => ?_)⟩
  rw [mul_one]
  exact (hk i (mem_univ _)).trans (le_max_right _ _)

omit [Fintype I] [Nonempty I] in
theorem radius_le (h : a ∈ G.bounds t) : G.radius t ≤ a :=
  csInf_le ⟨0,fun _ hx => hx.1⟩ h

theorem nonnegative (t : ℝ) : 0 ≤ G.radius t :=
  le_csInf (G.inhabited_bounds t) fun _ hx => hx.1

end Graph
end
end RenewalQEC.Distance.Surface.Line.Grid
