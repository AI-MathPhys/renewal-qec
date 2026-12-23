import RenewalQEC.GTiltResult

/-! # G.5. A centered rectangle of any height inside a padded ambient square -/
namespace RenewalQEC.Distance.Surface.Square.Rect
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m k : ℕ} {p v w q r t : ℝ}

def col (m k : ℕ) (j : Axis m) : Prop := m ≤ j.val+k ∧ j.val ≤ m+k

def meets (k : ℕ) (g : Gate m) := ∃ j : Axis m, col m k j ∧ bucket g.1 j = g.2

def fill (k : ℕ) (x z : Trial m) : Trial m :=
  (fun u => if col m k u.2 then x.1 u else z.1 u,
    fun a => if meets k a.1 then x.2 a else z.2 a)

def exchange (k : ℕ) (s : Pair m) : Pair m := (fill k s.1 s.2,fill k s.2 s.1)

theorem invol (k : ℕ) : Function.Involutive (@exchange m k) := by
  intro s
  refine Prod.ext (Prod.ext (funext fun u => ?_) (funext fun a => ?_))
    (Prod.ext (funext fun u => ?_) (funext fun a => ?_)) <;>
    simp only [exchange,fill] <;> split <;> rfl

theorem site_swap (k : ℕ) (x z : Trial m) (u : Pos m) (p v w r : ℝ) :
    localLaw p v r u ((fill k x z).1 u) * localLaw p w r u ((fill k z x).1 u) =
    localLaw p v r u (x.1 u) * localLaw p w r u (z.1 u) := by
  simp only [fill]
  split
  · rfl
  rename_i he
  have hn : u.2 ≠ center m := by
    intro h
    apply he
    rw [h]; unfold center col; simp
  simp only [localLaw,if_neg hn,mul_comm]

theorem invariant (k : ℕ) (x z : Trial m) (p v w q r : ℝ) :
    raw p v q r (fill k x z) * raw p w q r (fill k z x) =
    raw p v q r x * raw p w q r z := by
  unfold raw
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ u, localLaw p v r u (x.1 u)),
    ← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  refine congrArg₂ (· * ·) (prod_congr rfl fun u _ => site_swap _ _ _ _ _ _ _ _)
    (prod_congr rfl fun a _ => ?_)
  simp only [fill]
  split <;> first | rfl | exact mul_comm _ _

theorem fresh (k : ℕ) (f : Trial m → ℝ) :
    (∑ z, raw p w q r z * ∑ x, raw p v q r x * f (fill k x z)) =
    ∑ x, raw p v q r x * f x := by
  simp only [mul_sum]
  rw [sum_comm]
  trans ∑ s : Pair m, raw p v q r s.1 * raw p w q r s.2 * f s.1
  · rw [← Equiv.sum_comp (invol k).toPerm
      (fun s : Pair m => raw p v q r s.1 * raw p w q r s.2 * f s.1)]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro z _
    let s : Pair m := (x,z)
    change _ = raw p v q r (fill k s.1 s.2) * raw p w q r (fill k s.2 s.1) * _
    rw [invariant]
    change _ = raw p v q r x * raw p w q r z * f (fill k x z)
    ring
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul,← mul_sum,raw_one,mul_one]


end
end RenewalQEC.Distance.Surface.Square.Rect
