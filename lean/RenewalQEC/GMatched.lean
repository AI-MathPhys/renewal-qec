import RenewalQEC.GUp

/-! # G.5. Lifting a pair of report distributions to paired full trials

On each common report, draw two trials from their own conditional laws.
The same conditional product kernel is used on both sides. -/
namespace RenewalQEC.Distance.Surface.Match
noncomputable section
open Real Finset SuppG
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq I]

def cond (a : X → ℝ) (f : X → I) (i : I) (x : X) :=
  (if f x = i then a x else 0) / bill a f i

theorem cond_nn {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) (f : X → I) (i : I) (x : X) :
    0 ≤ cond a f i x := div_nonneg (ite_nonneg (ha x) le_rfl)
  (sum_nonneg fun _ _ => ite_nonneg (ha _) le_rfl)

theorem cond_total {a : X → ℝ} {f : X → I} {i : I} (h : 0 < bill a f i) :
    ∑ x, cond a f i x = 1 := by
  simp only [cond,← sum_div]
  exact div_self h.ne'

def density (a : X → ℝ) (b : Y → ℝ) (f : X → I) (g : Y → I)
    (z : I × X × Y) :=
  cond a f z.1 z.2.1 * cond b g z.1 z.2.2

def left (a : X → ℝ) (b : Y → ℝ) (f : X → I) (g : Y → I)
    (z : I × X × Y) := density a b f g z*bill a f z.1
def right (a : X → ℝ) (b : Y → ℝ) (f : X → I) (g : Y → I)
    (z : I × X × Y) := density a b f g z*bill b g z.1

variable {a : X → ℝ} {b : Y → ℝ} {f : X → I} {g : Y → I}

theorem positive_iff (ha : ∀ x, 0 ≤ a x) (f : X → I) (i : I) (x : X) :
    0 < cond a f i x ↔ f x = i ∧ 0 < a x := by
  by_cases he : f x = i
  · rw [cond,if_pos he,and_iff_right he]
    by_cases h : 0 < a x
    · have hh : 0 < bill a f i :=
        lt_of_lt_of_le (show 0 < if f x = i then a x else 0 by rw [if_pos he]; exact h)
          (single_le_sum (f := fun y => if f y = i then a y else 0)
            (fun y _ => ite_nonneg (ha y) le_rfl) (mem_univ x))
      exact div_pos_iff_of_pos_right hh
    simp [le_antisymm (not_lt.mp h) (ha x)]
  simp [cond,he]

theorem active {z : I × X × Y} (h : density a b f g z ≠ 0) :
    f z.2.1 = z.1 ∧ g z.2.2 = z.1 ∧ bill a f z.1 ≠ 0 ∧ bill b g z.1 ≠ 0 := by
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp h
  refine ⟨?_,?_,?_,?_⟩
  · by_contra hn; simp [cond,hn] at hx
  · by_contra hn; simp [cond,hn] at hy
  · by_contra hn; simp [cond,hn] at hx
  · by_contra hn; simp [cond,hn] at hy

theorem pair_nonneg (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) (f : X → I) (g : Y → I)
    (z : I × X × Y) : 0 ≤ density a b f g z :=
  mul_nonneg (cond_nn ha _ _ _) (cond_nn hb _ _ _)

theorem bills (ha : ∀ x, 0 ≤ a x) (f : X → I) (i : I) : 0 ≤ bill a f i :=
  sum_nonneg fun x _ => ite_nonneg (ha x) le_rfl

theorem pair_support (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) (f : X → I) (g : Y → I)
    (z : I × X × Y) : 0 < left a b f g z ↔ 0 < right a b f g z := by
  rcases (pair_nonneg ha hb f g z).eq_or_lt with h|h
  · simp [left,right,← h]
  obtain ⟨_,_,hx,hy⟩ := active h.ne'
  exact iff_of_true (mul_pos h (lt_of_le_of_ne (bills ha _ _) hx.symm))
    (mul_pos h (lt_of_le_of_ne (bills hb _ _) hy.symm))

end
end RenewalQEC.Distance.Surface.Match
