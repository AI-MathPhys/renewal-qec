import RenewalQEC.GChannel

/-! # G.5. A coupling inequality for exposed blocks, including both endpoints

Two nonnegative measures share a support on the space of paired trials.
On the successful event the two reported block indices agree. Sum first
on each fibre of that index, then use the full marginal block masses. -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset SuppG
variable {X Y : Type} [Fintype X] [Fintype Y] {t : ℝ}

def commonWeight (t a b : ℝ) := if 0 < a ∧ 0 < b then weight t a b else 0

theorem common_nonneg (t a b : ℝ) : 0 ≤ commonWeight t a b := by
  unfold commonWeight
  split
  · rename_i h
    exact mul_nonneg (rpow_nonneg h.1.le _) (rpow_nonneg h.2.le _)
  · exact le_rfl

theorem null_weight {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a ↔ 0 < b)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (h : ¬0 < a) : weight t a b = 0 := by
  have he := le_antisymm (not_lt.mp h) ha
  have hf := le_antisymm (not_lt.mp (mt hs.mpr h)) hb
  rcases ht.1.eq_or_lt with ht'|ht'
  · rw [← ht',weight,hf]; simp
  · rw [weight,he,zero_rpow ht'.ne',zero_mul]

theorem common_holder {a b : X → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hs : ∀ x, 0 < a x ↔ 0 < b x) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {A B : ℝ} (hl : ∑ x, a x ≤ A) (hr : ∑ x, b x ≤ B) :
    (∑ x, weight t (a x) (b x)) ≤ commonWeight t A B := by
  by_cases h : ∃ x, 0 < a x
  · obtain ⟨x,hx⟩ := h
    have h1 := hx.trans_le (single_le_sum (fun i _ => ha i) (mem_univ x))
    have h2 := ((hs x).mp hx).trans_le (single_le_sum (fun i _ => hb i) (mem_univ x))
    rw [commonWeight,if_pos ⟨h1.trans_le hl,h2.trans_le hr⟩]
    exact (holder ht ha hb).trans (mul_le_mul (rpow_le_rpow h1.le hl ht.1)
      (rpow_le_rpow h2.le hr (sub_nonneg.mpr ht.2)) (rpow_nonneg h2.le _)
      (rpow_nonneg (h1.le.trans hl) _))
  rw [sum_eq_zero fun x _ => null_weight (ha x) (hb x) (hs x) ht (fun hh => h ⟨x,hh⟩)]
  exact common_nonneg _ _ _

def bill [DecidableEq Y] (a : X → ℝ) (f : X → Y) (i : Y) :=
  ∑ x, if f x = i then a x else 0

theorem coupled_holder [DecidableEq Y] {a b : X → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hs : ∀ x, 0 < a x ↔ 0 < b x) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (E : X → Prop) [DecidablePred E] (f g : X → Y)
    (he : ∀ x, 0 < a x → E x → f x = g x) :
    (∑ x, if E x then weight t (a x) (b x) else 0) ≤
      ∑ i, commonWeight t (bill a f i) (bill b g i) := by
  let c (i : Y) (x : X) := if E x ∧ f x = i then a x else 0
  let d (i : Y) (x : X) := if E x ∧ f x = i then b x else 0
  have hx (i : Y) (x : X) : weight t (c i x) (d i x) =
      if f x = i then (if E x then weight t (a x) (b x) else 0) else 0 := by
    have hz : weight t 0 0 = 0 := null_weight le_rfl le_rfl Iff.rfl ht (lt_irrefl _)
    by_cases h : E x <;> by_cases h' : f x = i <;> simp [c,d,h,h',hz]
  have H (i : Y) : (∑ x, weight t (c i x) (d i x)) ≤
      commonWeight t (bill a f i) (bill b g i) := by
    refine common_holder (fun x => ite_nonneg (ha x) le_rfl)
      (fun x => ite_nonneg (hb x) le_rfl) ?_ ht ?_ ?_
    · intro x
      split
      · exact hs x
      · exact Iff.rfl
    · refine sum_le_sum fun x _ => ?_
      split
      · rename_i h
        rw [if_pos h.2]
      exact ite_nonneg (ha x) le_rfl
    · refine sum_le_sum fun x _ => ?_
      split
      · rename_i h
        by_cases hz : 0 < b x
        · rw [← he x ((hs x).mpr hz) h.1,if_pos h.2]
        exact (not_lt.mp hz).trans (ite_nonneg (hb x) le_rfl)
      exact ite_nonneg (hb x) le_rfl
  have hu := sum_le_sum (s := univ) fun i _ => H i
  simp only [hx] at hu
  rw [sum_comm] at hu
  simpa using hu

end
end RenewalQEC.Distance.Surface
