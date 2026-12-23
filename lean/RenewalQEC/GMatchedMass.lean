import RenewalQEC.GMatched

/-! # G.5. Marginal domination and preservation of the block overlap -/
namespace RenewalQEC.Distance.Surface.Match
noncomputable section
open Real Finset SuppG
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq I]
  {a : X → ℝ} {b : Y → ℝ} {f : X → I} {g : Y → I}

theorem cond_bound (ha : ∀ x, 0 ≤ a x) (f : X → I) (i : I) :
    (∑ x, cond a f i x) ≤ 1 := by
  rcases (bills ha f i).eq_or_lt with he|he
  · simp [cond,← he]
  · exact (cond_total he).le

variable [Fintype I]

theorem left_dom (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) (f : X → I) (g : Y → I)
    (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) :
    (∑ z, left a b f g z*u z.2.1) ≤ ∑ x, a x*u x := by
  have hx (i) (x) : cond a f i x*bill a f i ≤ (if f x = i then a x else 0) := by
    rw [cond]
    by_cases he : bill a f i = 0
    · rw [he,mul_zero]; exact ite_nonneg (ha x) le_rfl
    exact (div_mul_cancel₀ _ he).le
  rw [Fintype.sum_prod_type]
  trans ∑ i, ∑ x, (if f x = i then a x else 0)*u x
  · refine sum_le_sum fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun x _ => ?_
    simp only [left,density,← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (cond_nn ha _ _ _)
        (cond_bound hb g i)) (bills ha _ _)).trans (hx i x)) (hu x)
  · rw [sum_comm]; simp

theorem right_dom (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) (f : X → I) (g : Y → I)
    (u : Y → ℝ) (hu : ∀ y, 0 ≤ u y) :
    (∑ z, right a b f g z*u z.2.2) ≤ ∑ y, b y*u y := by
  refine le_trans (le_of_eq ?_) (left_dom hb ha g f u hu)
  refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm X Y)) _ _ ?_
  rintro ⟨i,x,y⟩
  change cond a f i x * cond b g i y * bill b g i * u y =
    cond b g i y * cond a f i x * bill b g i * u y
  rw [mul_comm (cond a f _ _)]

theorem scale_weight {t c x y : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : weight t (c*x) (c*y) = c*weight t x y := by
  rw [weight,weight,mul_rpow hc hx,mul_rpow hc hy,mul_mul_mul_comm,
    ← rpow_add_of_nonneg hc ht.1 (sub_nonneg.mpr ht.2),show t+(1-t)=1 by ring,rpow_one]

theorem lift_overlap (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) (f : X → I) (g : Y → I)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    moment (left a b f g) (right a b f g) t = shared (bill a f) (bill b g) t := by
  unfold moment shared
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have he (s : X × Y) :
      weight t (left a b f g (i,s)) (right a b f g (i,s)) =
        density a b f g (i,s)*weight t (bill a f i) (bill b g i) :=
    scale_weight ht (pair_nonneg ha hb _ _ _) (bills ha _ _) (bills hb _ _)
  change (∑ s : X × Y, weight t (left a b f g (i,s)) (right a b f g (i,s))) = _
  simp only [he,← sum_mul]
  rw [Fintype.sum_prod_type]
  simp only [density,← mul_sum,← sum_mul]
  rcases (bills ha f i).eq_or_lt with hx|hx
  · rw [commonWeight,if_neg (fun h => (not_lt.mpr hx.ge) h.1)]
    simp [cond,← hx]
  rcases (bills hb g i).eq_or_lt with hy|hy
  · rw [commonWeight,if_neg (fun h => (not_lt.mpr hy.ge) h.2)]
    simp [cond,← hy]
  rw [cond_total hx,cond_total hy,one_mul,one_mul,commonWeight,if_pos ⟨hx,hy⟩]

end
end RenewalQEC.Distance.Surface.Match
