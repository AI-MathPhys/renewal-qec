import RenewalQEC.GRectFlux

/-! # G.5. Marginal domination after adding the common exterior -/
namespace RenewalQEC.Distance.Surface.Square.Rect
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m k : ℕ} {p v w q r t : ℝ}

variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y] [DecidableEq I]
variable {a b : X → ℝ} {d : Y → ℝ} {f g : X → I}

theorem lift (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, 0 ≤ d i)
    (h1 : ∑ i, d i = 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (L R : X → Y → I) (he : ∀ x y z, f x = g y → L x z = R y z)
    {P Q : I → ℝ}
    (hl : ∀ i, (∑ z, d z * ∑ x, a x * (if L x z = i then 1 else 0)) = P i)
    (hr : ∀ i, (∑ z, d z * ∑ y, b y * (if R y z = i then 1 else 0)) = Q i) :
    shared (bill a f) (bill b g) t ≤ shared P Q t := by
  let A := Match.left a b f g
  let B := Match.right a b f g
  let Z := Y × I × X × X
  let α := fun z : Z => d z.1 * A z.2
  let β := fun z : Z => d z.1 * B z.2
  have hu (i) : 0 ≤ A i :=
    mul_nonneg (Match.pair_nonneg ha hb f g i) (Match.bills ha f _)
  have hv (i) : 0 ≤ B i :=
    mul_nonneg (Match.pair_nonneg ha hb f g i) (Match.bills hb g _)
  let out := fun z : Z => L z.2.2.1 z.1
  have hx : shared (bill a f) (bill b g) t = ∑ z, Surface.weight t (α z) (β z) := by
    rw [← Match.lift_overlap ha hb f g ht,Fintype.sum_prod_type]
    simp only [α,β,Match.scale_weight ht (hd _) (hu _) (hv _),← mul_sum,← sum_mul,h1,one_mul]
    rfl
  have hy (i : I) : (∑ z, if out z = i then α z else 0) ≤ P i := by
    rw [← hl,Fintype.sum_prod_type]
    refine sum_le_sum fun z _ => ?_
    trans d z * ∑ j, A j * (if L j.2.1 z = i then 1 else 0)
    · simp [α,out,mul_sum]
    exact mul_le_mul_of_nonneg_left (Match.left_dom ha hb f g
      (fun x => if L x z = i then 1 else 0) (fun _ => ite_nonneg zero_le_one le_rfl)) (hd z)
  have hz (i : I) : (∑ z, if out z = i then β z else 0) ≤ Q i := by
    rw [← hr,Fintype.sum_prod_type]
    refine sum_le_sum fun z _ => ?_
    trans d z * ∑ j, B j * (if R j.2.2 z = i then 1 else 0)
    · rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      by_cases h : B j = 0
      · simp [β,h]
      obtain ⟨e₁,e₂,_⟩ := Match.active (mul_ne_zero_iff.mp h).1
      simp [out,β,he _ _ _ (e₁.trans e₂.symm)]
    exact mul_le_mul_of_nonneg_left (Match.right_dom ha hb f g
      (fun y => if R y z = i then 1 else 0) (fun _ => ite_nonneg zero_le_one le_rfl)) (hd z)
  rw [hx]
  have heq (z : Z) : 0 < α z ↔ 0 < β z := by
    rcases (hd z.1).eq_or_lt with h|h
    · simp [α,β,← h]
    simpa only [α,β,mul_pos_iff_of_pos_left h] using
      (show 0 < d z.1*A z.2 ↔ 0 < d z.1*B z.2 by
        rw [mul_pos_iff_of_pos_left h,mul_pos_iff_of_pos_left h]
        exact Match.pair_support ha hb f g _)
  have hh := sum_le_sum (s := univ) fun i _ => common_holder
    (fun z : Z => ite_nonneg (mul_nonneg (hd z.1) (hu z.2)) le_rfl)
    (fun z : Z => ite_nonneg (mul_nonneg (hd z.1) (hv z.2)) le_rfl)
    (fun z => by split; exact heq z;exact Iff.rfl) ht (hy i) (hz i)
  refine le_trans (le_of_eq ?_) hh
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have hw : Surface.weight t 0 0 = 0 := null_weight le_rfl le_rfl Iff.rfl ht (lt_irrefl _)
  simp only [apply_ite₂ (Surface.weight t),hw]
  simp [α,β]


end
end RenewalQEC.Distance.Surface.Square.Rect
