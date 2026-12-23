import RenewalQEC.GProject

/-! # G.5. Cost of setting selected coordinates to prescribed values -/
namespace RenewalQEC.Distance.Surface.Match
noncomputable section
open Real Finset
open scoped Classical
variable {I J X : Type}

structure Wire (I J X : Type) where
  src : J → I
  distinct : Function.Injective src
  fixAt : J → Option X

def Wire.run (w : Wire I J X) (x : I → X) : J → X :=
  fun j => (w.fixAt j).getD (x (w.src j))

def Wire.legal (w : Wire I J X) (A : I → X → ℝ) (B : J → X → ℝ) (c : ℝ) : Prop :=
  (∀ j, w.fixAt j = none → A (w.src j) = B j) ∧
  (∀ j z, w.fixAt j = some z → c ≤ B j z)

variable [Fintype I] [Fintype J] [Fintype X] [DecidableEq I] [DecidableEq J]

def Wire.pins (w : Wire I J X) := (univ.filter fun j => (w.fixAt j).isSome).card

theorem Wire.dom (w : Wire I J X) {A : I → X → ℝ} {B : J → X → ℝ}
    (ha : ∀ i, ∑ x, A i x = 1) (han : ∀ i x, 0 ≤ A i x) (hb : ∀ j x, 0 ≤ B j x)
    {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (hl : w.legal A B c)
    {N : ℕ} (hn : w.pins ≤ N) (f : (J → X) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    c^N * (∑ x, product A x * f (w.run x)) ≤ ∑ y, product B y * f y := by
  let k (j : J) := if (w.fixAt j).isSome then c else 1
  have eq : (∏ j, k j) = c^w.pins := by
    simp only [k,← prod_filter,prod_const,Wire.pins]
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one hc.1 hc.2 hn).trans eq.ge)
    (sum_nonneg (fun x _ => mul_nonneg (product_nn han x) (hf _)))).trans ?_
  refine sample_dom ha han hb w.src w.distinct (fun j z => (w.fixAt j).getD z)
    k (fun _ => ite_nonneg hc.1 zero_le_one) ?_ f hf
  intro j y
  cases he : w.fixAt j with
  | none => simp [k,he,hl.1 _ he]
  | some z =>
    by_cases hy : z = y
    · subst z
      simpa [k,he,ha] using hl.2 j y he
    simpa [k,he,hy] using hb j y

end
end RenewalQEC.Distance.Surface.Match
