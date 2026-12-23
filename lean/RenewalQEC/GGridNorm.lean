import RenewalQEC.GGridLower

/-! # G.4. Square-root interpolation on pairs of forward vectors -/
namespace RenewalQEC.Distance.Surface.Line.Grid
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ}
variable {v w q r t u a b c : ℝ}

variable {I X : Type} [Fintype I] [Fintype X]

theorem norm_mix {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {f : I → X → ℝ} {g : X → ℝ}
    (he : ∀ x, g x = ∑ i, d i * f i x) :
    √(∑ x, g x ^ 2) ≤ ∑ i, d i * √(∑ x, (f i x)^2) := by
  let c := √(∑ x, g x^2)
  have hn : 0 ≤ c := sqrt_nonneg _
  rcases hn.eq_or_lt with h|h
  · exact h.symm.le.trans (sum_nonneg fun i _ => mul_nonneg (hd i) (sqrt_nonneg _))
  apply le_of_mul_le_mul_right _ h
  change c*c ≤ _
  have hh : c*c = ∑ x, (∑ i, d i * f i x) * g x := by
    simp only [← he,← sq]
    exact sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  rw [hh]
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_mul_le_sqrt_mul_sqrt univ (f i) g) (hd _)

def paired (x y : Vec) (v w q r : ℝ) (z : Word n) (h : Hidden (n+1) × Hidden (n+1)) :=
  (√(x (h.1 0))*√(y (h.2 0))) * (√(factors v q r z h.1)*√(factors w q r (flip z) h.2))

theorem norm_paired (hv : Valid v q r) (hw : Valid w q r) (z : Word n)
    {x y : Vec} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    √(∑ h, paired x y v w q r z h ^ 2) =
      Surface.weight (1/2) (future v q r z x) (future w q r (flip z) y) := by
  unfold paired
  simp only [Fintype.sum_prod_type,mul_pow,sq_sqrt (hx _),sq_sqrt (hy _),
    sq_sqrt (factors_nn hv _ _),sq_sqrt (factors_nn hw _ _)]
  rw [Surface.weight,show (1:ℝ)-1/2=1/2 by norm_num,← sqrt_eq_rpow,← sqrt_eq_rpow,
    ← sqrt_mul (future_nn hv z hx)]
  unfold future
  rw [sum_mul_sum]
  congr 1
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  ring

theorem interpolate_upper (hv : Valid v q r) (hw : Valid w q r)
    {x y : Vec} {f g : I → Vec} {d : I → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hf : ∀ j i, 0 ≤ f j i) (hg : ∀ j i, 0 ≤ g j i)
    (he : ∀ i k, √(x i)*√(y k) = ∑ j, d j * (√(f j i)*√(g j k))) (n : ℕ) :
    value n v w q r (1/2) x y ≤ ∑ j, d j * value n v w q r (1/2) (f j) (g j) := by
  simp only [value,mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun z _ => ?_
  have hl (h) : paired x y v w q r z h =
      ∑ i, d i * paired (f i) (g i) v w q r z h := by
    unfold paired
    rw [he,sum_mul]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  have hh := norm_mix hd (f := fun j => paired (f j) (g j) v w q r z) hl
  simp only [norm_paired hv hw z hx hy,norm_paired hv hw z (hf _) (hg _)] at hh
  exact hh

end
end RenewalQEC.Distance.Surface.Line.Grid
