import RenewalQEC.GFactorRow

/-! # G.4–G.5. One-sided inequalities for independently rounded tables at half tilt -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor
noncomputable section
open Real Finset
open scoped Classical
variable {I J K H : Type} {v w q r t a : ℝ}

variable {P : Table I J} {Q : Table K H} {e : I → Bool} {f : K → Bool}
variable [Fintype J] [Fintype H]
variable {x y : Vec} {X : J → Vec} {Y : H → Vec} {d : J → ℝ} {g : H → ℝ}

def avg (d : J → ℝ) (X : J → Vec) (u : Mask 2) := ∑ i, d i * X i u
def rootAvg (d : J → ℝ) (X : J → Vec) (u : Mask 2) := ∑ i, d i * √(X i u)

theorem avg_nn (hd : ∀ i, 0 ≤ d i) (hx : ∀ i u, 0 ≤ X i u) (u : Mask 2) :
    0 ≤ avg d X u := sum_nonneg fun i _ => mul_nonneg (hd i) (hx i u)

theorem root_nn (hd : ∀ i, 0 ≤ d i) (X : J → Vec) (u : Mask 2) :
    0 ≤ rootAvg d X u := sum_nonneg fun i _ => mul_nonneg (hd i) (sqrt_nonneg _)

theorem below (hv : Valid v q r) (hw : Valid w q r)
    (hd : ∀ i, 0 ≤ d i) (hg : ∀ j, 0 ≤ g j)
    (hx : ∀ i u, 0 ≤ X i u) (hy : ∀ j u, 0 ≤ Y j u)
    (hl : ∀ u, (∑ i, d i) * avg d X u ≤ x u)
    (hr : ∀ u, (∑ j, g j) * avg g Y u ≤ y u) (n : ℕ) :
    (∑ i, ∑ j, d i*g j*value n v w q r (1/2) (X i) (Y j)) ≤ value n v w q r (1/2) x y := by
  let D := ∑ i, d i
  let G := ∑ j, g j
  have hp : 0 ≤ D := sum_nonneg fun i _ => hd i
  have hq : 0 ≤ G := sum_nonneg fun j _ => hg j
  have ht : (1/2:ℝ) ∈ rangeT := by norm_num [rangeT]
  let f := fun u => D*avg d X u
  let k := fun u => G*avg g Y u
  have hf : ∀ u, 0 ≤ f u := fun u => mul_nonneg hp (avg_nn hd hx u)
  have hk : ∀ u, 0 ≤ k u := fun u => mul_nonneg hq (avg_nn hg hy u)
  refine le_trans ?_ (value_mono hv hw ht n hf hk hl hr)
  have h1 := avg_nn hd hx
  have h2 := avg_nn hg hy
  unfold f k
  rw [value_scale hv hw _ _ h1 h2 hp hq]
  let c := fun z : J × H => d z.1*g z.2
  have hc (z) : 0 ≤ c z := mul_nonneg (hd _) (hg _)
  have he (u) : G*avg d X u = ∑ z, c z * X z.1 u := by
    rw [Fintype.sum_prod_type]
    simp only [c,← sum_mul,← mul_sum]
    unfold avg
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by change _ = d i*G*_;ring
  have hh (u) : D*avg g Y u = ∑ z, c z * Y z.2 u := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [c,← sum_mul]
    unfold avg
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by change _ = D*g j*_;ring
  have h := interpolate_lower hv hw ht hc (fun z => hx z.1) (fun z => hy z.2) he hh n
  rw [value_scale hv hw _ _ h1 h2 hq hp,Fintype.sum_prod_type] at h
  rwa [show Surface.weight (1/2) D G = Surface.weight (1/2) G D by
    rw [Surface.weight,Surface.weight,show (1:ℝ)-1/2=1/2 by norm_num,mul_comm]]

end
end RenewalQEC.Distance.Surface.Line.Grid.Factor
