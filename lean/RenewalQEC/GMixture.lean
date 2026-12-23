import RenewalQEC.GEdgeAffinity

/-! # G.5. Affinity comparison for arbitrary mixtures of bridge distributions -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


variable {I X : Type} [Fintype I] [Fintype X]

theorem cs_root {a b : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i, √(a i*b i) ≤ √((∑ i, a i)*(∑ i, b i)) := by
  have he := holder (by constructor <;> norm_num : (1/2:ℝ) ∈ Set.Icc 0 1) ha hb
  simp only [sqrt_mul (ha _),sqrt_mul (sum_nonneg fun i _ => ha i),sqrt_eq_rpow]
  simpa only [SuppG.moment,Surface.weight,show (1:ℝ)-1/2 = 1/2 by norm_num] using he

theorem mix_root {a b : I → ℝ} {f g : I → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, ∑ j, a i*b j*√(f i*g j)) ≤
      √((∑ i, a i)*(∑ i, b i))*√((∑ i, a i*f i)*(∑ i, b i*g i)) := by
  let u (z : I × I) := a z.1*b z.2*f z.1
  let v (z : I × I) := a z.1*b z.2*g z.2
  have hu : (∑ z, u z) = (∑ i, a i*f i)*(∑ i, b i) := by
    rw [Fintype.sum_prod_type,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold u; ring
  have hv : (∑ z, v z) = (∑ i, a i)*(∑ i, b i*g i) := by
    rw [Fintype.sum_prod_type,sum_mul_sum]
    simp only [v,mul_assoc]
  have h := cs_root (a := u) (b := v)
    (fun z => mul_nonneg (mul_nonneg (ha _) (hb _)) (hf _))
    (fun z => mul_nonneg (mul_nonneg (ha _) (hb _)) (hg _))
  rw [hu,hv,Fintype.sum_prod_type] at h
  rw [← sqrt_mul (mul_nonneg (sum_nonneg fun _ _ => ha _) (sum_nonneg fun _ _ => hb _))]
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold u v
    rw [mul_mul_mul_comm,← sq,sqrt_mul (sq_nonneg _),sqrt_sq (mul_nonneg (ha _) (hb _))]
  congr 1
  ring

theorem mix_lower {a b : I → ℝ} {f g : I → X → ℝ} {c : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hf : ∀ i x, 0 ≤ f i x) (hg : ∀ i x, 0 ≤ g i x)
    (ha' : 0 < ∑ i, a i) (hb' : 0 < ∑ i, b i)
    (hc : ∀ i j, c ≤ ∑ x, √(f i x*g j x)) :
    c*√((∑ i, a i)*(∑ i, b i)) ≤ ∑ x, √((∑ i, a i*f i x)*(∑ i, b i*g i x)) := by
  refine le_of_mul_le_mul_left ?_ (sqrt_pos.mpr (mul_pos ha' hb'))
  rw [← mul_assoc,mul_comm _ c,mul_assoc,← sq,sq_sqrt (mul_pos ha' hb').le,mul_sum
    (a := √((∑ i, a i)*(∑ i, b i)))]
  refine le_trans ?_ (sum_le_sum fun x _ => mix_root ha hb (fun i => hf i x) (fun i => hg i x))
  rw [sum_comm (s := (univ : Finset X)),sum_mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum,mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc i j) (mul_nonneg (ha i) (hb j))

end
end RenewalQEC.Distance.Surface.Line
