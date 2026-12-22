import RenewalQEC.GRiskRate

/-! # G.5. Exact logarithmic correction bounds before taking limits -/
namespace RenewalQEC.Distance.Comparison
noncomputable section
open Real Finset Filter Topology
variable {X : Type} [Fintype X]

def mass (A B : X → ℝ) := ∑ i, min (A i) (B i)

theorem rescale {A B : X → ℝ} (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    {a b : ℝ} (hp : 0 < a) (hq : 0 < b) :
    min a b*mass A B ≤ mass (fun i => a*A i) (fun i => b*B i) ∧
    mass (fun i => a*A i) (fun i => b*B i) ≤ max a b*mass A B := by
  unfold mass
  rw [mul_sum,mul_sum]
  constructor <;> refine sum_le_sum fun i _ => ?_
  · rw [mul_min_of_nonneg _ _ (le_min hp.le hq.le)]
    exact min_le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) (ha i))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (hb i))
  · rw [mul_min_of_nonneg _ _ (le_max_of_le_left hp.le)]
    exact min_le_min (mul_le_mul_of_nonneg_right (le_max_left _ _) (ha i))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hb i))

theorem corrections {A B : X → ℝ} (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (hm : 0 < mass A B) {Z a b : ℝ} (hz : 0 < Z) (hp : 0 < a) (hq : 0 < b) :
    let u := mass (fun i => a*A i) (fun i => b*B i)
    let k := log (Z/mass A B)
    log Z + min (log a) (log b) - k ≤ log u ∧
    log u ≤ log Z + max (log a) (log b) - k := by
  obtain ⟨hl,hu⟩ := rescale ha hb hp hq
  have hh := mul_pos (lt_min hp hq) hm
  have hn := (lt_max_of_lt_left hp : 0 < max a b)
  have h1 := log_le_log hh hl
  have h2 := log_le_log (hh.trans_le hl) hu
  rw [log_mul (lt_min hp hq).ne' hm.ne'] at h1
  rw [log_mul hn.ne' hm.ne'] at h2
  dsimp only
  rw [log_div hz.ne' hm.ne']
  rcases le_total a b with h|h
  · rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    rw [min_eq_left (log_le_log hp h),max_eq_right (log_le_log hp h)]
    constructor <;> linarith
  · rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    rw [min_eq_right (log_le_log hq h),max_eq_left (log_le_log hq h)]
    constructor <;> linarith

theorem correction_limit {Z U d a b k : ℕ → ℝ} {γ : ℝ}
    (hd : Tendsto d atTop atTop) (hp : ∀ i, 0 < d i) (hu : ∀ i, 0 < U i)
    (hz : Tendsto (fun i => log (Z i)/d i) atTop (𝓝 γ))
    (ha : Tendsto (fun i => a i/d i) atTop (𝓝 0))
    (hb : Tendsto (fun i => b i/d i) atTop (𝓝 0))
    (hk : Tendsto (fun i => k i/d i) atTop (𝓝 0))
    (h : ∀ i, log (Z i)+min (a i) (b i)-k i ≤ log (U i/2) ∧
        log (U i/2) ≤ log (Z i)+max (a i) (b i)-k i) :
    Tendsto (fun i => log (U i)/d i) atTop (𝓝 γ) := by
  have h2 := (tendsto_const_nhds (x := log 2)).div_atTop hd
  have hl := ((hz.add (ha.min hb)).sub hk).add h2
  have hh := ((hz.add (ha.max hb)).sub hk).add h2
  simp only [min_self,max_self,add_zero,sub_zero] at hl hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hh ?_ ?_ <;> intro i
  · have ht := (h i).1
    rw [log_div (hu i).ne' (by norm_num)] at ht
    simp only [min_div_div_right (hp i).le,← add_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (hp i).le
  · have ht := (h i).2
    rw [log_div (hu i).ne' (by norm_num)] at ht
    simp only [max_div_div_right (hp i).le,← add_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (hp i).le

end
end RenewalQEC.Distance.Comparison
