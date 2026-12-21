import RenewalQEC.DistanceTransfer

/-! # F.4. A four-state certificate at K=2, p=3/100 and q=1/10000

Index order is 1,2,4,7 (least significant bit first). The bounds below
use rational intervals for nonnegative square roots, not machine floats.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

def tiltWeight : Fin 4 → ℝ := ![0.13, 1, 0.13, 0.015]

def cross4 : Fin 4 → ℝ :=
  let e := Real.sqrt (0.9109*0.0075) + Real.sqrt (0.0291*0.9325)
      + Real.sqrt (0.0009*0.0075) + Real.sqrt (0.0291*0.0225)
  ![e, Real.sqrt (0.9109*0.03) + Real.sqrt (0.03*0.9325), e,
    Real.sqrt (0.0009*0.03) + Real.sqrt (0.03*0.0225)]

def upper4 : Fin 4 → ℝ := ![0.275571, 0.332567, 0.275571, 0.031178]

def mask4 : Fin 4 → Fin 2 → Bool := ![![true,true], ![false,true],
    ![false,false], ![true,false]]

def kernel4 (q : ℝ) (i j : Fin 4) :=
  edge (2*Real.sqrt (q*(1-q))) (mask4 i) (mask4 j) * cross4 j

theorem cross4_enclosure (j : Fin 4) : 0 ≤ cross4 j ∧ cross4 j ≤ upper4 j := by
  have a : Real.sqrt (0.9109*0.0075) ≤ 0.0826545 := Real.sqrt_le_iff.mpr (by norm_num)
  have b : Real.sqrt (0.0291*0.9325) ≤ 0.1647294 := Real.sqrt_le_iff.mpr (by norm_num)
  have c : Real.sqrt (0.0009*0.0075) ≤ 0.0025981 := Real.sqrt_le_iff.mpr (by norm_num)
  have d : Real.sqrt (0.0291*0.0225) ≤ 0.0255881 := Real.sqrt_le_iff.mpr (by norm_num)
  have e : Real.sqrt (0.9109*0.03) ≤ 0.1653089 := Real.sqrt_le_iff.mpr (by norm_num)
  have f : Real.sqrt (0.03*0.9325) ≤ 0.1672573 := Real.sqrt_le_iff.mpr (by norm_num)
  have g : Real.sqrt (0.0009*0.03) ≤ 0.0051962 := Real.sqrt_le_iff.mpr (by norm_num)
  have h : Real.sqrt (0.03*0.0225) ≤ 0.0259808 := Real.sqrt_le_iff.mpr (by norm_num)
  fin_cases j <;> simp [cross4, upper4] <;> constructor <;> first | positivity | linarith

theorem kernel4_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 0.0001) (i j : Fin 4) :
    0 ≤ kernel4 q i j ∧ kernel4 q i j ≤ edge 0.02 (mask4 i) (mask4 j)*upper4 j := by
  have ht : Real.sqrt (q*(1-q)) ≤ 0.01 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have h0 : 0 ≤ edge (2*Real.sqrt (q*(1-q))) (mask4 i) (mask4 j) := by
    apply Finset.prod_nonneg
    intro l _
    split <;> positivity
  have h1 : edge (2*Real.sqrt (q*(1-q))) (mask4 i) (mask4 j) ≤
      edge 0.02 (mask4 i) (mask4 j) := by
    apply Finset.prod_le_prod
    · intro l _; split <;> positivity
    · intro l _; split <;> linarith
  obtain ⟨hn,hu⟩ := cross4_enclosure j
  exact ⟨mul_nonneg h0 hn, mul_le_mul h1 hu hn (h0.trans h1)⟩

theorem kernel4_step {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 0.0001) (i : Fin 4) :
    ∑ j, kernel4 q i j * tiltWeight j ≤ 0.33401 * tiltWeight i := by
  calc
    _ ≤ ∑ j, edge 0.02 (mask4 i) (mask4 j)*upper4 j * tiltWeight j := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (kernel4_bound hq hq' i j).2 ?_
      fin_cases j <;> norm_num [tiltWeight]
    _ ≤ _ := by
      fin_cases i <;> norm_num [Fin.sum_univ_succ, tiltWeight, upper4,
        edge, mask4, Fin.prod_univ_two]

/-- Strictly more than the proposed denominator 0.33518 from just
the endpoint shift under A and the middle singleton under B. -/
theorem oracle4_lower :
    0.33518 < Real.sqrt ((2*(Real.sqrt (0.9109*0.0291) +
      Real.sqrt (0.0291*0.0009))) * (2*Real.sqrt (0.03*0.9325))) := by
  have ha : 0.1628102 ≤ Real.sqrt (0.9109*0.0291) := Real.le_sqrt_of_sq_le (by norm_num)
  have hb : 0.0051176 ≤ Real.sqrt (0.0291*0.0009) := Real.le_sqrt_of_sq_le (by norm_num)
  have hc : 0.1672572 ≤ Real.sqrt (0.03*0.9325) := Real.le_sqrt_of_sq_le (by norm_num)
  rw [← Real.sqrt_sq (show (0:ℝ) ≤ 0.33518 by norm_num)]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  have h := mul_le_mul (show 2*(0.1628102+0.0051176) ≤ 2*(Real.sqrt (0.9109*0.0291)
    + Real.sqrt (0.0291*0.0009)) by linarith) (show 2*0.1672572 ≤ 2*Real.sqrt (0.03*0.9325)
      by linarith) (by norm_num) (by positivity)
  linarith

/-- Checkable numerical contraction applied to a family of actual joint tables.
The two required history estimates are explicit premises. -/
theorem certified_decay {Y : ℕ → Type} [∀ n, Fintype (Y n)]
    (A B : ∀ n, Y n → Bool → ℝ) (ha : ∀ n y i, 0 ≤ A n y i) (hb : ∀ n y i, 0 ≤ B n y i)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 0.0001)
    (pair : ∀ᶠ n in atTop, cross (A n) (B n) ≤ ∑ i, cross4 i * walk (kernel4 q) n i)
    (floor : ∀ᶠ n in atTop, (0.33518:ℝ)^n ≤ Real.sqrt (bayesRisk (A n)*bayesRisk (B n))) :
    Tendsto (fun n => minimax (A n) (B n)) atTop (𝓝 0) := by
  refine transfer_decay A B ha hb (fun i j => (kernel4_bound hq hq' i j).1)
    (fun j => (cross4_enclosure j).1) (c := 67) (by norm_num)
    (by norm_num) (by norm_num) ?_ (kernel4_step hq hq') pair floor
  intro i; fin_cases i <;> norm_num [tiltWeight]

end
end RenewalQEC.Distance
