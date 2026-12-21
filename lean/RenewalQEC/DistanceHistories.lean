import RenewalQEC.DistanceMoments

/-! # F.4. Finite records, hidden histories and independent readout flips -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- A classical channel that depends only on the record cannot decrease
the oracle loss. The ideal observation can be arbitrarily informative. -/
theorem readout_floor (A : X → Bool → ℝ) (Q : X → Y → ℝ)
    (hq : ∀ x y, 0 ≤ Q x y) (hn : ∀ x, ∑ y, Q x y = 1) :
    bayesRisk A ≤ bayesRisk (fun y i => ∑ x, Q x y * A x i) := by
  rw [bayesRisk_bool, bayesRisk_bool]
  calc
    _ = ∑ y, ∑ x, Q x y * min (A x false) (A x true) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hn, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun y _ => le_min
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hq x y))
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hq x y))

/-- Hidden histories in a fixed record and class need not be unique. -/
theorem hidden_root (a : X → ℝ) (b : Z → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ z, 0 ≤ b z) :
    Real.sqrt ((∑ x, a x)*(∑ z, b z)) ≤ ∑ x, ∑ z, Real.sqrt (a x*b z) := by
  have h (f : X × Z → ℝ) (hf : ∀ i, 0 ≤ f i) :
      Real.sqrt (∑ i, f i) ≤ ∑ i, Real.sqrt (f i) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact fractional_sum (by norm_num) (by norm_num) f hf _
  have ht := h (fun x => a x.1*b x.2) (fun x => mul_nonneg (ha x.1) (hb x.2))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at ht
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact ht

def pairMass (A : Y → Bool → X → ℝ) (B : Y → Bool → Z → ℝ) :=
  ∑ y, ∑ i, ∑ x, ∑ z, Real.sqrt (A y i x * B y (!i) z)

theorem cross_histories (A : Y → Bool → X → ℝ) (B : Y → Bool → Z → ℝ)
    (ha : ∀ y i x, 0 ≤ A y i x) (hb : ∀ y i z, 0 ≤ B y i z) :
    cross (fun y i => ∑ x, A y i x) (fun y i => ∑ z, B y i z) ≤ pairMass A B := by
  apply Finset.sum_le_sum
  intro y _
  rw [Fintype.sum_bool, add_comm]
  exact add_le_add (hidden_root _ _ (ha y true) (hb y false))
    (hidden_root _ _ (ha y false) (hb y true))

def readout {K : ℕ} (q : ℝ) (u x : Mask K) :=
  ∏ i, if u i = x i then 1-q else q

/-- Marginalizing the readout bits gives the precise Hamming edge weight,
including equal masks and the noiseless case. -/
theorem readout_edge {K : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (u v : Mask K) :
    ∑ x, Real.sqrt (readout q u x * readout q v x) =
      edge (2*Real.sqrt (q*(1-q))) u v := by
  let p (a b : Bool) := if a = b then 1-q else q
  have hp (a b) : 0 ≤ p a b := by unfold p; split <;> linarith
  let f (i : Fin K) (b : Bool) := Real.sqrt (p (u i) b * p (v i) b)
  have hl (i : Fin K) :
      ∑ b, f i b = if u i = v i then (1:ℝ) else 2*Real.sqrt (q*(1-q)) := by
    cases hu : u i <;> cases hv : v i <;>
      simp [f, p, hu, hv, Real.sqrt_mul_self hq, Real.sqrt_mul_self (sub_nonneg.mpr hq'),
        mul_comm (1-q) q] <;> ring
  calc
    _ = ∑ x : Mask K, ∏ i, f i (x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [readout, readout, ← Finset.prod_mul_distrib, Real.sqrt_prod _ (fun i _ =>
        mul_nonneg (hp (u i) (x i)) (hp (v i) (x i)))]
    _ = _ := by rw [← Fintype.prod_sum f]; exact Finset.prod_congr rfl fun i _ => hl i

/-- Finite row-sum oracle estimate from the path expansion. -/
theorem oracle_paths {K n : ℕ} {β H : ℝ} {G : Mask K → ℝ}
    (hb : 0 ≤ β) (hh : 0 ≤ H) (hg : ∀ i, 0 ≤ G i) (hu : ∀ i, G i ≤ H)
    (A : Y → Bool → ℝ) (ha : ∀ y i, 0 ≤ A y i)
    (pairs : cross A A ≤ ∑ i, G i * walk (fun i j => edge β i j * G j) n i) :
    bayesRisk A ≤ (∑ i, G i) * (H*(1+β)^K)^n := by
  have h0 (i j : Mask K) : 0 ≤ edge β i j := by
    apply Finset.prod_nonneg
    intro k _
    split <;> positivity
  have hs (i : Mask K) :
      ∑ j, edge β i j * G j * 1 ≤ H*(1+β)^K*1 := by
    simp only [mul_one]
    rw [← edge_sum β i, mul_comm H, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j) (h0 i j)
  have ht := weighted_path_bound (L := fun i j => edge β i j * G j)
    (fun i j => mul_nonneg (h0 i j) (hg j)) hg (c := 1) (w := fun _ => 1) (by norm_num)
    (by positivity : 0 ≤ H*(1+β)^K) (by simp) hs n
  simpa using (cross_oracle A ha).trans (pairs.trans ht)

end
end RenewalQEC.Distance
