import RenewalQEC.DistanceDecision

import Mathlib.Algebra.BigOperators.Fin

/-! # F.4. Finite transfer inequalities, with arbitrary observation spaces.
The weight vector certificate is the version used for the numerical test.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {Y I : Type*} [Fintype Y] [Fintype I]

def cross (A B : Y → Bool → ℝ) :=
  ∑ y, (Real.sqrt (A y false * B y true) + Real.sqrt (A y true * B y false))

/-- The class-risk version of the geometric mean bound. -/
theorem cross_oracle (A : Y → Bool → ℝ) (hA : ∀ y l, 0 ≤ A y l) :
    bayesRisk A ≤ cross A A := by
  rw [bayesRisk_bool]
  exact Finset.sum_le_sum fun y _ => (min_le_root (hA y false) (hA y true)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))

private theorem margin {u v x z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (hz : 0 ≤ z) (h : u+x ≤ v+z) :
    max u v - v ≤ Real.sqrt (u*z) ∧ max x z - z ≤ Real.sqrt (v*x) := by
  have h1 := min_le_root hu hz
  have h2 := min_le_root hv hx
  constructor
  · apply le_trans _ h1
    rw [sub_le_iff_le_add, ← min_add_add_right]
    apply le_min <;> apply max_le <;> linarith
  · apply le_trans _ h2
    rw [sub_le_iff_le_add, ← min_add_add_right]
    apply le_min <;> apply max_le <;> linarith

/-- A single decoder, chosen from normalized scores, pays at most the
cross-class affinity divided by the geometric mean of Bayes risks. -/
theorem cross_minimax (A B : Y → Bool → ℝ) (hA : ∀ y l, 0 ≤ A y l)
    (hB : ∀ y l, 0 ≤ B y l) (a : 0 < bayesRisk A) (b : 0 < bayesRisk B) :
    minimax A B ≤ cross A B / Real.sqrt (bayesRisk A * bayesRisk B) := by
  let U y i := A y i / bayesRisk A
  let V y i := B y i / bayesRisk B
  have hu (y i) : 0 ≤ U y i := div_nonneg (hA y i) a.le
  have hv (y i) : 0 ≤ V y i := div_nonneg (hB y i) b.le
  let d y := decide (U y false + V y false ≤ U y true + V y true)
  let D := deterministicDecoder d
  have recEq (W : Y → Bool → ℝ) (h : 0 < bayesRisk W) (y) :
      recordExcessRisk W D y / bayesRisk W =
        max (W y false / bayesRisk W) (W y true / bayesRisk W) - W y (d y)/bayesRisk W := by
    simp only [D, recordExcessRisk, deterministicDecoder, maxClassMass_bool]
    simp [sub_div, max_div_div_right h.le]
  have hrec (y) :
      recordExcessRisk A D y / bayesRisk A ≤
        Real.sqrt (U y false*V y true) + Real.sqrt (U y true*V y false) ∧
      recordExcessRisk B D y / bayesRisk B ≤
        Real.sqrt (U y false*V y true) + Real.sqrt (U y true*V y false) := by
    rw [recEq A a, recEq B b]
    change max (U y false) (U y true) - U y (d y) ≤ _ ∧
      max (V y false) (V y true) - V y (d y) ≤ _
    by_cases h : U y false + V y false ≤ U y true + V y true
    · have hm := margin (hu y false) (hu y true) (hv y false) (hv y true) h
      rw [show d y = true from decide_eq_true h]
      exact ⟨hm.1.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)),
        hm.2.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))⟩
    · have hm := margin (hu y true) (hu y false) (hv y true) (hv y false) (le_of_not_ge h)
      rw [show d y = false from decide_eq_false h, max_comm (U y false), max_comm (V y false)]
      exact ⟨hm.1.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)),
        hm.2.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))⟩
  have he : cross U V = cross A B / Real.sqrt (bayesRisk A * bayesRisk B) := by
    unfold cross U V
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [div_mul_div_comm, div_mul_div_comm, Real.sqrt_div (mul_nonneg (hA _ _) (hB _ _)),
      Real.sqrt_div (mul_nonneg (hA _ _) (hB _ _)), add_div]
  rw [← he]
  apply (minimax_le A B D a.le).2.trans
  unfold relative
  rw [excessRisk_eq_sum, excessRisk_eq_sum, Finset.sum_div, Finset.sum_div]
  exact max_le (Finset.sum_le_sum fun y _ => (hrec y).1)
    (Finset.sum_le_sum fun y _ => (hrec y).2)

/-- Path sum conditional on the initial state. Each edge includes
the destination's site weight. -/
def walk (L : I → I → ℝ) : ℕ → I → ℝ
  | 0, _ => 1
  | n+1, i => ∑ j, L i j * walk L n j

theorem walk_nonneg {L : I → I → ℝ} (h : ∀ i j, 0 ≤ L i j) (n : ℕ) (i : I) :
    0 ≤ walk L n i := by
  induction n generalizing i with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (h i j) (ih j)

/-- Finite weighted row test. No irreducibility or positive-entry assumption. -/
theorem walk_bound {L : I → I → ℝ} (h : ∀ i j, 0 ≤ L i j)
    {w : I → ℝ} {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (start : ∀ i, 1 ≤ c*w i) (step : ∀ i, ∑ j, L i j * w j ≤ r*w i)
    (n : ℕ) (i : I) : walk L n i ≤ c*r^n*w i := by
  induction n generalizing i with
  | zero => simpa [walk] using start i
  | succ n ih =>
    rw [walk]
    calc
      _ ≤ ∑ j, L i j * (c*r^n*w j) := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ih j) (h i j)
      _ = c*r^n * ∑ j, L i j * w j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ c*r^n * (r*w i) := mul_le_mul_of_nonneg_left (step i) (by positivity)
      _ = _ := by ring

theorem weighted_path_bound {L : I → I → ℝ} (h : ∀ i j, 0 ≤ L i j)
    {w H : I → ℝ} {c r : ℝ} (hH : ∀ i, 0 ≤ H i) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (start : ∀ i, 1 ≤ c*w i) (step : ∀ i, ∑ j, L i j * w j ≤ r*w i)
    (n : ℕ) : ∑ i, H i * walk L n i ≤ (∑ i, H i * w i)*c*r^n := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (walk_bound h hc hr start step n i)
    (hH i)).trans_eq (by ring)

/-- Convergence of the actual two-table minimax objective once the opposite-pair
sum and oracle floors have been reduced to a weighted row test. -/
theorem transfer_decay {Y : ℕ → Type} [∀ n, Fintype (Y n)]
    (A B : ∀ n, Y n → Bool → ℝ) (ha : ∀ n y i, 0 ≤ A n y i) (hb : ∀ n y i, 0 ≤ B n y i)
    {L : I → I → ℝ} (h : ∀ i j, 0 ≤ L i j) {H w : I → ℝ}
    {c r s : ℝ} (hH : ∀ i, 0 ≤ H i) (hc : 0 ≤ c) (hr : 0 ≤ r) (gap : r < s)
    (start : ∀ i, 1 ≤ c*w i) (step : ∀ i, ∑ j, L i j * w j ≤ r*w i)
    (pair : ∀ᶠ n in atTop, cross (A n) (B n) ≤ ∑ i, H i * walk L n i)
    (floor : ∀ᶠ n in atTop, s^n ≤ Real.sqrt (bayesRisk (A n) * bayesRisk (B n))) :
    Tendsto (fun n => minimax (A n) (B n)) atTop (𝓝 0) := by
  have hs := hr.trans_lt gap
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hs.le)
    ((div_lt_one hs).mpr gap)).const_mul ((∑ i, H i * w i)*c)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n =>
      (minimax_le _ (B n) (deterministicDecoder (fun _ => false)) (bayesRisk_nonneg (ha n))).1
  filter_upwards [pair, floor] with n hp hf
  have hpos := (pow_pos hs n).trans_le hf
  have hh := Real.sqrt_pos.mp hpos
  have a : 0 < bayesRisk (A n) := pos_of_mul_pos_left hh (bayesRisk_nonneg (hb n))
  have b : 0 < bayesRisk (B n) := pos_of_mul_pos_right hh a.le
  apply (cross_minimax _ _ (ha n) (hb n) a b).trans
  rw [div_pow, ← mul_div_assoc]
  have hu := hp.trans (weighted_path_bound h hH hc hr start step n)
  have hnn : 0 ≤ cross (A n) (B n) := by unfold cross; positivity
  exact div_le_div₀ (hnn.trans hu) hu (pow_pos hs n) hf

/-- Hamming edge weights give the factor (1+β)^K exactly, including β=0. -/
def edge {K : ℕ} (β : ℝ) (u v : Fin K → Bool) :=
  ∏ i, if u i = v i then (1:ℝ) else β

theorem edge_sum {K : ℕ} (β : ℝ) (u : Fin K → Bool) :
    ∑ v, edge β u v = (1+β)^K := by
  unfold edge
  rw [← Fintype.prod_sum (fun (i : Fin K) (j : Bool) => if u i = j then (1:ℝ) else β)]
  have hs (i : Fin K) : (∑ j : Bool, if u i = j then (1:ℝ) else β) = 1+β := by
    cases he : u i <;> simp [add_comm]
  simp_rw [hs]
  simp

theorem walk_edge_sum {K : ℕ} (β : ℝ) (n : ℕ) (u : Fin K → Bool) :
    walk (edge β) n u = ((1+β)^K)^n := by
  induction n generalizing u with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk]
    simp_rw [ih]
    rw [← Finset.sum_mul, edge_sum, pow_succ']

end
end RenewalQEC.Distance
