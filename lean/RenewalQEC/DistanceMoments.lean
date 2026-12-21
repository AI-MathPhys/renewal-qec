import RenewalQEC.DistanceTransfer
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # F.4. Fractional moments for noisy explanations

Index an even-shift path by its initial cumulative mask and the n successive
mask differences. The local state map is arbitrary. This includes cumulative
XOR, and avoids imposing independence on shifts along one explanation.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {X I : Type*} [Fintype X] {n K : ℕ}

theorem fractional_sum {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Finset I) :
    (∑ i ∈ s, f i)^t ≤ ∑ i ∈ s, (f i)^t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow ht.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h := NNReal.rpow_add_le_add_rpow (⟨f a,hf a⟩)
      (⟨∑ i ∈ s, f i, Finset.sum_nonneg (fun i _ => hf i)⟩) ht.le ht'
    have h' := NNReal.coe_le_coe.mpr h
    simp only [NNReal.coe_rpow, NNReal.coe_add] at h'
    exact h'.trans (add_le_add le_rfl ih)

theorem fractional_product {t : ℝ} (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Finset I) :
    (∏ i ∈ s, f i)^t = ∏ i ∈ s, (f i)^t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a) (Finset.prod_nonneg fun i _ => hf i), ih]

def iidMass (ν : X → ℝ) (x : Fin n → X) := ∏ i, ν (x i)

/-- Factorization for a fixed, possibly inhomogeneous shift path. -/
theorem iid_moment {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x)
    {R : X → I → ℝ} (hR : ∀ x i, 0 ≤ R x i) {m t : ℝ}
    (hm : ∀ i, ∑ x, ν x * (R x i)^t ≤ m) (u : Fin n → I) :
    ∑ x : Fin n → X, iidMass ν x * (∏ i, R (x i) (u i))^t ≤ m^n := by
  let g := fun (i : Fin n) (x : X) => ν x * (R x (u i))^t
  calc
    _ = ∑ x : Fin n → X, ∏ i, g i (x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [fractional_product _ (fun i => hR (x i) (u i)), iidMass, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∑ x, g i x := (Fintype.prod_sum g).symm
    _ ≤ ∏ _i : Fin n, m := Finset.prod_le_prod
      (fun i _ => Finset.sum_nonneg fun x _ =>
        mul_nonneg (hν x) (Real.rpow_nonneg (hR x (u i)) _)) (fun i _ => hm (u i))
    _ = _ := by simp

abbrev Mask (K : ℕ) := Fin K → Bool
abbrev PathData (K n : ℕ) := Mask K × (Fin n → Mask K)

def pathCost (b : ℝ) (z : PathData K n) := ∏ j, edge b (fun _ => false) (z.2 j)

theorem cost_nonneg {b : ℝ} (hb : 0 ≤ b) (z : PathData K n) : 0 ≤ pathCost b z := by
  apply Finset.prod_nonneg
  intro j _
  apply Finset.prod_nonneg
  intro i _
  split <;> positivity

theorem path_partition {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    ∑ z : PathData K n, (pathCost b z)^t = (2:ℝ)^K * ((1+b^t)^K)^n := by
  have he (u : Mask K) : (edge b (fun _ => false) u)^t = edge (b^t) (fun _ => false) u := by
    unfold edge
    rw [fractional_product _ (by intro i; split <;> positivity)]
    refine Finset.prod_congr rfl fun i _ => ?_
    split <;> simp
  let g := fun (_ : Fin n) => edge (K := K) (b^t) (fun _ => false)
  have hw (z : PathData K n) : (pathCost b z)^t = ∏ j, g j (z.2 j) := by
    unfold pathCost
    rw [fractional_product _ (by
      intro j; apply Finset.prod_nonneg; intro i _; split <;> positivity)]
    exact Finset.prod_congr rfl fun j _ => he (z.2 j)
  simp_rw [hw]
  rw [Fintype.sum_prod_type]
  simp only [← Fintype.prod_sum g]
  simp [g, edge_sum, Mask]

/-- Sum of true-class likelihoods divided by the single competing likelihood.
Here b = q/(1-q), while R is the site likelihood ratio. -/
def classRatio (R : X → Mask K → ℝ)
    (u : PathData K n → Fin (n+1) → Mask K) (b : ℝ) (x : Fin (n+1) → X) :=
  ∑ z, pathCost b z * ∏ i, R (x i) (u z i)

theorem noisy_moment {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x)
    {R : X → Mask K → ℝ} (hR : ∀ x i, 0 ≤ R x i) {m t b : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ b)
    (hm : ∀ i, ∑ x, ν x * (R x i)^t ≤ m) (u : PathData K n → Fin (n+1) → Mask K) :
    ∑ x, iidMass ν x * (classRatio R u b x)^t ≤
      2^K * m^(n+1) * ((1+b^t)^K)^n := by
  let f := fun (x : Fin (n+1) → X) (z : PathData K n) =>
    (pathCost b z)^t * (iidMass ν x * (∏ i, R (x i) (u z i))^t)
  calc
    _ ≤ ∑ x, ∑ z, f x z := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h0 : 0 ≤ iidMass ν x := Finset.prod_nonneg fun i _ => hν (x i)
      apply (mul_le_mul_of_nonneg_left (fractional_sum ht ht' _
        (fun z => mul_nonneg (cost_nonneg hb z)
          (Finset.prod_nonneg fun i _ => hR (x i) (u z i))) Finset.univ) h0).trans
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      unfold f
      rw [Real.mul_rpow (cost_nonneg hb z) (Finset.prod_nonneg fun i _ => hR (x i) (u z i))]
      exact le_of_eq (by ring)
    _ = ∑ z, ∑ x, f x z := Finset.sum_comm
    _ ≤ ∑ z : PathData K n, (pathCost b z)^t * m^(n+1) := by
      refine Finset.sum_le_sum fun z _ => ?_
      unfold f
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (iid_moment hν hR hm (u z))
        (Real.rpow_nonneg (cost_nonneg hb z) _)
    _ = _ := by rw [← Finset.sum_mul, path_partition hb]; ring

theorem iid_one {ν : X → ℝ} (h : ∑ x, ν x = 1) :
    ∑ x : Fin n → X, iidMass ν x = 1 := by
  unfold iidMass
  rw [← Fintype.prod_sum (fun (_ : Fin n) => ν)]
  simp [h]

/-- If both fractional moments are small, the set on which the competitor
wins and the change of measure is affordable has large tilted mass.
The function loss counts true mass, including readout, on clean histories. -/
theorem clean_loss {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x) (hn : ∑ x, ν x = 1)
    {R : X → Mask K → ℝ} (hR : ∀ x i, 0 ≤ R x i) {m t b : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ b)
    (hm : ∀ i, ∑ x, ν x * (R x i)^t ≤ m) (u : PathData K n → Fin (n+1) → Mask K)
    {F : X → ℝ} (hF : ∀ x, 0 ≤ F x) {s r : ℝ} (hs : 0 < s)
    (hr : ∑ x, ν x * (F x)^s ≤ r)
    {loss : (Fin (n+1) → X) → ℝ} (hl : ∀ x, 0 ≤ loss x) {a : ℝ} (ha : 0 ≤ a)
    (wins : ∀ x, classRatio R u b x < 1 → (∏ i, F (x i)) < 1 → a * iidMass ν x ≤ loss x) :
    a * (1 - (2^K * m^(n+1) * ((1+b^t)^K)^n + r^(n+1))) ≤ ∑ x, loss x := by
  have h1 := noisy_moment hν hR ht ht' hb hm u
  have h2 := iid_moment (R := fun x (_ : Unit) => F x) hν (fun x _ => hF x)
    (fun _ => hr) (fun _ : Fin (n+1) => ())
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (add_le_add h1 h2)) ha)
  rw [← iid_one (n := n+1) hn, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h0 : 0 ≤ iidMass ν x := Finset.prod_nonneg fun i _ => hν (x i)
  have hp : 0 ≤ classRatio R u b x := Finset.sum_nonneg fun z _ =>
    mul_nonneg (cost_nonneg hb z) (Finset.prod_nonneg fun i _ => hR (x i) (u z i))
  have hf : 0 ≤ ∏ i, F (x i) := Finset.prod_nonneg fun i _ => hF (x i)
  have h3 := mul_nonneg h0 (Real.rpow_nonneg hp t)
  have h4 := mul_nonneg h0 (Real.rpow_nonneg hf s)
  by_cases h : classRatio R u b x < 1
  · by_cases g : (∏ i, F (x i)) < 1
    · exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (add_nonneg h3 h4)) ha)
        (wins x h g)
    · apply le_trans _ (hl x)
      apply mul_nonpos_of_nonneg_of_nonpos ha
      exact sub_nonpos.mpr ((le_mul_of_one_le_right h0
        (Real.one_le_rpow (le_of_not_gt g) hs.le)).trans (le_add_of_nonneg_left h3))
  · apply le_trans _ (hl x)
    apply mul_nonpos_of_nonneg_of_nonpos ha
    exact sub_nonpos.mpr ((le_mul_of_one_le_right h0
      (Real.one_le_rpow (le_of_not_gt h) ht.le)).trans (le_add_of_nonneg_right h4))

theorem moment_decay {m b t r : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hr' : r < 1) (gap : m * (1+b^t)^K < 1) :
    Tendsto (fun n : ℕ => (2:ℝ)^K * m^(n+1) * ((1+b^t)^K)^n + r^(n+1)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) gap).const_mul (2^K*m)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul r)
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [mul_pow, pow_succ]; ring

end
end RenewalQEC.Distance
