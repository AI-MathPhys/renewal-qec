import RenewalQEC.DistanceEndpoints

/-! # F.2. Finite history tables and logical pairs

Two coordinate systems may be used for the same physical sites. One
isolates a logical support and the other groups disjoint checks.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {X Y L U V I : Type} [Fintype X] [Fintype Y] [Fintype L]
  [DecidableEq Y] [DecidableEq L]

def joint (P : X → ℝ) (r : X → Y) (l : X → L) (y : Y) (b : L) :=
  ∑ x, if r x = y ∧ l x = b then P x else 0

omit [Fintype Y] [Fintype L] in
theorem joint_nn {P : X → ℝ} (hp : ∀ x, 0 ≤ P x) (r : X → Y) (l : X → L) (y b) :
    0 ≤ joint P r l y b :=
  Finset.sum_nonneg fun x _ => ite_nonneg (hp x) le_rfl

theorem joint_push {Z : Type} [DecidableEq Z] (P : X → ℝ) (r : X → Y) (l : X → L)
    (obs : Y → Z) (z : Z) :
    push (joint P r l) obs z = ∑ x, if obs (r x) = z then P x else 0 := by
  unfold push joint
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset L))
    (t := (Finset.univ : Finset X)), Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single (r x)]
  · simp
  · intro y hy; simp [Ne.symm hy]

theorem joint_loss (P : X → ℝ) (r : X → Y) (l : X → L) (d : Y → L) :
    risk (joint P r l) (deterministicDecoder d) =
      ∑ x, if l x = d (r x) then 0 else P x := by
  unfold risk joint
  simp_rw [Finset.sum_mul, Finset.sum_comm (s := (Finset.univ : Finset L))
    (t := (Finset.univ : Finset X))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single (r x)]
  · rw [Fintype.sum_eq_single (l x)]
    · by_cases h : l x = d (r x) <;> simp [deterministicDecoder,h]
    · intro b hb; simp [Ne.symm hb]
  · intro y hy; simp [Ne.symm hy]

theorem logical_floor [Fintype U] [Nonempty L] {P : X → ℝ} (hp : ∀ x, 0 ≤ P x) (r : X → Y)
    (l : X → L) (a b : U → X) (ha : Function.Injective a) (hb : Function.Injective b)
    (sep : ∀ u v, a u ≠ b v) (same : ∀ u, r (a u) = r (b u))
    (opp : ∀ u, l (a u) ≠ l (b u)) (c : U → ℝ)
    (h1 : ∀ u, c u ≤ P (a u)) (h2 : ∀ u, c u ≤ P (b u)) :
    ∑ u, c u ≤ bayesRisk (joint P r l) := by
  let W := joint P r l
  choose d hd using exists_eq_maxClassMass W
  have he : risk W (deterministicDecoder d) = bayesRisk W := by
    apply sub_eq_zero.mp
    rw [excessRisk_eq_sum]
    simp [recordExcessRisk, deterministicDecoder,hd]
  let e : U ↪ X := {
    toFun u := if l (a u) = d (r (a u)) then b u else a u
    inj' := by
      intro u v h
      dsimp only at h
      split_ifs at h
      · exact hb h
      · exact (sep v u h.symm).elim
      · exact (sep u v h).elim
      · exact ha h }
  let loss x := if l x = d (r x) then 0 else P x
  rw [← he,joint_loss]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := loss)
    (Finset.subset_univ (Finset.univ.map e)) (fun x _ _ => ite_nonneg le_rfl (hp x)))
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases h : l (a u) = d (r (a u))
  · have h' : l (b u) ≠ d (r (b u)) := by rw [← same,← h]; exact (opp u).symm
    simpa [e,h,loss,h'] using h2 u
  · simpa [e,h,loss] using h1 u

variable [Fintype U] [Fintype V] [Fintype I]

def dataMass (P : Site K → ℝ) (x : I → Site K) := ∏ i, P (x i)

theorem data_one [DecidableEq I] (P : Site K → ℝ) (h : ∑ z, P z = 1) :
    ∑ x : I → Site K, dataMass P x = 1 := by
  classical
  unfold dataMass
  rw [← Fintype.prod_sum (fun (_ : I) => P)]
  simp [h]

def joinData (e : U ⊕ V ≃ I) (a : U → Site K) (b : V → Site K) :=
  fun i => Sum.elim a b (e.symm i)

theorem data_split (P : Site K → ℝ) (e : U ⊕ V ≃ I) (a : U → Site K) (b : V → Site K) :
    dataMass P (joinData e a b) = dataMass P a * dataMass P b := by
  unfold dataMass
  rw [← e.prod_comp,Fintype.prod_sum_type]
  simp [joinData]

omit [Fintype U] [Fintype V] [Fintype I] in
theorem join_left (e : U ⊕ V ≃ I) (a : U → Site K) (b : V → Site K) (u : U) :
    joinData e a b (e (.inl u)) = a u := by simp [joinData]

omit [Fintype U] [Fintype V] [Fintype I] in
theorem join_right (e : U ⊕ V ≃ I) (a : U → Site K) (b : V → Site K) (v : V) :
    joinData e a b (e (.inr v)) = b v := by simp [joinData]

end
end RenewalQEC.Distance
