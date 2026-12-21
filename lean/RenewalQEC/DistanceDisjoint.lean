import RenewalQEC.DistanceReadoutTable

/-! # F.2. Independent checks and logical pairing in a common history model

The two site permutations isolate the measured supports and the logical
support separately, so those supports can overlap arbitrarily. Extra
readout bits and other independent randomness are bundled into U.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {I Y L U V W : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [Fintype L] [DecidableEq L] [Fintype U] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] {M w d : ℕ}

abbrev Raw (K M : ℕ) (I U : Type) := (I → Site K) × (Fin M → Boundary) × U

def noisePair (q : ℝ) (z : Boundary) := bern q z.1 * bern q z.2

def rawMass (P : Site K → ℝ) (q : ℝ) (N : U → ℝ) (x : Raw K M I U) :=
  dataMass P x.1 * (iidMass (noisePair q) x.2.1 * N x.2.2)

omit [Fintype U] [DecidableEq I] in
theorem raw_nn {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) {N : U → ℝ} (hn : ∀ z, 0 ≤ N z)
    (x : Raw K M I U) : 0 ≤ rawMass P q N x := by
  have h (b) : 0 ≤ bern q b := by cases b; exact sub_nonneg.mpr hq.2; exact hq.1
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => hp _) (mul_nonneg
    (Finset.prod_nonneg fun _ _ => mul_nonneg (h _) (h _)) (hn _))

def blocks (e : (Fin M × Fin w) ⊕ V ≃ I) :
    ((Fin M → Block K w) × (V → Site K) × U) ≃ Raw K M I U where
  toFun z := (joinData e (fun i => (z.1 i.1).1 i.2) z.2.1, fun j => (z.1 j).2,z.2.2)
  invFun x := (fun i => (fun j => x.1 (e (.inl (i,j))),x.2.1 i),
    fun j => x.1 (e (.inr j)),x.2.2)
  left_inv z := by simp [join_left,join_right]
  right_inv x := by
    refine Prod.ext ?_ rfl
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp [join_left,join_right]

omit [Fintype U] [DecidableEq V] [DecidableEq I] in
theorem block_split (P : Site K → ℝ) (q : ℝ) (N : U → ℝ) (e : (Fin M × Fin w) ⊕ V ≃ I)
    (z : Fin M → Block K w) (a : V → Site K) (b : U) :
    rawMass P q N (blocks e (z,a,b)) =
      iidMass (blockMass P q) z * (dataMass P a * N b) := by
  change dataMass P (joinData e (fun i => (z i.1).1 i.2) a) *
    (iidMass (noisePair q) (fun j => (z j).2)*N b) = _
  rw [data_split]
  unfold dataMass iidMass blockMass noisePair
  rw [Fintype.prod_prod_type,Finset.prod_mul_distrib]
  simp only [iidMass, Finset.prod_mul_distrib]
  ring

theorem block_push (hk : 0 < K) (p v q : ℝ) {N : U → ℝ} (hn : ∑ z, N z = 1)
    (e : (Fin M × Fin w) ⊕ V ≃ I) (r : Raw K M I U → Y) (l : Raw K M I U → L)
    (obs : Y → Fin M → Bool)
    (view : ∀ x j, obs (r x) j =
      hit hk (fun i => x.1 (e (.inl (j,i))),x.2.1 j)) :
    push (joint (rawMass (source K p v) q N) r l) obs = trials M (endpoint w p q v) := by
  funext b
  rw [joint_push,← (blocks e).sum_comp,Fintype.sum_prod_type]
  let f (i : Fin M) (a : Block K w) :=
    if hit hk a = b i then blockMass (source K p v) q a else 0
  have hf (i) : bern (endpoint w p q v) (b i) = ∑ a, f i a :=
    (block_endpoint hk p v q w (b i)).symm
  unfold trials
  simp_rw [hf]
  rw [Fintype.prod_sum f]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type]
  have he (a : V → Site K) (c : U) :
      obs (r (blocks e (z,a,c))) = fun j => hit hk (z j) := by
    funext j; rw [view]; simp [blocks,join_left]
  unfold f
  rw [Fintype.prod_ite_zero]
  simp_rw [he,block_split,show ((fun j => hit hk (z j)) = b) ↔ ∀ j, hit hk (z j) = b j from
    funext_iff]
  by_cases h : ∀ j, hit hk (z j) = b j
  · simp only [if_pos h,← Finset.mul_sum,hn,mul_one,data_one _ (source_one hk p v),
      iidMass]
  · simp [h]

theorem support_floor [Nonempty L] (hd : 0 < d) (e : Fin d ⊕ W ≃ I)
    {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (ht : ∑ z, P z = 1)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) {N : U → ℝ} (hn : ∀ z, 0 ≤ N z) (hn' : ∑ z, N z = 1)
    (r : Raw K M I U → Y) (l : Raw K M I U → L)
    (a b : Site K) (hab : a ≠ b) {s : ℝ} (hs : 0 ≤ s) (ha : s ≤ P a) (hb : s ≤ P b)
    (same : ∀ x y, r (joinData e (fun _ => a) x,y) = r (joinData e (fun _ => b) x,y))
    (opp : ∀ x y, l (joinData e (fun _ => a) x,y) ≠ l (joinData e (fun _ => b) x,y)) :
    s^d ≤ bayesRisk (joint (rawMass P q N) r l) := by
  let F (z : Site K) (x : Raw K M W U) := (joinData e (fun _ => z) x.1,x.2)
  have inj (z : Site K) : Function.Injective (F z) := by
    intro x y h
    have ht := congrArg Prod.snd h
    refine Prod.ext ?_ ht
    funext j
    have he := congrFun (congrArg Prod.fst h) (e (.inr j))
    simpa [F,join_right] using he
  have sep (x y) : F a x ≠ F b y := by
    intro h
    have he := congrFun (congrArg Prod.fst h) (e (.inl ⟨0,hd⟩))
    exact hab (by simpa [F,join_left] using he)
  have cost (z : Site K) (hz : s ≤ P z) (x : Raw K M W U) :
      s^d * rawMass P q N x ≤ rawMass P q N (F z x) := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hz d) (raw_nn hp hq hn x))
    simp only [F,rawMass,data_split,mul_assoc]
    simp [dataMass]
  have hnq : ∑ x, noisePair q x = 1 := by simp [noisePair,Fintype.sum_prod_type,bern]; ring
  have ht' : ∑ x : Raw K M W U, rawMass P q N x = 1 := by
    simp only [Fintype.sum_prod_type,rawMass,← Finset.mul_sum,hn',mul_one,iid_one hnq,data_one P ht]
  have hu := logical_floor (raw_nn hp hq hn) r l (F a) (F b) (inj a) (inj b) sep
    (fun x => same x.1 x.2) (fun x => opp x.1 x.2) _ (cost a ha) (cost b hb)
  rwa [← Finset.mul_sum,ht',mul_one] at hu

end
end RenewalQEC.Distance
