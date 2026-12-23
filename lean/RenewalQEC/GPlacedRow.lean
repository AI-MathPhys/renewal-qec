import RenewalQEC.GJoinBits

/-! # G.5. Relations on rows and gates of a placed block -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m M : ℕ} {x y : Trial m} {X Y : Trial M} {a : Axis m} {A : Axis M}

def copies (h : m ≤ M) (X Y : Trial M) (A : Axis M) (x y : Trial m) (a : Axis m) :=
  (∀ j, X.1 (A,place h j) = x.1 (a,j) ∧ Y.1 (A,place h j) = y.1 (a,j)) ∧
  (∀ j, j ∉ Set.range (place h) → X.1 (A,j) = Y.1 (A,j))

def carries (h : m ≤ M) (X Y : Trial M) (A : Axis M) (I : ℕ) (v : Vector3 m) :=
  (∀ k t, flux X Y A I (placeGroup h I k) t = paritySign (entry (v k) t)) ∧
  (∀ K, K ∉ Set.range (placeGroup h I) → ∀ t, flux X Y A I K t = 1)

theorem copies.padded {h : m ≤ M} (hc : copies h X Y A x y a) (t : TimeSlot) :
    dataRow X A t = pad h (dataRow x a t) (dataRow X A t) ∧
    dataRow Y A t = pad h (dataRow y a t) (dataRow X A t) := by
  constructor <;> funext j <;> by_cases hj : j ∈ Set.range (place h)
  · obtain ⟨k,rfl⟩ := hj
    rw [pad_inside]; exact congrArg (fun u => entry u t) (hc.1 k).1
  · exact (pad_outside h _ _ ⟨j,hj⟩).symm
  · obtain ⟨k,rfl⟩ := hj
    rw [pad_inside]; exact congrArg (fun u => entry u t) (hc.1 k).2
  · exact (congrArg (fun u => entry u t) (hc.2 j hj).symm).trans
      (pad_outside h (dataRow y a t) (dataRow X A t) ⟨j,hj⟩).symm

theorem copies.signs {h : m ≤ M} (hc : copies h X Y A x y a) {i I : ℕ}
    (ha : aligned m M i I) :
    (∀ k t, flux X Y A I (placeGroup h I k) t = flux x y a i k t) ∧
    (∀ K, K ∉ Set.range (placeGroup h I) → ∀ t, flux X Y A I K t = 1) := by
  constructor
  · intro k t
    unfold flux
    exact (congrArg₂ (fun u v => crossRow u v I (placeGroup h I k)) (hc.padded t).1
      (hc.padded t).2).trans (crossRow_place h ha _ _ _ _)
  · intro K hK t
    unfold flux
    exact (congrArg₂ (fun u v => crossRow u v I K) (hc.padded t).1
      (hc.padded t).2).trans (crossRow_outside h ha _ _ _ K hK)

theorem copies.carry {h : m ≤ M} (hc : copies h X Y A x y a) {i I : ℕ}
    (ha : aligned m M i I) {v : Vector3 m}
    (he : ∀ k t, flux x y a i k t = paritySign (entry (v k) t)) :
    carries h X Y A I v :=
  ⟨fun k t => ((hc.signs ha).1 k t).trans (he k t),(hc.signs ha).2⟩

theorem adjacent_join {h : m ≤ M} {i : Fin (2*M)} {v : Vector3 m}
    (hl : carries h X Y i.castSucc i.val v) (hr : carries h X Y i.succ i.val v)
    (hn : ∀ k t, X.2 ((i,k),t) = Y.2 ((i,k),t)) (k : Fin (M+1)) (t : TimeSlot) :
    observedBits X (i,k) t = observedBits Y (i,k) t := by
  refine (same_reading X Y (i,k) t).mpr ?_
  have he : readDiff X Y (i,k) t = 1 := by
    cases t <;> simp [readDiff,readAt,hn,paritySign]
  rw [he]
  by_cases hk : k ∈ Set.range (placeGroup h i.val)
  · obtain ⟨j,rfl⟩ := hk
    rw [hl.1,hr.1,paritySign_sq]
  rw [hl.2 _ hk,hr.2 _ hk,one_mul]

theorem carries.oddRow {h : m ≤ M} {I : ℕ} {v : Vector3 m}
    (hc : carries h X Y A I v) (hv : odd v) : rowSign X A * rowSign Y A = -1 := by
  have hp (s : Trial M) :
      (∏ k, stripeSign (dataRow s A none) I k) = rowSign s A := by
    simp only [← stripe_exact,stripe_total]
    rfl
  rw [← hp X,← hp Y,← prod_mul_distrib]
  change (∏ k, flux X Y A I k none) = -1
  let e := extend (placeGroup h I) (placeGroup_inj h I)
  rw [← e.prod_comp,Fintype.prod_sum_type]
  have hi (k : Fin (m+1)) : flux X Y A I (e (.inl k)) none = paritySign (v k).2 :=
    hc.1 k none
  have ho (k : Outside (placeGroup h I)) : flux X Y A I (e (.inr k)) none = 1 :=
    hc.2 k.val k.property none
  simp only [hi,ho,prod_const_one,mul_one]
  exact hv

end
end RenewalQEC.Distance.Surface.Square
