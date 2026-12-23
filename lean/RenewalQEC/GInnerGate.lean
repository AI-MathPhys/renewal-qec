import RenewalQEC.GPlacedRow

/-! # G.5. Internal gates in either orientation and joins with prescribed readout differences -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
variable {m M : ℕ} {x y : Trial m} {X Y : Trial M}
    {i : Fin (2*m)} {I : Fin (2*M)} {h : m ≤ M}

def copiesGate (h : m ≤ M) (X Y : Trial M) (I : Fin (2*M)) (x y : Trial m)
    (i : Fin (2*m)) :=
  (∀ k t, X.2 ((I,placeGroup h I.val k),t) = x.2 ((i,k),t) ∧
    Y.2 ((I,placeGroup h I.val k),t) = y.2 ((i,k),t)) ∧
  (∀ K, K ∉ Set.range (placeGroup h I.val) → ∀ t, X.2 ((I,K),t) = Y.2 ((I,K),t))

theorem copiesGate.correct (hn : copiesGate h X Y I x y i) (ha : aligned m M i.val I.val)
    {a b : Axis m} (hl : copies h X Y I.castSucc x y a) (hr : copies h X Y I.succ x y b)
    (hf : ∀ k t, flux x y a i.val k t * flux x y b i.val k t = readDiff x y (i,k) t)
    (K : Fin (M+1)) (t : TimeSlot) : observedBits X (I,K) t = observedBits Y (I,K) t := by
  apply (same_reading _ _ _ _).mpr
  by_cases hk : K ∈ Set.range (placeGroup h I.val)
  · obtain ⟨k,rfl⟩ := hk
    rw [(hl.signs ha).1,(hr.signs ha).1,hf]
    cases t with
    | none => rfl
    | some j => simp only [readDiff,readAt,(hn.1 k j).1,(hn.1 k j).2]
  rw [(hl.signs ha).2 _ hk,(hr.signs ha).2 _ hk,one_mul]
  cases t <;> simp [readDiff,readAt,hn.2 _ hk,paritySign]

theorem copiesGate.inner (hn : copiesGate h X Y I x y i) (ha : aligned m M i.val I.val)
    (hc : (copies h X Y I.castSucc x y i.castSucc ∧ copies h X Y I.succ x y i.succ) ∨
      (copies h X Y I.castSucc x y i.succ ∧ copies h X Y I.succ x y i.castSucc))
    {c : Choice m} (he : report c.1.1 c.1.2 x = shifted c y)
    (hs : c.1.1.val ≤ i.val) (ht : i.val < c.1.2.val)
    (K : Fin (M+1)) (t : TimeSlot) : observedBits X (I,K) t = observedBits Y (I,K) t := by
  have hh := (paired_flux he).2.2
  rcases hc with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact hn.correct ha hl hr (fun k => hh (i,k) hs ht) K t
  exact hn.correct ha hl hr (fun k u => (mul_comm _ _).trans (hh (i,k) hs ht u)) K t

def joinRead (h : m ≤ M) (X Y : Trial M) (I : Fin (2*M)) (v w : Vector3 m) :=
  (∀ k t, (X.2 ((I,placeGroup h I.val k),t) ^^ Y.2 ((I,placeGroup h I.val k),t)) =
    ((v k).1 t ^^ (w k).1 t)) ∧
  (∀ K, K ∉ Set.range (placeGroup h I.val) → ∀ t, X.2 ((I,K),t) = Y.2 ((I,K),t))

theorem joinRead.correct {v w : Vector3 m} (hn : joinRead h X Y I v w)
    (ht : ∀ k, (v k).2 = (w k).2)
    (hl : carries h X Y I.castSucc I.val v) (hr : carries h X Y I.succ I.val w)
    (K : Fin (M+1)) (t : TimeSlot) :
    observedBits X (I,K) t = observedBits Y (I,K) t := by
  apply (same_reading _ _ _ _).mpr
  by_cases hk : K ∈ Set.range (placeGroup h I.val)
  · obtain ⟨k,rfl⟩ := hk
    rw [hl.1,hr.1]
    cases t with
    | none => simp only [entry,ht,paritySign_sq]; rfl
    | some j => simp only [entry,readDiff,readAt,hn.1 k j,paritySign_xor]
  rw [hl.2 _ hk,hr.2 _ hk,one_mul]
  cases t <;> simp [readDiff,readAt,hn.2 _ hk,paritySign]

end
end RenewalQEC.Distance.Surface.Square
