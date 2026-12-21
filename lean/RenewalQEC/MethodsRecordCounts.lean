import RenewalQEC.MethodsHistogram

/-! # F.5. Distinct clean records within each boundary count orbit -/
namespace RenewalQEC.Methods
noncomputable section
open Distance
namespace AuditF

variable {m K : ℕ}

def flip (b a : Boundary) : Boundary := (b.1 ^^ a.1, b.2 ^^ a.2)
def record (K : ℕ) (z : Places m → Boundary) := clean (boundaryHist K z)

theorem flip_hist (z : Places m → Boundary) (b a : Boundary) :
    hist (flip b ∘ z) a = hist z (flip b a) := by
  let h (i) : (flip b ∘ z) i = a ↔ z i = flip b a := by
    have hx : ∀ b a x, flip b x = a ↔ x = flip b a := by decide
    exact hx b a (z i)
  exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) h)

theorem free (c : Boundary → ℕ) (hc : ∑ b, c b = 2*m+1)
    (b : Boundary) (h : ∀ a, c (flip b a) = c a) : b = (false,false) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at hc
  obtain ⟨_|_,_|_⟩ := b
  · rfl
  all_goals
    have h₀ := h (false,false)
    have h₁ := h (true,false)
    have h₂ := h (false,true)
    simp only [flip,Bool.true_xor,Bool.false_xor,Bool.not_true,Bool.not_false] at h₀ h₁ h₂
    omega

theorem same_record (hk : 0 < K) (z w : Places m → Boundary) :
    record K z = record K w ↔ ∃ b, w = flip b ∘ z := by
  constructor
  · intro he
    obtain ⟨u,hu⟩ := shift_prefix (x := boundaryHist K z) (y := boundaryHist K w) he
    let a := u ⟨0,hk⟩
    let d := ((w 0).1 ^^ (w 0).2) ^^ ((z 0).1 ^^ (z 0).2)
    refine ⟨(a, a ^^ d),?_⟩
    funext i
    have hi : (w i).1 = (a ^^ (z i).1) := congrFun (hu i) ⟨0,hk⟩
    have ht : ((w i).1 ^^ (w i).2) = (d ^^ ((z i).1 ^^ (z i).2)) := by
      cases i using Fin.cases with
      | zero => simp [d]
      | succ j =>
        have hs := congrFun (congrArg Prod.fst he) j
        change (((z 0).1 ^^ (z 0).2) ^^ ((z j.succ).1 ^^ (z j.succ).2)) =
          (((w 0).1 ^^ (w 0).2) ^^ ((w j.succ).1 ^^ (w j.succ).2)) at hs
        unfold d
        rw [Bool.xor_assoc ((w 0).1 ^^ (w 0).2) ((z 0).1 ^^ (z 0).2),hs]
        exact (by decide : ∀ a b : Bool, b = (a ^^ (a ^^ b))) _ _
    exact (by decide : ∀ (a d : Bool) (v x : Boundary), v.1 = (a ^^ x.1) →
      (v.1 ^^ v.2) = (d ^^ (x.1 ^^ x.2)) → v = flip (a,a ^^ d) x) a d (w i) (z i) hi ht
  · rintro ⟨b,rfl⟩
    apply Prod.ext
    · funext j
      exact (by decide : ∀ (b x y : Boundary),
        ((x.1 ^^ x.2) ^^ (y.1 ^^ y.2)) = (((flip b x).1 ^^ (flip b x).2) ^^
          ((flip b y).1 ^^ (flip b y).2))) b (z 0) (z j.succ)
    · funext j i
      exact (by decide : ∀ (b x y : Boundary),
        (x.1 ^^ y.1) = ((flip b x).1 ^^ (flip b y).1)) b (z j.castSucc) (z j.succ)

def records (K m : ℕ) (c : Boundary → ℕ) :=
  Finset.univ.image fun w : Words (Places m) c => record K w.val

theorem orbit_records (hk : 0 < K) (c : Boundary → ℕ) (b : Boundary) :
    records K m (c ∘ flip b) = records K m c := by
  have step (v : Boundary → ℕ) : records K m v ⊆ records K m (v ∘ flip b) := by
    intro y hy
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hy
    have hf : hist (flip b ∘ w.val) = v ∘ flip b := by
      funext a
      rw [flip_hist,w.property]
      rfl
    exact Finset.mem_image.mpr ⟨⟨_,hf⟩,Finset.mem_univ _, ((same_record hk w.val _).mpr ⟨b,rfl⟩).symm⟩
  have h := step (c ∘ flip b)
  have ht : (c ∘ flip b) ∘ flip b = c := by
    funext a; simp [flip]
  rw [ht] at h
  exact Finset.Subset.antisymm h (step c)

theorem record_count (hk : 0 < K) (c : Boundary → ℕ) (hc : ∑ b, c b = 2*m+1) :
    (records K m c).card = (2*m+1).factorial / ∏ b, (c b).factorial := by
  have h : Function.Injective (fun w : Words (Places m) c => record K w.val) := by
    intro w v he
    obtain ⟨b,hb⟩ := (same_record hk w.val v.val).mp he
    have ht : ∀ a, c (flip b a) = c a := fun a => by
      have h := flip_hist w.val b a
      rw [← hb,v.property,w.property] at h
      exact h.symm
    rw [free c hc b ht] at hb
    exact Subtype.ext (by rw [hb]; funext i; simp [flip])
  rw [records,Finset.card_image_of_injective _ h,Finset.card_univ,
    histogram_count c (by simpa [Places] using hc),Fintype.card_fin]

theorem overlap_iff (hk : 0 < K) (c v : Boundary → ℕ) (y : Record K (2*m))
    (hy : y ∈ records K m c) : y ∈ records K m v ↔ ∃ b, v = c ∘ flip b := by
  constructor
  · intro hv
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,_,he⟩ := Finset.mem_image.mp hv
    obtain ⟨b,h⟩ := (same_record hk z.val w.val).mp he.symm
    refine ⟨b,funext fun a => ?_⟩
    have ht := flip_hist z.val b a
    rw [← h,w.property,z.property] at ht
    exact ht
  · rintro ⟨b,rfl⟩
    rwa [orbit_records hk]

end AuditF
end
end RenewalQEC.Methods
