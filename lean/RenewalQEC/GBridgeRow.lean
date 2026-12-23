import RenewalQEC.GPhysicalP5

/-! # G.5. Connecting terminal shifts from strips of unequal widths -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m n W M : ℕ}

def widen (h : m ≤ M) (f : Axis m → Bool) := pad h f (fun _ => false)

theorem widen_twice (h : m ≤ W) (k : W ≤ M) (f : Axis m → Bool) :
    widen k (widen h f) = widen (h.trans k) f := by
  funext j
  have he (t : Axis m) : place (h.trans k) t = place k (place h t) := by
    simp only [Fin.ext_iff,place]; omega
  by_cases hj : j ∈ Set.range (place k)
  · obtain ⟨a,rfl⟩ := hj
    unfold widen
    rw [pad_inside]
    by_cases ha : a ∈ Set.range (place h)
    · obtain ⟨t,rfl⟩ := ha
      rw [pad_inside,← he,pad_inside]
    have hn : place k a ∉ Set.range (place (h.trans k)) := by
      rintro ⟨t,ht⟩
      exact ha ⟨t,place_inj k ((he t).symm.trans ht)⟩
    exact (pad_outside h f (fun _ => false) ⟨a,ha⟩).trans
      (pad_outside (h.trans k) f (fun _ => false) ⟨place k a,hn⟩).symm
  have hn : j ∉ Set.range (place (h.trans k)) := by
    rintro ⟨t,ht⟩
    exact hj ⟨place h t,(he t).symm.trans ht⟩
  exact (pad_outside k (widen h f) (fun _ => false) ⟨j,hj⟩).trans
    (pad_outside (h.trans k) f (fun _ => false) ⟨j,hn⟩).symm

theorem widen_total (h : m ≤ W) (f : Axis m → Bool) :
    (∏ j, paritySign (widen h f j)) = ∏ j, paritySign (f j) := by
  have hh : pad h (fun _ => false) (fun _ => false) = fun _ => false := by
    funext j; unfold pad; split <;> rfl
  have he := pad_total h f (fun _ => false) (fun _ => false)
  rw [hh] at he
  simpa [paritySign,widen] using he

theorem widen_stripe (h : W ≤ M) {i I : ℕ} (ha : aligned W M i I)
    {f g : Axis W → Bool} (he : stripe f i = stripe g i) :
    stripeSign (widen h f) I = stripeSign (widen h g) I := by
  funext k
  unfold widen
  by_cases hk : k ∈ Set.range (placeGroup h I)
  · obtain ⟨a,rfl⟩ := hk
    rw [padded_stripe h ha,padded_stripe h ha,← stripe_exact,← stripe_exact g,he]
  rw [outside_stripe h ha _ _ _ hk,outside_stripe h ha _ _ _ hk]

theorem bridge (h : m ≤ W) (k : n ≤ W) (e : W ≤ M)
    {f : Axis m → Bool} {g : Axis n → Bool}
    (he : (∏ j, paritySign (f j)) = ∏ j, paritySign (g j)) (i : ℕ) :
    ∃ z : Axis W → Bool,
      stripeSign (widen e z) i = stripeSign (widen (h.trans e) f) i ∧
      stripeSign (widen e z) (i+1) = stripeSign (widen (k.trans e) g) (i+1) := by
  rw [← widen_twice h e,← widen_twice k e]
  by_cases ha : aligned W M 0 i
  · obtain ⟨z,hz,hu⟩ := (connector (stripe (widen h f) 0) (stripe (widen k g) 1)).mpr
      (by rw [stripe_total,stripe_total,widen_total,widen_total,he])
    exact ⟨z,widen_stripe e ha hz,widen_stripe e (by unfold aligned at *; omega) hu⟩
  obtain ⟨z,hz,hu⟩ := (connector (stripe (widen k g) 0) (stripe (widen h f) 1)).mpr
    (by rw [stripe_total,stripe_total,widen_total,widen_total,he])
  exact ⟨z,widen_stripe e (by unfold aligned at *; omega) hu,
    widen_stripe e (by unfold aligned at *; omega) hz⟩

end
end RenewalQEC.Distance.Surface.Square
