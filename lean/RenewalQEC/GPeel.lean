import RenewalQEC.GDrain

/-! # G.5. The catalogue of exterior trail supports and its first extraction -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

abbrev Support (m : ℕ) := Finset (Pos m)
def off (s : Support m) := ∀ u ∈ s, u.2 ≠ center m
def admissible (s : Support m) := off s ∧ (looseSet s).card ≤ 2 ∧
  ((∃ u ∈ short m, s = {u}) ∨
    ∃ n : ℕ, s ∈ candidates m (n+1) ∧ s.card = n+2)

theorem valid_span {s : Support m} (h : admissible s) :
    ∃ a b : ℕ, b-a ≤ s.card ∧ ∀ u ∈ s, a ≤ u.1.val ∧ u.1.val < b := by
  rcases h.2.2 with ⟨u,_,rfl⟩|⟨n,hc,hs⟩
  · exact ⟨u.1.val,u.1.val+1,by simp,by simp⟩
  rw [hs]
  exact candidate_interval hc

theorem valid_size {s : Support m} (h : admissible s) : 0 < s.card := by
  rcases h.2.2 with ⟨u,_,rfl⟩|⟨n,_,hs⟩
  · simp
  omega

theorem off_subset {s c : Support m} (ho : off s) (hc : c ⊆ s) : off c :=
  fun u hu => ho u (hc hu)

theorem peel {s : Support m} (ho : off s) (h : balance s none) (u : Pos m) (hu : u ∈ s)
    (hl : loose u) : ∃ c ⊆ s, admissible c ∧ balance (s \ c) none := by
  let z : Outer m := ⟨u,fun ⟨_,e⟩ => ho u hu (congrArg (fun p : Pos m => p.2) e.symm)⟩
  rcases erase_start h hu hl with ⟨hs,hr⟩|⟨g,hg,hr⟩
  · have ht := singleton_subset_iff.mpr hu
    refine ⟨{u},ht,⟨off_subset ho ht,?_,.inl ⟨u,no_ports z hs,rfl⟩⟩,?_⟩
    · exact (card_filter_le _ _).trans (by simp)
    rwa [sdiff_singleton_eq_erase]
  obtain ⟨v,hv,hg',n,x,hx,hc,hk,hm,he⟩ := drain _ _ hr
  have hux : u ∉ spanSet v x := fun e => (mem_erase.mp (hc e)).1 rfl
  have ht := insert_subset hu (hc.trans (erase_subset _ _))
  refine ⟨insert u (spanSet v x),ht,⟨off_subset ho ht,?_,.inr ⟨n,?_,?_⟩⟩,?_⟩
  · rw [looseSet,filter_insert,if_pos hl]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right hm 1)
  · refine mem_biUnion.mpr ⟨u,on_rim z hl,mem_image.mpr ⟨Fin.cons v x,?_,span_step u v x⟩⟩
    exact cons_trail (mem_filter.mp hg).1 hg' (mem_erase.mp hv).1 hx
  · rw [card_insert_of_notMem hux,hk]
  have hd : s \ insert u (spanSet v x) = s.erase u \ spanSet v x := by
    ext y
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  rwa [hd]

end
end RenewalQEC.Distance.Surface.Square.Column
