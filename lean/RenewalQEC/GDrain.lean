import RenewalQEC.GDefect

/-! # G.5. Following a parity defect until it exits at a free end -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def looseSet (s : Finset (Pos m)) := s.filter loose

theorem cons_trail {u v : Pos m} {g : Gate m} {p : Option (Gate m)}
    {n : ℕ} {x : Fin n → Pos m} (hg : g ∈ exits u p) (hv : g ∈ ports v)
    (hn : v ≠ u) (hx : x ∈ trails v (some g) n) : Fin.cons v x ∈ trails u p (n+1) := by
  rw [trails]
  exact mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨v,mem_erase.mpr
    ⟨hn,mem_filter.mpr ⟨mem_univ _,((mem_ports _ _).mp hv).1⟩⟩,mem_image.mpr ⟨x,hx,rfl⟩⟩⟩

theorem drain (s : Finset (Pos m)) (g : Gate m) (h : balance s (some g)) :
    ∃ v ∈ s, g ∈ ports v ∧ ∃ n, ∃ x ∈ trails v (some g) n,
      spanSet v x ⊆ s ∧ (spanSet v x).card = n+1 ∧
      (looseSet (spanSet v x)).card ≤ 1 ∧ balance (s \ spanSet v x) none := by
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    obtain ⟨v,hv,hm⟩ := next_edge h
    refine ⟨v,hv,hm,?_⟩
    rcases erase_next h hv hm with ⟨_,he⟩|⟨hl,k,hk,hn,he⟩
    · refine ⟨0,Fin.elim0,by simp [trails],?_⟩
      have hs : spanSet v (Fin.elim0 : Fin 0 → Pos m) = {v} := by simp [spanSet]
      rw [hs,sdiff_singleton_eq_erase]
      exact ⟨singleton_subset_iff.mpr hv,card_singleton _,
        (card_filter_le _ _).trans (card_singleton _).le,he⟩
    obtain ⟨w,hw,hw',n,x,hx,hs,hc,hu,hr⟩ := ih (s.erase v) (erase_ssubset hv) k he
    have hex : k ∈ exits v (some g) := mem_erase.mpr ⟨hn,(mem_filter.mp hk).1⟩
    refine ⟨n+1,Fin.cons w x,cons_trail hex hw' (mem_erase.mp hw).1 hx,?_⟩
    have hv' : v ∉ spanSet w x := fun e => (mem_erase.mp (hs e)).1 rfl
    rw [span_step,card_insert_of_notMem hv',hc]
    refine ⟨insert_subset hv (hs.trans (erase_subset _ _)),rfl,?_,?_⟩
    · simpa only [looseSet,filter_insert,if_neg hl] using hu
    have hd : s \ insert v (spanSet w x) = s.erase v \ spanSet w x := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [hd]
    exact hr

end
end RenewalQEC.Distance.Surface.Square.Column
