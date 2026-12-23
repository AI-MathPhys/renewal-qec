import RenewalQEC.GRailSeams

/-! # G.5. Exhausting the possible positions of every gate -/
namespace RenewalQEC.Distance.Surface.Square.Rail
noncomputable section
open Real Finset
open scoped Classical
variable {m M : ℕ} {c : Choice m} (R : Rail c M)

theorem free_edge (J : Fin (2*M))
    (h : J.val+1 < R.start ∨ R.finish ≤ J.val) : seam R.plan c J := by
  have ho := R.nonempty
  refine ⟨R.skip_gate J (by omega),?_,blank c.2.1,.inl ⟨R.skip_row _
    (by simp only [Fin.val_castSucc]; omega),rfl⟩,
    .inl ⟨R.skip_row _ (by simp only [Fin.val_succ]; omega),rfl⟩⟩
  change R.markEdge J = false
  rw [markEdge,decide_eq_false_iff_not]
  omega

theorem legal (hs : 0 < R.start) : follows R.plan c := by
  refine ⟨⟨0,blank c.2.1,.inl ⟨R.skip_row 0 (.inl hs),rfl⟩⟩,fun J => ?_⟩
  by_cases hl : J.val < R.start
  · by_cases h : J.val+1 = R.start
    · have hb : R.plan.border J = true := by
        change R.markEdge J = true
        rw [markEdge,decide_eq_true_eq]
        exact .inl h
      exact .inr (.inr ⟨hb,.inl ⟨.inl ⟨R.skip_row _ (.inl hl),rfl⟩,R.first_endpoint h h⟩⟩)
    exact .inr (.inl (R.free_edge J (.inl (by omega))))
  by_cases hr : R.finish ≤ J.val
  · exact .inr (.inl (R.free_edge J (.inr hr)))
  obtain ⟨z,he⟩ := R.cover (le_of_not_gt hl) (lt_of_not_ge hr)
  by_cases h : z.2.val+1 < R.n
  · exact .inl (R.middle he h)
  have hh : z.2.val+1 = R.n := by omega
  by_cases hk : z.1.val+1 < 2*R.pairs
  · exact .inr (.inl (R.turn he hh hk))
  exact .inr (.inr (R.final_turn he hh (by have hx : z.1.val < 2*R.pairs := z.1.isLt; omega)))

theorem pins :
    R.plan.capRows.card + (2*R.pairs)*R.n ≤ 2*M+1 := by
  let e (z : R.Slot) : Axis M := ⟨R.index z,lt_of_lt_of_le (R.band z).2 R.room⟩
  have hi : Function.Injective e := fun _ _ h => R.index_inj (congrArg Fin.val h)
  have hdis : Disjoint R.plan.capRows (univ.image e) := by
    rw [disjoint_left]
    intro i h1 h2
    obtain ⟨z,_,rfl⟩ := mem_image.mp h2
    have he : R.select (e z) = none := (mem_filter.mp h1).2
    rw [R.selects (z := z) rfl] at he
    contradiction
  have h := card_le_univ (R.plan.capRows ∪ univ.image e)
  rw [card_union_of_disjoint hdis,card_image_of_injective _ hi] at h
  simpa only [card_univ,Slot,Count,Axis,Fintype.card_prod,Fintype.card_fin] using h

theorem marked : R.plan.joins.card ≤ 2 := by
  let S : Finset ℕ := {R.start,R.finish}
  have hh : R.plan.joins.image (fun j => j.val+1) ⊆ S := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    have he : R.markEdge j = true := (mem_filter.mp hj).2
    simpa [S,markEdge] using he
  have hi : Function.Injective (fun j : Fin (2*M) => j.val+1) := by
    intro i j h; exact Fin.ext (Nat.succ.inj h)
  rw [← card_image_of_injective _ hi]
  exact (card_le_card hh).trans (card_le_two)

end
end RenewalQEC.Distance.Surface.Square.Rail
