import RenewalQEC.GSpliceCost

/-! # G.5. Counting the remaining cap rows after two disjoint runs -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
open scoped Classical
variable {m n M : ℕ} {c : Choice m} {d : Choice n}

def Rail.used (R : Rail c M) : Finset (Axis M) :=
  univ.image fun z : R.Slot => ⟨R.index z,lt_of_lt_of_le (R.band z).2 R.room⟩

theorem Rail.used_size (R : Rail c M) : R.used.card = (2*R.pairs)*R.n := by
  let e (z : R.Slot) : Axis M := ⟨R.index z,lt_of_lt_of_le (R.band z).2 R.room⟩
  have hi : Function.Injective e := fun _ _ h => R.index_inj (congrArg Fin.val h)
  unfold Rail.used
  rw [card_image_of_injective _ hi]
  simp [Rail.Slot,Rail.Count]

theorem Rail.used_band (R : Rail c M) {i : Axis M} (h : i ∈ R.used) :
    R.start ≤ i.val ∧ i.val < R.finish ∧ i ∉ R.plan.capRows := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  refine ⟨(R.band z).1,(R.band z).2,?_⟩
  intro hx
  have he : R.select ⟨R.index z,lt_of_lt_of_le (R.band z).2 R.room⟩ = none :=
    (mem_filter.mp hx).2
  rw [R.selects (z := z) rfl] at he
  contradiction

theorem two_pins (R : Rail c M) (S : Rail d M) (h : R.finish ≤ S.start) :
    (R.plan.capRows ∩ S.plan.capRows).card + ((2*R.pairs)*R.n+(2*S.pairs)*S.n) ≤ 2*M+1 := by
  have he : Disjoint R.used S.used := by
    rw [disjoint_left]
    intro i hx hy
    exact ((R.used_band hx).2.1.trans_le h).not_ge (S.used_band hy).1
  have hd : Disjoint (R.plan.capRows ∩ S.plan.capRows) (R.used ∪ S.used) := by
    rw [disjoint_left]
    intro i hi hj
    rcases mem_union.mp hj with hh|hh
    · exact (R.used_band hh).2.2 (mem_inter.mp hi).1
    exact (S.used_band hh).2.2 (mem_inter.mp hi).2
  have hh := card_le_univ ((R.plan.capRows ∩ S.plan.capRows) ∪ (R.used ∪ S.used))
  rw [card_union_of_disjoint hd,card_union_of_disjoint he,R.used_size,S.used_size] at hh
  exact hh.trans_eq (Fintype.card_fin _)

end
end RenewalQEC.Distance.Surface.Square
