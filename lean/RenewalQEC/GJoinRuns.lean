import RenewalQEC.GSplicePlace
import RenewalQEC.GPortions

/-! # G.5. A bounded-cost physical placement at arbitrary limiting proportions -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Filter
open scoped Classical
variable {M k l : ℕ} {p v w q r c s : ℝ} {T U : Block p v w q r}

def joinBudget (T U : Block p v w q r) :=
  (2*slack (height T.cut) (height U.cut)+1)*(2*max T.width U.width+1) +
    (2*(T.width+1)*2+2*(U.width+1)*2)

def jointMenu (T U : Block p v w q r) (k l : ℕ) := twoTypes (Fin (2*k)) (Fin (2*l)) T U

theorem join_runs (R : Rail T.cut M) (S : Rail U.cut M) (ha : 0 < R.start)
    (hb : R.finish < S.start) (hc : R.n = height T.cut) (hd : S.n = height U.cut)
    (hk : Counts (height T.cut) (height U.cut) M s R.pairs S.pairs)
    (hl : Affordable p v q r c) (hr : Affordable p w q r c) :
    Nonempty (Placement (jointMenu T U R.pairs S.pairs) M (joinBudget T U) c) := by
  have hpos : 0 < R.finish := lt_of_lt_of_le ha (Nat.le_add_right _ _)
  have hs : S.start ≤ 2*M+1 := le_trans (Nat.le_add_right _ _) S.room
  let A : Axis M := ⟨R.finish,hb.trans_le hs⟩
  have hD (i : Axis M) (hi : A ≤ i) : R.plan.row i = none := R.skip_row i (.inr hi)
  have hE (i : Axis M) (hi : i ≤ A) : S.plan.row i = none :=
    S.skip_row i (.inl (lt_of_le_of_lt (show i.val ≤ R.finish from hi) hb))
  let P : Splice R.Count S.Count T.width U.width (max T.width U.width) M :=
    ⟨R.plan,S.plan,max_le R.fits S.fits,A,hD _ le_rfl,hE _ le_rfl⟩
  refine P.placement (T := T) (U := U) (le_max_left _ _) (le_max_right _ _) hpos
    (R.legal ha) (S.legal (by omega)) hD hE ?_ hl hr
  have he := two_pins R S hb.le
  rw [hc,hd,Nat.mul_assoc,Nat.mul_assoc 2 S.pairs] at he
  have hu : P.freeRows.card ≤ 2*slack (height T.cut) (height U.cut)+1 := by
    change (R.plan.capRows ∩ S.plan.capRows).card ≤ _
    have := hk.caps
    omega
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ R.marked))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ S.marked)))

theorem place_counts (h : Counts (height T.cut) (height U.cut) M s k l)
    (ht : T.width ≤ M) (hu : U.width ≤ M)
    (hl : Affordable p v q r c) (hr : Affordable p w q r c) :
    Nonempty (Placement (jointMenu T U k l) M (joinBudget T U) c) := by
  have he := h.space
  obtain ⟨R,rfl,h1,ha,hb⟩ := pick_rail T.order ht h.first 1 (by rw [Nat.mul_assoc]; omega)
  have hroom : R.finish+1+1+(2*l)*height U.cut ≤ 2*M+1 := by
    unfold Rail.finish
    rw [h1,Nat.mul_assoc,Nat.mul_assoc 2 l]
    omega
  obtain ⟨S,rfl,h2,hc,_⟩ := pick_rail U.order hu h.second (R.finish+1) hroom
  exact join_runs R S ha hc h1 h2 h hl hr

theorem mixed_placement (T U : Block p v w q r) (hs : s ∈ rangeT)
    (hl : Affordable p v q r c) (hr : Affordable p w q r c) :
    ∀ᶠ M : ℕ in atTop, ∃ k l, Counts (height T.cut) (height U.cut) M s k l ∧
      Nonempty (Placement (jointMenu T U k l) M (joinBudget T U) c) := by
  filter_upwards [eventually_ge_atTop T.width,eventually_ge_atTop U.width,
    eventually_ge_atTop (slack (height T.cut) (height U.cut))] with M ht hu hm
  obtain ⟨k,l,h⟩ := portions (Nat.cast_pos.mp T.size) (Nat.cast_pos.mp U.size) hs hm
  exact ⟨k,l,h,place_counts h ht hu hl hr⟩

end
end RenewalQEC.Distance.Surface.Square
