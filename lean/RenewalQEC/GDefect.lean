import RenewalQEC.GInnerPorts

/-! # G.5. Erasing one edge of a disagreement trail moves the unique parity defect -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def factor (g : Gate m) (u : Pos m) : ℝ := if g ∈ ports u then -1 else 1
def target (p : Option (Gate m)) (g : Gate m) : ℝ := if p = some g then -1 else 1
def balance (s : Finset (Pos m)) (p : Option (Gate m)) :=
  ∀ g, ∏ u ∈ s, factor g u = target p g

theorem next_edge {s : Finset (Pos m)} {g : Gate m} (h : balance s (some g)) :
    ∃ u ∈ s, g ∈ ports u := by
  by_contra! hn
  have he : ∏ u ∈ s, factor g u = 1 := prod_eq_one fun u hu => if_neg (hn u hu)
  rw [h] at he
  norm_num [target] at he

theorem erase_balance {s : Finset (Pos m)} {u : Pos m} {p q : Option (Gate m)}
    (h : balance s p) (hu : u ∈ s)
    (he : ∀ g, factor g u*target p g = target q g) : balance (s.erase u) q := by
  intro g
  rw [← he,← h,← mul_prod_erase _ (factor g) hu,← mul_assoc]
  have hs : factor g u*factor g u = 1 := by unfold factor; split <;> norm_num
  rw [hs,one_mul]

theorem erase_start {s : Finset (Pos m)} {u : Pos m} (h : balance s none)
    (hu : u ∈ s) (hl : loose u) :
    (ports u = ∅ ∧ balance (s.erase u) none) ∨
      ∃ g ∈ ports u, balance (s.erase u) (some g) := by
  rcases (ports u).eq_empty_or_nonempty with he|⟨g,hg⟩
  · exact .inl ⟨he,erase_balance h hu (by simp [factor,target,he])⟩
  refine .inr ⟨g,hg,erase_balance h hu fun k => ?_⟩
  have he : k ∈ ports u ↔ g = k := ⟨fun hk => card_le_one.mp hl _ hg _ hk,by rintro rfl; exact hg⟩
  simp [factor,target,he]

theorem erase_next {s : Finset (Pos m)} {g : Gate m} {u : Pos m}
    (h : balance s (some g)) (hu : u ∈ s) (hg : g ∈ ports u) :
    (loose u ∧ balance (s.erase u) none) ∨
      (¬loose u ∧ ∃ k ∈ ports u, k ≠ g ∧ balance (s.erase u) (some k)) := by
  by_cases hl : loose u
  · refine .inl ⟨hl,erase_balance h hu fun k => ?_⟩
    have he : k ∈ ports u ↔ g = k := ⟨fun hk => card_le_one.mp hl _ hg _ hk,by rintro rfl; exact hg⟩
    by_cases e : g = k <;> simp [factor,target,he,e]
  have hn : ((ports u).erase g).Nonempty := by
    rw [← card_pos,card_erase_of_mem hg]
    unfold loose at hl
    omega
  obtain ⟨k,hk⟩ := hn
  obtain ⟨hne,hm⟩ := mem_erase.mp hk
  have h1 : ((ports u).erase g).card ≤ 1 := by
    rw [card_erase_of_mem hg]; have := ports_card u; omega
  refine .inr ⟨hl,k,hm,hne,erase_balance h hu fun j => ?_⟩
  by_cases he : j = g
  · subst j; simp [factor,target,hg,hne]
  have hh : j ∈ ports u ↔ k = j := ⟨fun hj =>
    card_le_one.mp h1 _ hk _ (mem_erase.mpr ⟨he,hj⟩),by rintro rfl; exact hm⟩
  simp [factor,target,hh,Ne.symm he]

end
end RenewalQEC.Distance.Surface.Square.Column
