import RenewalQEC.GPeel

/-! # G.5. A disjoint family of trails with a closed remainder -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

abbrev Family (m : ℕ) := Finset (Support m)
def sites (C : Family m) := C.biUnion id
def good (C : Family m) :=
  (∀ c ∈ C, admissible c) ∧ (C : Set (Support m)).PairwiseDisjoint id

def closed (s : Support m) := balance s none ∧ ∀ u ∈ s, ¬ loose u

theorem sites_mem {y : Pos m} {C : Family m} : y ∈ sites C ↔ ∃ c ∈ C, y ∈ c :=
  mem_biUnion

theorem sites_add (c : Support m) (C : Family m) : sites (insert c C) = c ∪ sites C := by
  simp [sites]

theorem disjoint_add {s c : Support m} {C : Family m} (hc : admissible c) (hh : good C)
    (hs : sites C ⊆ s \ c) : good (insert c C) := by
  have hd (a : Support m) (ha : a ∈ C) : Disjoint c a := by
    exact disjoint_left.mpr fun u hu hm => (mem_sdiff.mp
      (hs (sites_mem.mpr ⟨a,ha,hm⟩))).2 hu
  refine ⟨fun a ha => ?_,?_⟩
  · rcases mem_insert.mp ha with he |he
    · rwa [he]
    exact hh.1 a he
  intro a ha b hb hn
  change Disjoint a b
  rcases mem_insert.mp ha with he|he <;> rcases mem_insert.mp hb with hf|hf
  · exact (hn (he.trans hf.symm)).elim
  · rw [he]; exact hd b hf
  · rw [hf]; exact (hd a he).symm
  exact hh.2 he hf hn

theorem decompose (s : Support m) (ho : off s) (h : balance s none) :
    ∃ C : Family m, good C ∧ sites C ⊆ s ∧ closed (s \ sites C) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h0 : ∀ u ∈ s, ¬loose u
    · refine ⟨∅,by simp [good],by simp [sites],?_⟩
      simpa [sites] using (show closed s from ⟨h,h0⟩)
    push Not at h0
    obtain ⟨u,hu,hl⟩ := h0
    obtain ⟨c,hc,ha,hb⟩ := peel ho h u hu hl
    have hlt : s \ c ⊂ s := by
      refine ⟨sdiff_subset,?_⟩
      obtain ⟨v,hv⟩ := card_pos.mp (valid_size ha)
      exact fun hs => (mem_sdiff.mp (hs (hc hv))).2 hv
    obtain ⟨C,hC,hs,hz⟩ := ih _ hlt (off_subset ho sdiff_subset) hb
    refine ⟨insert c C,disjoint_add ha hC hs,?_,?_⟩
    · rw [sites_add]
      exact union_subset hc (hs.trans sdiff_subset)
    have he : s \ sites (insert c C) = (s \ c) \ sites C := by
      rw [sites_add]
      ext y
      simp only [mem_sdiff,mem_union]
      tauto
    rwa [he]

end
end RenewalQEC.Distance.Surface.Square.Column
