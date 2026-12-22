import RenewalQEC.GCuts

/-! # G.5. Counting adaptive choices without charging the number of histories -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Finset
variable {m n b : ℕ}

abbrev Nonzero3 := {z : Site 2 // z ≠ (flat 2 false,false)}

theorem seven : Fintype.card Nonzero3 = 7 := by
  rw [Fintype.card_subtype_compl (fun z : Site 2 => z = (flat 2 false,false)),
    Fintype.card_subtype_eq]
  simp [Site,Mask]

def expand3 (S : Finset (Fin (m+1))) (x : S → Nonzero3) : Vector3 m :=
  fun j => if h : j ∈ S then (x ⟨j,h⟩).val else (flat 2 false,false)

def option3 (m b : ℕ) : Finset (Vector3 m) :=
  (range (b+1)).biUnion fun k =>
    ((univ : Finset (Fin (m+1))).powersetCard k).biUnion fun S =>
      univ.image (expand3 S)

theorem included {x : Vector3 m} (hx : (support3 x).card ≤ b) :
    x ∈ option3 m b := by
  let S := support3 x
  let f (j : S) : Nonzero3 := ⟨x j.val,(mem_filter.mp j.property).2⟩
  refine mem_biUnion.mpr ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le hx),
    mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
      mem_image.mpr ⟨f,mem_univ _,?_⟩⟩⟩
  funext j
  by_cases hj : j ∈ S
  · rw [expand3,dif_pos hj]
  rw [expand3,dif_neg hj]
  exact (of_not_not (fun hn => hj (mem_filter.mpr ⟨mem_univ _,hn⟩))).symm

theorem option_count (m b : ℕ) : (option3 m b).card ≤
    ∑ k ∈ range (b+1), (m+1).choose k * 7^k := by
  refine card_biUnion_le.trans (sum_le_sum fun k _ => card_biUnion_le.trans ?_)
  let U := (univ : Finset (Fin (m+1))).powersetCard k
  calc
    _ ≤ ∑ _S ∈ U, 7^k := by
      refine sum_le_sum fun S hS => card_image_le.trans ?_
      rw [card_univ,Fintype.card_fun,seven,Fintype.card_coe,(mem_powersetCard.mp hS).2]
    _ = _ := by simp [U,card_powersetCard]

def choices (m b : ℕ) := (univ : Finset (Axis m × Axis m)) ×ˢ (option3 m b ×ˢ option3 m b)

theorem choice_count (m b : ℕ) : (choices m b).card ≤
    (2*m+1)^2*(∑ k ∈ range (b+1), (m+1).choose k * 7^k)^2 := by
  rw [choices,card_product,card_product,card_univ,Fintype.card_prod,Fintype.card_fin,
    sq,sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (option_count m b) (option_count m b))

theorem covered {p v w q r : ℝ} {o : Out m} {s : Pair m}
    (hs : kernel p v w q r o s ≠ 0) (hn : n ≤ m+1)
    (h : disagreements (coupled s) < n*(b+1)) :
    ∃ a z, goodCut (coupled s) n b a z ∧
      ((a,z),delta (coupled s) (low a) a,delta (coupled s) z.val z) ∈ choices m b := by
  obtain ⟨hl,hr⟩ := kernel_supported hs
  obtain ⟨a,z,hg⟩ := end_cuts hl hr hn h
  have ⟨_,_,_,_,_,_,h1,h2⟩ := hg
  exact ⟨a,z,hg,mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨included h1,included h2⟩⟩⟩

end
end RenewalQEC.Distance.Surface.Square
