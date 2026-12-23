import RenewalQEC.GBoxResult
import RenewalQEC.GTiltSquare

/-! # D.4. Common tail and mean constants for a family of models -/
namespace RenewalQEC.Distance.Surface.Square.Boxes
noncomputable section
open Finset Real
open scoped Classical
variable {m L k n s : ℕ} {F S : Finset (Pos m)} {u v : Pos m} {z : Pair m}

open Filter Topology
variable {p v w q r t B R : ℝ}

theorem volume_bound (z : Pair m) (hL : 0 < L) (F : Finset (Pos m)) :
    disagreements z ≤ (F.card + (added L F z).card)*L^2 := by
  rw [volume]
  let T := F ∪ added L F z
  have hs : (univ.filter fun u : Pos m => z.1.1 u ≠ z.2.1 u) ⊆ T.biUnion (cell L) := by
    intro x hx
    refine mem_biUnion.mpr ⟨tile L x,?_,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    by_cases h : tile L x ∈ F
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩),h⟩)
  refine (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum fun _ _ => area hL _).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_union_le _ _)

theorem threshold (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hh : bulk p r < 1/2) (hL : 4 ≤ L)
    (h1 : 100*(L:ℝ)^2*rho p r^L ≤ (exp (-1)/8^4)^64)
    (h2 : (2*bound v w r+2)*(side m:ℝ) ≤ s) (h3 : (rim m L).card ≤ s) :
    (∑ z : Out m × Pair m, if 2*s*L^2 < disagreements (coupled z.2) then
      tiltMass m p v w q r t z else 0) ≤ exp (-(side m:ℝ)) := by
  refine le_trans ?_ ((patch_tail h hw ht hh hL h3).trans
    (P6_tail (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]) h2
      (by omega) (by unfold rho; positivity) h1))
  refine sum_le_sum fun z _ => ?_
  split
  · rename_i hx
    refine le_of_eq (if_pos ?_).symm
    by_contra! hn
    exact hx.not_ge ((volume_bound _ (by omega : 0 < L) (rim m L)).trans
      (Nat.mul_le_mul_right _ (by omega)))
  exact ite_nonneg (tilt_nn h hw ht _) le_rfl

theorem uniform_tail (hR : 0 ≤ R) (hr : R < 1) (B : ℝ) :
    ∃ C : ℕ, ∀ ⦃p v w q r : ℝ⦄, Params p v q r → w ∈ Set.Ioo (0:ℝ) 1 →
      bulk p r < 1/2 → rho p r ≤ R → bound v w r ≤ B →
      ∀ m : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∑ z : Out m × Pair m, if C*side m < disagreements (coupled z.2)
        then tiltMass m p v w q r t z else 0) ≤ exp (-(side m:ℝ)) := by
  obtain ⟨L,h1,hL⟩ := ((choose_box hR hr).and (eventually_ge_atTop 4)).exists
  obtain ⟨a,ha⟩ := exists_nat_gt (2*B+2)
  let A := 605+a
  refine ⟨2*A*L^2,?_⟩
  intro p v w q r h hw hh hu hb m t ht
  rw [show 2*A*L^2*side m = 2*(A*side m)*L^2 by ring]
  apply threshold h hw ht hh hL
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by unfold rho; positivity) hu L) (by positivity)).trans h1.le
  · rw [Nat.cast_mul]
    have hx : (a:ℝ) ≤ A := by exact_mod_cast (show a ≤ A by unfold A; omega)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact (rim_size m hL).trans (Nat.mul_le_mul (show 605 ≤ A by unfold A; omega)
      (Nat.succ_le_succ (Nat.div_le_self _ _)))

end
end RenewalQEC.Distance.Surface.Square.Boxes
