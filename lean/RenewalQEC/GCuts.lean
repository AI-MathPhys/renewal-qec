import RenewalQEC.GHalves

/-! # G.5. End cuts from a cap on the total number of disagreements -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Finset
variable {m n b : ℕ}

def disagreements (s : Pair m) := ∑ a, (sites s a).card

theorem thin (s : Pair m) (e : Fin n → Axis m) (he : Function.Injective e)
    (h : disagreements s < n*(b+1)) : ∃ j, (sites s (e j)).card ≤ b := by
  by_contra! hn
  have hh : n*(b+1) ≤ ∑ j, (sites s (e j)).card := by
    simpa using (sum_le_sum (s := univ) fun j _ => Nat.succ_le_of_lt (hn j))
  have hl : (∑ j, (sites s (e j)).card) ≤ disagreements s := by
    unfold disagreements
    rw [← sum_image (f := fun i => (sites s i).card) he.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  exact (not_le.mpr h) (hh.trans hl)

def low (a : Axis m) := if a.val = 0 then 1 else a.val-1

def goodCut (s : Pair m) (n b : ℕ) (a z : Axis m) :=
  a.val < n ∧ 2*m < z.val+n ∧ a ≤ z ∧
  2*m+1 ≤ (z.val+1-a.val)+2*n ∧
  odd (delta s (low a) a) ∧ odd (delta s z.val z) ∧
  (support3 (delta s (low a) a)).card ≤ b ∧ (support3 (delta s z.val z)).card ≤ b

theorem end_cuts {s : Pair m} {o : Out m} (hl : outcome s.1 = o)
    (hr : outcome s.2 = opposite o) (hn : n ≤ m+1)
    (h : disagreements s < n*(b+1)) : ∃ a z, goodCut s n b a z := by
  let l (j : Fin n) : Axis m := ⟨j.val,by omega⟩
  let u (j : Fin n) : Axis m := ⟨2*m-j.val,by omega⟩
  have he : Function.Injective l := fun _ _ e => Fin.ext (congrArg (@Fin.val (2*m+1)) e)
  have hf : Function.Injective u := by
    intro i j e
    have he' := congrArg Fin.val e
    simp only [u] at he'
    omega
  obtain ⟨i,hi⟩ := thin s l he h
  obtain ⟨j,hj⟩ := thin s u hf h
  refine ⟨l i,u j,i.isLt,?_,?_,?_,odd_delta hl hr _ _,odd_delta hl hr _ _,
    (sparse_delta _ _ _).trans hi,(sparse_delta _ _ _).trans hj⟩ <;>
    simp only [l,u,Fin.le_def] <;> omega

end
end RenewalQEC.Distance.Surface.Square
