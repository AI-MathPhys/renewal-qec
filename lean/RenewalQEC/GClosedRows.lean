import RenewalQEC.GDecompose

/-! # G.5. Closed remainders have even crossing parity on every row -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def cross (s : Support m) (i : Axis m) : ℝ :=
  ∏ u ∈ s, if u.1 = i then (-1:ℝ) else 1

theorem closed_ports {u : Pos m} (h : ¬loose u) (g : Gate m) :
    g ∈ ports u ↔ touches g u := by
  rw [mem_ports]
  refine and_iff_left_of_imp fun ht => ?_
  intro he
  exact h (contact_loose u g.1 (by rwa [← he]))

theorem level_product {u : Pos m} (h : ¬loose u) (i : Fin (2*m)) :
    ∏ k, factor (i,k) u =
      (if u.1 = i.castSucc then (-1:ℝ) else 1)*(if u.1 = i.succ then (-1:ℝ) else 1) := by
  have hn : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  by_cases ha : u.1 = i.castSucc
  · simp [factor,closed_ports h,touches,ha,hn]
  by_cases hb : u.1 = i.succ
  · simp [factor,closed_ports h,touches,hb,Ne.symm hn]
  simp [factor,closed_ports h,touches,ha,hb]

theorem closed_even {s : Support m} (h : closed s) (i : Axis m) : cross s i = 1 := by
  induction i using Fin.induction with
  | zero =>
    refine prod_eq_one fun u hu => if_neg ?_
    exact fun he => h.2 u hu (leaf_loose u (.inl he))
  | succ i ih =>
    have he : cross s i.castSucc * cross s i.succ = 1 := by
      rw [cross,cross,← prod_mul_distrib]
      calc
        _ = ∏ u ∈ s, ∏ k, factor (i,k) u := prod_congr rfl fun u hu =>
          (level_product (h.2 u hu) i).symm
        _ = 1 := by
          rw [prod_comm]
          exact prod_eq_one fun k _ => (h.1 (i,k)).trans (by simp [target])
    rwa [ih,one_mul] at he

theorem closed_remove {s c : Support m} (hc : c ⊆ s) (h : closed (s \ c)) (i : Axis m) :
    cross s i = cross c i := by
  have he : cross (s \ c) i * cross c i = cross s i := prod_sdiff hc
  rwa [closed_even h,one_mul,eq_comm] at he

theorem disjoint_cover (s : Support m) (ho : off s) (h : balance s none) :
    ∃ C : Family m, good C ∧ sites C ⊆ s ∧ ∀ i, cross s i = cross (sites C) i := by
  obtain ⟨C,hC,hs,he⟩ := decompose s ho h
  exact ⟨C,hC,hs,closed_remove hs he⟩

end
end RenewalQEC.Distance.Surface.Square.Column
