import RenewalQEC.GUniformHalf

/-! # G.3. Charge a weighted decoder disagreement to the smaller mass -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset Interval
variable {K m : ℕ} {p a b : ℝ} (P Q : Law K m p)

def minBill (P Q : Law K m p) (a b : ℝ) (z : EdgeVec m) :=
  ∑ t : Bool, min (a*iidMass P.scaled z) (b*iidMass Q.scaled (toggle t ∘ z))

theorem minBill_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (z : EdgeVec m) : 0 ≤ minBill P Q a b z :=
  sum_nonneg fun _ _ => le_min (mul_nonneg ha (prod_nonneg fun _ _ => (P.scaled_pos _).le))
    (mul_nonneg hb (prod_nonneg fun _ _ => (Q.scaled_pos _).le))

theorem loss_min (ha : 0 ≤ a) (hb : 0 ≤ b) {g : Row K m → Bool}
    (h : follows P Q a b g) {x : Pattern K m}
    (hr : 0 < a*(P.regretAt g x/P.base^(2*m+1))) :
    ∃ z, x = boundaryHist K z ∧ a*(P.regretAt g x/P.base^(2*m+1)) ≤
      minBill P Q a b z := by
  have hr' := (div_pos_iff_of_pos_right (pow_pos P.base_pos _)).mp
    (pos_of_mul_pos_right hr ha)
  unfold Law.regretAt at hr'
  split at hr'
  · rename_i ht
    obtain ⟨he,hg⟩ := h (clean x) (by rw [ht.2]; exact ht.1)
    have hu := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (P.winner_le x ht.2) (pow_nonneg P.base_pos.le _)) ha).trans hg
    rw [Law.regretAt,if_pos ht] at hr
    obtain ⟨y,hy,hl,hl',hw⟩ := Q.best_support
      ((div_pos_iff_of_pos_right (pow_pos Q.base_pos _)).mp
        (pos_of_mul_pos_right (hr.trans_le hu) hb))
    obtain ⟨z,hx,_⟩ := P.disputed Q ((P.mass_pos _).mp hr') he
    obtain ⟨w,rfl,_⟩ := P.disputed Q hl' (by rw [hy]; exact he)
    obtain ⟨t,ht'⟩ := opposite_edges P.posK (hx ▸ hy.symm : clean (boundaryHist K z) =
      clean (boundaryHist K w)) (by rw [← hx,hl,← ht.2]; exact Ne.symm he)
    refine ⟨z,hx,?_⟩
    rw [Law.regretAt,if_pos ht,hx,Law.edge_mass,← Law.scaled_mass]
    rw [hw,hx,ht',Law.edge_mass,Law.edge_mass,← Law.scaled_mass,← Law.scaled_mass] at hu
    rw [hx,Law.edge_mass,← Law.scaled_mass] at hr
    exact (min_eq_left hu).ge.trans (single_le_sum
      (f := fun s => min (a*iidMass P.scaled z) (b*iidMass Q.scaled (toggle s ∘ z)))
      (fun _ _ => le_min (mul_nonneg ha (prod_nonneg fun _ _ => (P.scaled_pos _).le))
        (mul_nonneg hb (prod_nonneg fun _ _ => (Q.scaled_pos _).le))) (mem_univ t))
  · exact False.elim (lt_irrefl _ hr')

theorem weighted_min (ha : 0 ≤ a) (hb : 0 ≤ b) {g : Row K m → Bool}
    (h : follows P Q a b g) :
    a*((risk P.tab (deterministicDecoder g)-bayesRisk P.tab)/P.base^(2*m+1)) ≤
      ∑ t, shiftedBill P.scaled (Q.scaled ∘ toggle t) (2*m+1) a b := by
  let F := fun x => a*(P.regretAt g x/P.base^(2*m+1))
  let e : EdgeVec m ↪ Pattern K m := ⟨boundaryHist K,boundary_inj P.posK⟩
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (P.excess_le g)
    (pow_nonneg P.base_pos.le _)) ha).trans ?_
  unfold shiftedBill
  rw [sum_comm,sum_div,mul_sum]
  change (∑ x, F x) ≤ ∑ z, minBill P Q a b z
  rw [← sum_subset (subset_univ (univ.map e)) (f := F) (by
    intro x _ hx
    by_contra hn
    have h0 : 0 ≤ P.regretAt g x := by
      unfold Law.regretAt; split; exact prod_nonneg fun _ _ => P.prob_nn _; exact le_rfl
    have h1 : 0 ≤ F x := mul_nonneg ha (div_nonneg h0 (pow_nonneg P.base_pos.le _))
    obtain ⟨z,hz,_⟩ := loss_min P Q ha hb h (lt_of_le_of_ne h1 (Ne.symm hn))
    exact hx (mem_map.mpr ⟨z,mem_univ _,hz.symm⟩)),sum_map]
  refine sum_le_sum fun z _ => ?_
  rcases le_or_gt (F (boundaryHist K z)) 0 with hl|hl
  · exact hl.trans (minBill_nn P Q ha hb _)
  obtain ⟨w,hw,hh⟩ := loss_min P Q ha hb h hl
  rw [← boundary_inj P.posK hw] at hh
  exact hh

end
end RenewalQEC.Distance.SuppG
