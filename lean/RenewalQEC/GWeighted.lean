import RenewalQEC.GListCap
import RenewalQEC.GSyndrome

/-! # G.3. Side-information-weighted choice between two full class rules -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset Interval
variable {K m : ℕ} {p a b : ℝ} (P Q : Law K m p)

def centre (P Q : Law K m p) := moment P.scaled (Q.scaled ∘ toggle true) (1/2)
def halfBill (P Q : Law K m p) (z : EdgeVec m) :=
  ∑ t : Bool, √(iidMass P.scaled z*iidMass Q.scaled (toggle t ∘ z))

theorem half_nn (z : EdgeVec m) : 0 ≤ halfBill P Q z := sum_nonneg fun _ _ => sqrt_nonneg _

theorem half_total : ∑ z, halfBill P Q z = 2*centre P Q^(2*m+1) := by
  have h1 (s : Bool) : ∑ z : EdgeVec m, √(iidMass P.scaled z*iidMass Q.scaled (toggle s ∘ z)) =
      moment P.scaled (Q.scaled ∘ toggle s) (1/2) ^ (2*m+1) := by
    have hh := Interval.product_affinity (fun i => (P.scaled_pos i).le)
      (show ∀ i, 0 ≤ (Q.scaled ∘ toggle s) i from fun _ => (Q.scaled_pos _).le) (2*m+1)
    refine hh.trans ?_
    unfold moment siteAffinity
    simp only [show (1:ℝ)-1/2=1/2 by norm_num,← sqrt_eq_rpow,sqrt_mul (P.scaled_pos _).le]
  have h2 : moment P.scaled (Q.scaled ∘ toggle false) (1/2) = centre P Q := by
    simp [centre,moment,Law.scaled,Law.atoms,edgePair,toggle,Fintype.sum_prod_type]
    ring
  unfold halfBill
  rw [sum_comm,Fintype.sum_bool,h1,h1,h2,two_mul (centre P Q ^ (2*m+1))]
  rfl

def follows (P Q : Law K m p) (a b : ℝ) (g : Row K m → Bool) :=
  ∀ y, g y ≠ P.opt y → P.opt y ≠ Q.opt y ∧
    a*(P.best y/P.base^(2*m+1)) ≤ b*(Q.best y/Q.base^(2*m+1))

theorem loss_bound (ha : 0 ≤ a) (hb : 0 ≤ b) {g : Row K m → Bool}
    (h : follows P Q a b g) {x : Pattern K m}
    (hr : 0 < a*(P.regretAt g x/P.base^(2*m+1))) :
    ∃ z, x = boundaryHist K z ∧ a*(P.regretAt g x/P.base^(2*m+1)) ≤
      √(a*b)*halfBill P Q z := by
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
    have hh := (min_eq_left hu).ge.trans (min_le_root hr.le (hr.trans_le hu).le)
    rw [mul_mul_mul_comm, sqrt_mul (mul_nonneg ha hb)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun s => √(iidMass P.scaled z*iidMass Q.scaled (toggle s ∘ z)))
        (fun _ _ => sqrt_nonneg _) (mem_univ t)) (sqrt_nonneg _))
  · exact False.elim (lt_irrefl _ hr')

theorem weighted (ha : 0 ≤ a) (hb : 0 ≤ b) {g : Row K m → Bool}
    (h : follows P Q a b g) :
    a*((risk P.tab (deterministicDecoder g)-bayesRisk P.tab)/P.base^(2*m+1)) ≤
      √(a*b)*(2*centre P Q^(2*m+1)) := by
  let F := fun x => a*(P.regretAt g x/P.base^(2*m+1))
  let e : EdgeVec m ↪ Pattern K m := ⟨boundaryHist K,boundary_inj P.posK⟩
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (P.excess_le g)
    (pow_nonneg P.base_pos.le _)) ha).trans ?_
  rw [sum_div,mul_sum,← half_total,mul_sum (s := (univ : Finset (EdgeVec m)))]
  change (∑ x, F x) ≤ _
  rw [← sum_subset (subset_univ (univ.map e)) (f := F) (by
    intro x _ hx
    by_contra hn
    have h0 : 0 ≤ P.regretAt g x := by
      unfold Law.regretAt; split; exact prod_nonneg fun _ _ => P.prob_nn _; exact le_rfl
    have h1 : 0 ≤ F x := mul_nonneg ha (div_nonneg h0 (pow_nonneg P.base_pos.le _))
    obtain ⟨z,hz,_⟩ := loss_bound P Q ha hb h (lt_of_le_of_ne h1 (Ne.symm hn))
    exact hx (mem_map.mpr ⟨z,mem_univ _,hz.symm⟩)),sum_map]
  refine sum_le_sum fun z _ => ?_
  rcases le_or_gt (F (boundaryHist K z)) 0 with hl|hl
  · exact hl.trans (mul_nonneg (sqrt_nonneg _) (half_nn P Q _))
  obtain ⟨w,hw,hh⟩ := loss_bound P Q ha hb h hl
  rw [← boundary_inj P.posK hw] at hh
  exact hh

end
end RenewalQEC.Distance.SuppG
