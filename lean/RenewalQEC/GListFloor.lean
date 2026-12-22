import RenewalQEC.GDebit
import RenewalQEC.GListCap

/-! # G.1. Both directions of the finite-list classification -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset Interval Filter Topology
variable {K m : ℕ} {p B : ℝ} {V : Set ℝ}

theorem charged_sum (P : Law K m p) (ha : 16*p ≤ P.a) (δ : Rule K m) :
    √((2:ℝ)*m+2)*(∑ y, charged P δ y) ≤
      (32+5*(K:ℝ))*((risk P.tab δ-bayesRisk P.tab)/bayesRisk P.tab) := by
  have hr := (top_pos m P.hp P.posA).trans_le (P.floor P.posA le_rfl)
  have hb := P.base_pos
  unfold charged
  rw [← sum_div,← excessRisk_eq_sum,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) hr]
  linarith only [mul_le_mul_of_nonneg_right (P.oracle_upper ha)
    (sub_nonneg.mpr (bayesRisk_le_risk P.tab δ))]

theorem list_floor (P Q : Law K m p) (ha : 16*p ≤ P.a) (hb : 16*p ≤ Q.a) :
    let n := 2*m+1
    √((2:ℝ)*m+2)*(overlap P.scaled (Q.rival true) n - bad P.scaled Q.scaled n -
      bad Q.scaled P.scaled n - constants P.scaled Q.scaled n) ≤
      8*(32+5*(K:ℝ))*minimax P.tab Q.tab := by
  obtain ⟨δ,hδ⟩ := minimax_attained P.tab Q.tab
  let f := fun y => charged P δ y + charged Q δ y
  have hf := four_to_one P.posK f (fun y => add_nonneg (charged_nn _ _ _) (charged_nn _ _ _))
  have hu := sum_le_sum (s := univ) fun z _ => compare_point P Q δ z
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,(invert _).sum_comp
    (bill Q.scaled P.scaled)] at hu
  have h1 (U W : Boundary → ℝ) :
      (∑ z : EdgeVec m, bill U W z) = bad U W (2*m+1) := by
    unfold bill; rw [sum_comm]; rfl
  have h2 : (∑ z : EdgeVec m, fixedCost P.scaled Q.scaled z) =
      constants P.scaled Q.scaled (2*m+1) := by
    unfold fixedCost; rw [sum_comm]; simp [constants]
  rw [h1,h1,h2] at hu
  have h3 : overlap P.scaled (Q.rival true) (2*m+1) - bad P.scaled Q.scaled (2*m+1) -
      bad Q.scaled P.scaled (2*m+1) - constants P.scaled Q.scaled (2*m+1) ≤ 4*∑ y, f y := by
    change (∑ z : EdgeVec m, share P.scaled Q.scaled z) - _ - _ - _ ≤ _
    unfold f at *
    linarith only [hu,hf]
  refine (mul_le_mul_of_nonneg_left h3 (sqrt_nonneg _)).trans ?_
  unfold f
  rw [sum_add_distrib,← hδ,relative]
  have hc : 0 ≤ 32+5*(K:ℝ) := by positivity
  let a := (risk P.tab δ-bayesRisk P.tab)/bayesRisk P.tab
  let b := (risk Q.tab δ-bayesRisk Q.tab)/bayesRisk Q.tab
  have hp := mul_le_mul_of_nonneg_left (le_max_left a b) hc
  have hq := mul_le_mul_of_nonneg_left (le_max_right a b) hc
  unfold a b at hp hq
  linarith only [charged_sum P ha δ,charged_sum Q hb δ,hp,hq]

theorem list_lower (G : Model K p) (hv : V ⊆ Set.Ioo 0 1) (h : Largest K p V B)
    (hb : 1 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, c*B^(2*m+1) ≤ D K m p V := by
  obtain ⟨v,hv',w,hw',hne,he⟩ := h.1
  have u := hv hv'
  have r := hv hw'
  obtain ⟨c,k,hc,_,hl⟩ := pair_sharp G u r true
  obtain ⟨t,ht,hz,_⟩ := pair_min G u r
  rw [he] at hz
  have hp := G.hp
  have h1 := bad_small G u r hne ht hz hb (show 0 < c/16 by positivity)
  have ht' : 1-t ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have h2 := bad_small G r u hne.symm ht' ((Z_reverse K p v w t).trans hz) hb
    (show 0 < c/16 by positivity)
  have h3 := constant_small (posA G u) (posA G r) ht hz (show 0 < c/16 by positivity)
  have ho : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 2*m+1 by omega) tendsto_id
  refine ⟨c/(16*(32+5*(K:ℝ))),by positivity,?_⟩
  filter_upwards [distance_grows K,ho.eventually h1,ho.eventually h2,ho.eventually h3]
    with m hd h4 h5 h6
  have hw := hv.trans Set.Ioo_subset_Ico_self
  rw [G.paper_penalty hw]
  refine le_trans ?_ (G.pair_lower hw hv' hw' m)
  have hh := list_floor (G.law hd u) (G.law hd r) (G.physical hd u).largeA (G.physical hd r).largeA
  have h7 := (hl (2*m+1)).1
  rw [he] at h7
  have h8 : (↑(2*m+1):ℝ)+1 = 2*m+2 := by push_cast; ring
  rw [h8] at h7 h4 h5 h6
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change √((2:ℝ)*m+2)*(overlap (A K p v) (A K p w ∘ toggle true) (2*m+1) -
    bad (A K p v) (A K p w) (2*m+1) - bad (A K p w) (A K p v) (2*m+1) -
    constants (A K p v) (A K p w) (2*m+1)) ≤
    8*(32+5*(K:ℝ))*minimax (table K m p v) (table K m p w) at hh
  linarith only [h4,h5,h6,h7,hh]

theorem finite_list (G : Model K p) (hf : V.Finite) (hn : V.Nontrivial)
    (hv : V ⊆ Set.Ioo 0 1) :
    ∃ B, Largest K p V B ∧ 0 < B ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, D K m p V ≤ C*B^(2*m+1)) ∧
      (1 ≤ B → ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, c*B^(2*m+1) ≤ D K m p V) := by
  obtain ⟨B,h⟩ := largest_exists K p hf hn
  obtain ⟨a,ha,b,hb,_,he⟩ := h.1
  exact ⟨B,h,(pair_pos G (hv ha) (hv hb)).trans_eq he,list_upper G hf hv h,list_lower G hv h⟩

end
end RenewalQEC.Distance.SuppG
