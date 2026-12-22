import RenewalQEC.GSharp

/-! # G.1. A simultaneous rule for arbitrary finite lists, excluding self-pairs -/
namespace RenewalQEC.Distance
noncomputable section
open Real Finset
variable {K m : ℕ} {p : ℝ} {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]

namespace Law
variable (P : Law K m p)

theorem base_pos : 0 < P.base := lt_of_lt_of_le P.aff_pos (le_max_right _ _)
def scaled (z : Boundary) := P.atoms z / P.base
theorem scaled_pos (z) : 0 < P.scaled z := by
  refine div_pos ?_ P.base_pos
  rcases z with ⟨_|_,_|_⟩ <;> first | exact P.posA | exact P.hb | exact P.hc

theorem scaled_mass (z : EdgeVec m) :
    iidMass P.scaled z = P.edgeWeight z / P.base^(2*m+1) := by
  simp only [iidMass,scaled,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rfl

end Law
namespace SuppG
variable (P : ι → Law K m p)

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
def score (y : Row K m) (i : ι) := (P i).best y/(P i).base^(2*m+1)

def budget (i : ι) (z : EdgeVec m) :=
  ∑ j ∈ univ.erase i, ∑ t : Bool,
    min (iidMass (P i).scaled z) (iidMass (P j).scaled (toggle t ∘ z))

omit [Nonempty ι] in
theorem budget_nn (i : ι) (z) : 0 ≤ budget P i z :=
  sum_nonneg fun j _ => sum_nonneg fun _ _ => le_min
    (prod_nonneg fun _ _ => ((P i).scaled_pos _).le)
    (prod_nonneg fun _ _ => ((P j).scaled_pos _).le)

omit [Nonempty ι] in
theorem witness (a : Row K m → ι) (h : ∀ y i, score P y i ≤ score P y (a y))
    (i : ι) (x : Pattern K m) (g : Row K m → Bool) (hg : ∀ y, g y = (P (a y)).opt y)
    (hr : 0 < (P i).regretAt g x) :
    ∃ z, x = boundaryHist K z ∧
      (P i).regretAt g x / (P i).base^(2*m+1) ≤ budget P i z := by
  unfold Law.regretAt at hr
  split at hr
  · rename_i ht
    let j := a (clean x)
    have he : (P i).opt (clean x) ≠ (P j).opt (clean x) := by
      rw [ht.2,← show g (clean x) = (P j).opt (clean x) from hg _]
      exact Ne.symm ht.1
    have hji : j ≠ i := fun hj => he (by rw [hj])
    have hu : iidMass (P i).prob x/(P i).base^(2*m+1) ≤
        (P j).best (clean x)/(P j).base^(2*m+1) :=
      (div_le_div_of_nonneg_right ((P i).winner_le x ht.2)
        (pow_nonneg (P i).base_pos.le _)).trans (h _ _)
    have hs := (div_pos hr (pow_pos (P i).base_pos _)).trans_le hu
    obtain ⟨y,hy,hl,hl',hw⟩ := (P j).best_support
      ((div_pos_iff_of_pos_right (pow_pos (P j).base_pos _)).mp hs)
    obtain ⟨z,hx,_⟩ := (P i).disputed (P j) (((P i).mass_pos _).mp hr) he
    obtain ⟨w,rfl,_⟩ := (P i).disputed (P j) hl' (by rw [hy]; exact he)
    obtain ⟨t,ht'⟩ := opposite_edges (P i).posK (hx ▸ hy.symm : clean (boundaryHist K z) =
      clean (boundaryHist K w)) (by rw [← hx,hl,← ht.2]; exact Ne.symm he)
    refine ⟨z,hx,?_⟩
    rw [Law.regretAt,if_pos ht,hx,Law.edge_mass,← Law.scaled_mass]
    rw [hw,hx,ht',Law.edge_mass,Law.edge_mass,← Law.scaled_mass,← Law.scaled_mass] at hu
    unfold budget
    refine le_trans ?_ (single_le_sum (fun b _ => sum_nonneg fun _ _ => le_min
      (prod_nonneg fun _ _ => ((P i).scaled_pos _).le)
      (prod_nonneg fun _ _ => ((P b).scaled_pos _).le)) (mem_erase.mpr ⟨hji,mem_univ j⟩))
    exact (min_eq_left hu).ge.trans (single_le_sum (f := fun b =>
      min (iidMass (P i).scaled z) (iidMass (P j).scaled (toggle b ∘ z))) (fun _ _ => le_min
      (prod_nonneg fun _ _ => ((P i).scaled_pos _).le)
      (prod_nonneg fun _ _ => ((P j).scaled_pos _).le)) (mem_univ t))
  · exact False.elim (lt_irrefl _ hr)

theorem finite_rule :
    ∃ g : Row K m → Bool, ∀ i,
    (risk (P i).tab (deterministicDecoder g)-bayesRisk (P i).tab)/(P i).base^(2*m+1) ≤
      ∑ j ∈ univ.erase i, ∑ t : Bool, overlap (P i).scaled ((P j).scaled ∘ toggle t) (2*m+1) := by
  have hm (y : Row K m) : ∃ j, ∀ i, score P y i ≤ score P y j := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (score P y) univ_nonempty
    exact ⟨j,fun i => hj _ (mem_univ i)⟩
  choose a ha using hm
  let g := fun y => (P (a y)).opt y
  refine ⟨g,fun i => ?_⟩
  let e : EdgeVec m ↪ Pattern K m := ⟨boundaryHist K,boundary_inj (P i).posK⟩
  have hb := (P i).base_pos
  refine (div_le_div_of_nonneg_right ((P i).excess_le g) (pow_nonneg hb.le _)).trans ?_
  rw [← sum_subset (subset_univ (univ.map e)) (f := (P i).regretAt g) (by
    intro x _ hx
    by_contra hn
    have h0 : 0 ≤ (P i).regretAt g x := by
      unfold Law.regretAt; split; exact prod_nonneg fun _ _ => (P i).prob_nn _; exact le_rfl
    obtain ⟨z,hz,_⟩ := witness P a ha i x g (fun _ => rfl) (lt_of_le_of_ne h0 (Ne.symm hn))
    exact hx (mem_map.mpr ⟨z,mem_univ _,hz.symm⟩)),sum_map,sum_div]
  refine le_trans (b := ∑ z, budget P i z) (sum_le_sum fun z _ => ?_) ?_
  · rcases le_or_gt ((P i).regretAt g (boundaryHist K z)) 0 with hl|hl
    · exact (div_nonpos_of_nonpos_of_nonneg hl (pow_nonneg hb.le _)).trans (budget_nn P i z)
    obtain ⟨w,hw,hh⟩ := witness P a ha i _ g (fun _ => rfl) hl
    rw [← boundary_inj (P i).posK hw] at hh
    exact hh
  · unfold budget
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun j _ => by rw [sum_comm]; rfl)

end SuppG
end
end RenewalQEC.Distance
