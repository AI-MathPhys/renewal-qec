import RenewalQEC.GExceptional

/-! # G.1. From opposed product weights to excess risk with randomization -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset Interval
variable {K m : ℕ} {p : ℝ}

def charged (P : Law K m p) (δ : Rule K m) (y : Row K m) :=
  recordExcessRisk P.tab δ y/P.base^(2*m+1)

theorem charged_nn (P : Law K m p) (δ : Rule K m) (y) : 0 ≤ charged P δ y :=
  div_nonneg (recordExcessRisk_nonneg _ _ _) (pow_nonneg P.base_pos.le _)

def bill (U W : Boundary → ℝ) {n : ℕ} (z : Fin n → Boundary) :=
  ∑ s : Bool, min (min (iidMass U z) (iidMass (W ∘ toggle true) z))
    (iidMass (U ∘ toggle s) z)

def share (U W : Boundary → ℝ) {n : ℕ} (z : Fin n → Boundary) :=
  min (iidMass U z) (iidMass (W ∘ toggle true) z)

theorem bill_nn (P Q : Law K m p) (z : EdgeVec m) : 0 ≤ bill P.scaled Q.scaled z :=
  sum_nonneg fun _ _ => le_min (le_min (prod_nonneg fun _ _ => (P.scaled_pos _).le)
    (prod_nonneg fun _ _ => (Q.scaled_pos _).le)) (prod_nonneg fun _ _ => (P.scaled_pos _).le)

theorem paid_share (P Q : Law K m p) (δ : Rule K m) (z : EdgeVec m)
    (hn : ¬ ∃ a, ∀ i, z i = a) :
    let x := boundaryHist K z
    let y := clean x
    share P.scaled Q.scaled z * δ.prob y (!label x) ≤
      charged P δ y + bill P.scaled Q.scaled z := by
  let x := boundaryHist K z
  let y := clean x
  let b := label x
  let a := share P.scaled Q.scaled z
  let l := iidMass P.scaled (toggle false ∘ z)
  let r := iidMass P.scaled (toggle true ∘ z)
  have hl : 0 ≤ l := prod_nonneg fun _ _ => (P.scaled_pos _).le
  have hr : 0 ≤ r := prod_nonneg fun _ _ => (P.scaled_pos _).le
  have ha : 0 ≤ a := le_min (prod_nonneg fun _ _ => (P.scaled_pos _).le)
    (prod_nonneg fun _ _ => (Q.scaled_pos _).le)
  have ht : δ.prob y (!b) ≤ 1 := by
    rw [← δ.sum_one y]
    exact single_le_sum (fun i _ => δ.nonneg y i) (mem_univ _)
  have hh := record_cost P δ y b
  have hs := P.same_low x
  rw [show P.tab y (!b) = _ from P.edge_flip z (fun ⟨i,hi⟩ => hn ⟨(i,i),hi⟩)] at hh
  rw [show iidMass P.prob x = _ from P.edge_mass z] at hs
  have h1 : (iidMass P.scaled z - (l+r))*δ.prob y (!b) ≤ charged P δ y := by
    unfold l r charged
    rw [Law.scaled_mass,Law.scaled_mass,Law.scaled_mass,← add_div,← sub_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (sub_le_sub (show P.edgeWeight z ≤ P.tab y b from hs) le_rfl)
      (δ.nonneg _ _)).trans hh) (pow_nonneg P.base_pos.le _)
  dsimp only
  rw [bill,Fintype.sum_bool]
  change a*δ.prob y (!b) ≤ charged P δ y + (min a r + min a l)
  have h2 := mul_le_of_le_one_right ha ht
  have h3 := charged_nn P δ y
  rcases le_total a r with h|h
  · rw [min_eq_left h]; linarith [le_min ha hl]
  rw [min_eq_right h]
  rcases le_total a l with h|h
  · rw [min_eq_left h]; linarith
  rw [min_eq_right h]
  have h4 : a ≤ iidMass P.scaled z := min_le_left _ _
  linarith only [h1,mul_le_mul_of_nonneg_right h4 (δ.nonneg y (!b)),
    mul_le_of_le_one_right (add_nonneg hl hr) ht]

def fixedCost (U W : Boundary → ℝ) {n : ℕ} (z : Fin n → Boundary) :=
  ∑ i, if z = fun _ => i then min (U i^n) (W (toggle true i)^n) else 0

def invert (n : ℕ) : (Fin n → Boundary) ≃ (Fin n → Boundary) :=
  Equiv.arrowCongr (Equiv.refl _) (show Function.Involutive (toggle true) from Law.twice _).toPerm

theorem compare_point (P Q : Law K m p) (δ : Rule K m) (z : EdgeVec m) :
    share P.scaled Q.scaled z ≤
    (charged P δ (clean (boundaryHist K z)) + charged Q δ (clean (boundaryHist K z))) +
    bill P.scaled Q.scaled z + bill Q.scaled P.scaled (invert _ z) +
      fixedCost P.scaled Q.scaled z := by
  let x := boundaryHist K z
  let y := clean x
  let b := label x
  let w := invert _ z
  have h0 (i : Boundary) : 0 ≤ (if z = fun _ => i then
      min (P.scaled i^(2*m+1)) (Q.scaled (toggle true i)^(2*m+1)) else 0) := by
    split
    · exact le_min (pow_nonneg (P.scaled_pos _).le _) (pow_nonneg (Q.scaled_pos _).le _)
    · exact le_rfl
  by_cases hn : ∃ a, ∀ i, z i = a
  · obtain ⟨i,hi⟩ := hn
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (add_nonneg
      (add_nonneg (charged_nn _ _ _) (charged_nn _ _ _)) (bill_nn _ _ _)) (bill_nn _ _ _)))
    refine le_trans ?_ (single_le_sum (fun i _ => h0 i) (mem_univ i))
    rw [if_pos (funext hi)]
    simp [share,iidMass,hi]
  have hw : ¬ ∃ a, ∀ i, w i = a := by
    rintro ⟨a,ha⟩
    refine hn ⟨toggle true a,fun i => ?_⟩
    rw [← ha i]; exact (Law.twice _ _).symm
  have hf := Methods.Overlap.opposite (flat K true) x
  have he : Methods.Overlap.flip (flat K true) x = boundaryHist K w :=
    funext fun i => Law.flip_boundary K true (z i)
  rw [he] at hf
  have hs : share Q.scaled P.scaled w = share P.scaled Q.scaled z := by
    have he' : iidMass (P.scaled ∘ toggle true) w = iidMass P.scaled z := by
      exact prod_congr rfl fun i _ => congrArg P.scaled (Law.twice true (z i))
    rw [share,he',min_comm]
    rfl
  have hp := paid_share P Q δ z hn
  have hq := paid_share Q P δ w hw
  dsimp only at hp hq
  rw [hs,hf.1,hf.2,Bool.not_not] at hq
  have ht : δ.prob y b + δ.prob y (!b) = 1 := by
    have hh := δ.sum_one y
    rw [Fintype.sum_bool] at hh
    cases b <;> simp only [Bool.not_true,Bool.not_false] <;> linarith
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun i _ => h0 i))
  change _ ≤ charged P δ y + charged Q δ y + _ + bill Q.scaled P.scaled w
  change _ * δ.prob y b ≤ charged Q δ y + _ at hq
  change _ * δ.prob y (!b) ≤ charged P δ y + _ at hp
  linarith only [hp,hq,congrArg (fun t => share P.scaled Q.scaled z*t) ht]

end
end RenewalQEC.Distance.SuppG
