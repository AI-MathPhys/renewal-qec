import RenewalQEC.GSquareLaw

/-! # G.5. Physical likelihood comparison before and after observing the record -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset SuppG
variable {m : ℕ} {p q r v w C : ℝ}

def charge (C : ℝ) (u : Pos m) := if u.2 = center m then exp C else 1

theorem total_charge (m : ℕ) (C : ℝ) :
    (∏ u : Pos m, charge C u) = exp (C*(↑(2*m+1:ℕ))) := by
  rw [Fintype.prod_prod_type]
  simp only [charge,prod_ite_eq',mem_univ,ite_true,prod_const,card_univ,Fintype.card_fin]
  rw [← exp_nat_mul,mul_comm]

theorem raw_ratio (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hc : ratioCost v w r ≤ C) (s : Trial m) :
    raw p v q r s ≤ exp (C*(↑(2*m+1:ℕ)))*raw p w q r (change s) := by
  have he (u : Pos m) : localLaw p v r u (s.1 u) ≤
      charge C u * localLaw p w r u ((change s).1 u) := by
    by_cases hu : u.2 = center m
    · simpa only [localLaw,hu,charge,ite_true,change] using site_ratio h.recur hw h.late hc (s.1 u)
    · simp [localLaw,hu,charge,change]
  have hi := prod_le_prod (s := univ) (fun u _ => local_nonneg h u (s.1 u)) (fun u _ => he u)
  rw [prod_mul_distrib,total_charge] at hi
  unfold raw
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi (flips_nonneg h.early _)

theorem mass_ratio (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hc : ratioCost v w r ≤ C) (o : Out m) :
    mass p v q r o ≤ exp (C*(↑(2*m+1:ℕ)))*mass p w q r (opposite o) := by
  unfold mass
  rw [← Equiv.sum_comp change_twice.toPerm
    (fun s => if outcome s = opposite o then raw p w q r s else 0),mul_sum]
  refine sum_le_sum fun s _ => ?_
  change (if outcome s = o then raw p v q r s else 0) ≤
    _*(if outcome (change s) = opposite o then raw p w q r (change s) else 0)
  simp only [changed_outcome,opposite_twice.injective.eq_iff]
  split
  · exact raw_ratio h hw hc s
  · simp

def bound (v w r : ℝ) := max (ratioCost v w r) (ratioCost w v r)

theorem likelihoods (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1) (o : Out m) :
    let c := bound v w r * (↑(2*m+1:ℕ))
    exp (-c)*mass p w q r (opposite o) ≤ mass p v q r o ∧
      mass p v q r o ≤ exp c*mass p w q r (opposite o) := by
  refine ⟨?_,mass_ratio h hw (le_max_left _ _) o⟩
  have hh := mass_ratio {h with recur := hw} h.recur (le_max_right (ratioCost v w r) _)
    (opposite o)
  rw [opposite_twice o] at hh
  rw [exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos _),mul_comm]
  exact hh

theorem common_support (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1) (o : Out m) :
    0 < mass p v q r o ↔ 0 < mass p w q r (opposite o) := by
  obtain ⟨hl,hu⟩ := likelihoods h hw o
  exact ⟨fun hx => pos_of_mul_pos_right (hx.trans_le hu) (exp_pos _).le,
    fun hx => (mul_pos (exp_pos _) hx).trans_le hl⟩

theorem square_P2 (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let A := @mass m p v q r
    let B := fun o : Out m => mass p w q r (opposite o)
    exp (-(bound v w r*(↑(2*m+1:ℕ)))) ≤ moment A B t ∧ moment A B t ≤ 1 :=
  P2 (mass_nonneg h) (fun _ => mass_nonneg {h with recur := hw} _)
    (mass_one m p v q r) (opposite_one m p w q r)
    (mul_nonneg ((ratio_nonneg h.recur hw h.late).trans (le_max_left _ _)) (by positivity))
    (fun o => (likelihoods h hw o).1) ht

end
end RenewalQEC.Distance.Surface.Square
