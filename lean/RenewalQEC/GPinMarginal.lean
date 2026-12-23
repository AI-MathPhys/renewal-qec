import RenewalQEC.GContactIndep

/-! # G.5. Joint mass of any terminal assignments and all early contacts -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

abbrev Pattern (m : ℕ) := Pins m × ParPins m

def pinMass (p r : ℝ) (a : Pattern m) :=
  (∏ u, priorProb (terminalRate p 0.03 r) (a.1 u)) * ∏ i, priorProb r (a.2 i)

def selected (a : Pattern m) (z : Ext m) :=
  (∏ u, keep (a.1 u) (z.1.1 u).2) * ∏ i, keep (a.2 i) (z.2 i)

def pinned (p q r : ℝ) (a : Pattern m) (z : Ext m) := outside p q r z * selected a z

theorem pinMass_pos (h : Params p v q r) (a : Pattern m) : 0 < pinMass p r a :=
  mul_pos (prod_pos fun _ _ => prior_pos (terminal_interior h) _)
    (prod_pos fun _ _ => prior_pos h.late _)

theorem keep_range (j : Option Bool) (b : Bool) : keep j b ≤ 1 := by
  unfold keep
  split <;> norm_num

theorem selected_bounds (a : Pattern m) (z : Ext m) : selected a z ∈ Set.Icc (0:ℝ) 1 := by
  have hn (i : Outer m) (_ : i ∈ univ) := keep_nn (a.1 i) (z.1.1 i).2
  have hm (i : Axis m) (_ : i ∈ univ) := keep_nn (a.2 i) (z.2 i)
  exact ⟨mul_nonneg (prod_nonneg hn) (prod_nonneg hm),mul_le_one₀
    (prod_le_one hn (fun _ _ => keep_range _ _)) (prod_nonneg hm)
    (prod_le_one hm (fun _ _ => keep_range _ _))⟩

theorem pinned_bounds (h : Params p v q r) (a : Pattern m) (z : Ext m) :
    pinned p q r a z ∈ Set.Icc (0:ℝ) (outside p q r z) :=
  ⟨mul_nonneg (outside_nn h _) (selected_bounds a z).1,
    mul_le_of_le_one_right (outside_nn h _) (selected_bounds a z).2⟩

theorem pin_split (h : Params p v q r) (a : Pattern m) (z : Ext m) :
    pinned p q r a z = (∏ u, priorProb (terminalRate p 0.03 r) (a.1 u)) *
      (∏ u, fixedSite p r (a.1 u) (z.1.1 u)) * (∏ j, bern q (z.1.2 j)) *
      ∏ i, bern r (z.2 i)*keep (a.2 i) (z.2 i) := by
  have he (u : Outer m) : priorProb (terminalRate p 0.03 r) (a.1 u) *
      fixedSite p r (a.1 u) (z.1.1 u) =
        measured p 0.03 r (z.1.1 u)*keep (a.1 u) (z.1.1 u).2 := by
    rw [fixedSite,mul_div_cancel₀ _ (prior_pos (terminal_interior h) _).ne']
  rw [← prod_mul_distrib]
  simp only [he,prod_mul_distrib,pinned,selected,outside,ambient,flips]
  ring

theorem pin_contacts (h : Params p v q r) (a : Pattern m) (s : ContactBits m) :
    (∑ z, pinned p q r a z * (if (delta z).2 = s then 1 else 0)) =
      pinMass p r a * ∏ i, pairLaw p r a.1 i (s i) := by
  let H (x : BulkData m) := (∏ u, fixedSite p r (a.1 u) (x u)) *
    (if contactBits x = s then 1 else 0)
  have hh : ∑ x, H x = ∏ i, pairLaw p r a.1 i (s i) := independent h _ _
  have he (z : Ext m) : pinned p q r a z * (if (delta z).2 = s then 1 else 0) =
      H z.1.1 * (∏ u, priorProb (terminalRate p 0.03 r) (a.1 u)) *
      (∏ j, bern q (z.1.2 j)) * ∏ i, bern r (z.2 i)*keep (a.2 i) (z.2 i) := by
    rw [pin_split h,delta_eq]
    unfold H
    ring
  have hp : (∑ x : Other m → Bool, ∏ j, bern q (x j)) = 1 := by
    rw [← Fintype.prod_sum (fun _ : Other m => bern q)]
    simp [bern]
  have hb : (∑ x : Errors m, ∏ i, bern r (x i)*keep (a.2 i) (x i)) = ∏ i, priorProb r (a.2 i) := by
    rw [← Fintype.prod_sum (fun i : Axis m => fun b => bern r b * keep (a.2 i) b)]
    simp only [keep_bit]
  simp only [he,Fintype.sum_prod_type,← mul_sum,← sum_mul,hp,hb,hh,pinMass]
  ring

end
end RenewalQEC.Distance.Surface.Square.Column
