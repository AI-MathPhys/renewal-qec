import RenewalQEC.DistanceClassPenalty

/-! # A square-root comparison of full class decisions.
The pointwise quadratic remainder factors under independent products. -/
namespace RenewalQEC.Distance
noncomputable section
open Real
variable {K m : ℕ} {p : ℝ}

namespace Interval

def gap (a b c d : ℝ) := a*(√d/√c) + b*(√c/√d) - 2*√(a*b)

theorem gap_id {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) :
    gap a b c d * (√c*√d) = (√(a*d)-√(b*c))^2 := by
  have hc' := sqrt_pos.mpr hc
  have hd' := sqrt_pos.mpr hd
  rw [gap, sqrt_mul ha, sqrt_mul ha, sqrt_mul hb]
  field_simp
  nlinarith only [sq_sqrt ha,sq_sqrt hb,sq_sqrt hc.le,sq_sqrt hd.le,
    congrArg (fun x => x*d) (sq_sqrt ha), congrArg (fun x => x*c) (sq_sqrt hb),
    congrArg (fun x => x*a) (sq_sqrt hd.le),congrArg (fun x => x*b) (sq_sqrt hc.le),
    congrArg (fun x => x*(√d)^2) (sq_sqrt ha),congrArg (fun x => x*(√c)^2) (sq_sqrt hb)]

theorem gap_nn {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) :
    0 ≤ gap a b c d := by
  apply nonneg_of_mul_nonneg_left _ (mul_pos (sqrt_pos.mpr hc) (sqrt_pos.mpr hd))
  rw [gap_id ha hb hc hd]
  exact sq_nonneg _

/-- Keep the design likelihood ratio when charging a bad decision.
Both factors in the minimum are needed for summability. -/
def balance (c d : ℝ) := min (√c/√d) (√d/√c)

theorem balance_nn (c d : ℝ) : 0 ≤ balance c d :=
  le_min (by positivity) (by positivity)

theorem balance_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : balance c d ≤ 1 := by
  rcases le_total c d with h|h
  · exact (min_le_left _ _).trans ((div_le_one (by positivity)).mpr (sqrt_le_sqrt h))
  · exact (min_le_right _ _).trans ((div_le_one (by positivity)).mpr (sqrt_le_sqrt h))

theorem balanced_cost {a b c d S ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (hc' : c ≤ S) (hd' : d ≤ S) (he : 0 < ε) :
    a*d - (1+ε)*b*c ≤ S*((1+1/ε)*(balance c d * gap a b c d)) := by
  have hs : √c * √d ≤ S * balance c d := by
    rw [balance,mul_min_of_nonneg _ _ (hc.le.trans hc')]
    apply le_min
    · rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,mul_self_sqrt hd.le,mul_comm]
      gcongr
    · rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (√c),mul_assoc,mul_self_sqrt hc.le,mul_comm]
      gcongr
  rw [show S*((1+1/ε)*(balance c d * gap a b c d)) =
    S * balance c d * ((1+1/ε)*gap a b c d) by ring]
  have h := gap_nn ha hb hc hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ (1+1/ε)*gap a b c d))
  rw [show √c*√d*((1+1/ε)*gap a b c d) =
    (1+1/ε)*(gap a b c d*(√c*√d)) by ring, gap_id ha hb hc hd]
  apply le_of_mul_le_mul_left _ he
  have h1 := sq_sqrt (mul_nonneg ha hd.le)
  have h2 := sq_sqrt (mul_nonneg hb hc.le)
  field_simp
  linear_combination -ε*h1 + ε*(1+ε)*h2 + sq_nonneg (√(a*d)-(1+ε)*√(b*c))

theorem gap_cost {a b c d S ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (hc' : c ≤ S) (hd' : d ≤ S) (he : 0 < ε) :
    a*d - (1+ε)*b*c ≤ S*((1+1/ε)*gap a b c d) := by
  refine (balanced_cost ha hb hc hd hc' hd' he).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (gap_nn ha hb hc hd) (balance_le hc hd)) (by positivity)) (hc.le.trans hc')

end Interval

namespace Law
open Interval
variable (P Q : Law K m p)

def pairGap (x u : Pattern K m) :=
  gap (iidMass P.prob x) (iidMass P.prob u) (iidMass Q.prob x) (iidMass Q.prob u)

def bill (y : Row K m) (x u : Pattern K m) :=
  if P.opt y ≠ Q.opt y ∧ clean x = y ∧ label x = P.opt y ∧
      clean u = y ∧ label u = Q.opt y ∧ 0 < iidMass Q.prob x ∧ 0 < iidMass Q.prob u
  then balance (iidMass Q.prob x) (iidMass Q.prob u) * P.pairGap Q x u else 0

theorem bill_nn (y : Row K m) (x u : Pattern K m) : 0 ≤ P.bill Q y x u := by
  unfold bill
  split
  · rename_i h
    apply mul_nonneg (balance_nn _ _)
    exact gap_nn (Finset.prod_nonneg fun _ _ => P.prob_nn _)
      (Finset.prod_nonneg fun _ _ => P.prob_nn _) h.2.2.2.2.2.1 h.2.2.2.2.2.2
  · exact le_rfl

def cell (y : Row K m) (b : Bool) (x : Pattern K m) :=
  if clean x = y ∧ label x = b then iidMass P.prob x else 0

theorem cell_nn (y : Row K m) (b : Bool) (x : Pattern K m) : 0 ≤ P.cell y b x := by
  unfold cell
  split
  · exact Finset.prod_nonneg fun _ _ => P.prob_nn _
  · exact le_rfl

theorem cell_le (y : Row K m) (b : Bool) (x : Pattern K m) : P.cell y b x ≤ P.tab y b := by
  rw [P.full_mass]
  exact Finset.single_le_sum (f := P.cell y b) (fun _ _ => P.cell_nn _ _ _) (Finset.mem_univ x)

theorem cell_live {y : Row K m} {b : Bool} {x : Pattern K m} (h : 0 < P.cell y b x) :
    clean x = y ∧ label x = b ∧ 0 < iidMass Q.prob x := by
  unfold cell at h
  split at h
  · rename_i he
    exact ⟨he.1,he.2,(Q.mass_pos x).mpr ((P.mass_pos x).mp h)⟩
  · exact False.elim (lt_irrefl _ h)

theorem class_bill (y : Row K m) {ε : ℝ} (he : 0 < ε) (h : P.opt y ≠ Q.opt y) :
    P.tab y (P.opt y) - (1+ε)*P.tab y (Q.opt y) ≤
      (1+1/ε)*∑ x, ∑ u, P.bill Q y x u := by
  let a := P.opt y
  let b := Q.opt y
  let S := Q.tab y b
  have hs : Q.tab y a ≤ S := by
    unfold S b opt mapZero
    by_cases ht : Q.tab y false < Q.tab y true <;> cases a <;> simp [ht,le_of_not_gt]
    linarith
  have hb : 0 ≤ (1+1/ε)*∑ x, ∑ u, P.bill Q y x u :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => P.bill_nn Q _ _ _)
  by_cases hp : 0 < P.tab y a
  · have hS : 0 < S := by
      rw [P.full_mass] at hp
      obtain ⟨x,hx⟩ : ∃ x, 0 < P.cell y a x := by
        by_contra! hn
        exact hp.not_ge (Finset.sum_nonpos fun x _ => hn x)
      obtain ⟨h1,h2,h3⟩ := P.cell_live Q (y := y) (b := a) (x := x) hx
      exact lt_of_lt_of_le (by rw [cell,if_pos ⟨h1,h2⟩]; exact h3)
        ((Q.cell_le y a x).trans hs)
    apply le_of_mul_le_mul_left _ hS
    calc
      _ ≤ P.tab y a * Q.tab y b - Q.tab y a * ((1+ε)*P.tab y b) := by
        rw [mul_sub,mul_comm S (P.tab y _)]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right hs
          (mul_nonneg (by positivity) (P.tab_nn y b))) _
      _ = ∑ x, ∑ u, (P.cell y a x * Q.cell y b u -
          Q.cell y a x * ((1+ε)*P.cell y b u)) := by
        simp only [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
        simp only [cell,← P.full_mass,← Q.full_mass]
      _ ≤ _ := by
        simp only [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u _ => ?_
        have hr := mul_nonneg hS.le (mul_nonneg (by positivity : 0 ≤ 1+1/ε) (P.bill_nn Q y x u))
        have hl := mul_nonneg (Q.cell_nn y a x) (mul_nonneg (by positivity : 0 ≤ 1+ε)
          (P.cell_nn y b u))
        by_cases hx : 0 < P.cell y a x
        · by_cases hu : 0 < Q.cell y b u
          · obtain ⟨h1,h2,h3⟩ := P.cell_live Q hx
            obtain ⟨h4,h5,h6⟩ := Q.cell_live Q hu
            have h7 := (Q.cell_le y a x).trans hs
            have h8 := Q.cell_le y b u
            rw [cell,if_pos ⟨h1,h2⟩] at h7
            rw [cell,if_pos ⟨h4,h5⟩] at h8
            rw [bill,if_pos ⟨h,h1,h2,h4,h5,h3,h6⟩]
            simp only [cell,if_pos (And.intro h1 h2),if_pos (And.intro h4 h5)]
            rw [mul_comm (iidMass Q.prob x)]
            exact balanced_cost (a := iidMass P.prob x) (b := iidMass P.prob u) (Finset.prod_nonneg fun _ _ => P.prob_nn _)
              (Finset.prod_nonneg fun _ _ => P.prob_nn _) h3 h6 h7 h8 he
          · exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt hu)).trans hl)).trans hr
        · exact (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx)
            (Q.cell_nn _ _ _)).trans hl)).trans hr
  · exact (sub_nonpos.mpr ((le_of_not_gt hp).trans
      (mul_nonneg (by positivity) (P.tab_nn _ _)))).trans hb

def edgeGap (z : EdgeVec m) (t : Bool) := gap (P.edgeWeight z)
  (P.edgeWeight (toggle t ∘ z)) (Q.edgeWeight z) (Q.edgeWeight (toggle t ∘ z))

theorem edgeGap_nn (z : EdgeVec m) (t : Bool) : 0 ≤ P.edgeGap Q z t :=
  gap_nn (P.edge_pos _).le (P.edge_pos _).le (Q.edge_pos _) (Q.edge_pos _)

def balancedGap (z : EdgeVec m) (t : Bool) :=
  balance (Q.edgeWeight z) (Q.edgeWeight (toggle t ∘ z)) * P.edgeGap Q z t

theorem balanced_sum :
    (∑ y, ∑ x, ∑ u, P.bill Q y x u) ≤ ∑ z, ∑ t, P.balancedGap Q z t := by
  classical
  let f (r : EdgeVec m × Bool) : Row K m × Pattern K m × Pattern K m :=
    (clean (boundaryHist K r.1),boundaryHist K r.1,boundaryHist K (toggle r.2 ∘ r.1))
  let B (r : Row K m × Pattern K m × Pattern K m) := P.bill Q r.1 r.2.1 r.2.2
  have he : ∑ r ∈ Finset.univ.image f, B r = ∑ r, B r := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    rintro ⟨y,x,u⟩ _ hn
    dsimp only [B,bill]
    split
    · rename_i h
      obtain ⟨hd,hx,hl,hu,hb,hp,hq⟩ := h
      obtain ⟨z,rfl,_⟩ := P.disputed Q ((Q.mass_pos _).mp hp) (by rw [hx]; exact hd)
      obtain ⟨w,rfl,_⟩ := P.disputed Q ((Q.mass_pos _).mp hq) (by rw [hu]; exact hd)
      obtain ⟨t,rfl⟩ := opposite_edges P.posK (hx.trans hu.symm) (by rw [hl,hb]; exact hd.symm)
      exact False.elim (hn (Finset.mem_image.mpr ⟨(z,t),Finset.mem_univ _,by simp [f,hx]⟩))
    · rfl
  have hh : (∑ y, ∑ x, ∑ u, P.bill Q y x u) = ∑ r, B r := by
    simp only [Fintype.sum_prod_type,B]
  rw [hh]
  rw [← he]
  refine (Finset.sum_image_le_of_nonneg (fun r _ => P.bill_nn Q r.1 r.2.1 r.2.2)).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => ?_
  dsimp only [B,f]
  unfold bill
  split
  · simp only [pairGap,balancedGap,edgeGap,P.edge_mass,Q.edge_mass,le_refl]
  · exact mul_nonneg (balance_nn _ _) (P.edgeGap_nn Q _ _)

theorem balanced_le :
    (∑ z, ∑ t, P.balancedGap Q z t) ≤ ∑ z, ∑ t, P.edgeGap Q z t :=
  Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ =>
    mul_le_of_le_one_left (P.edgeGap_nn Q z t) (balance_le (Q.edge_pos _) (Q.edge_pos _))

theorem bill_sum :
    (∑ y, ∑ x, ∑ u, P.bill Q y x u) ≤ ∑ z, ∑ t, P.edgeGap Q z t :=
  (P.balanced_sum Q).trans (P.balanced_le Q)

theorem balanced_transfer {ε : ℝ} (he : 0 < ε) :
    risk P.tab (deterministicDecoder Q.opt) - (1+ε)*bayesRisk P.tab ≤
      (1+1/ε)*∑ z, ∑ t, P.balancedGap Q z t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.balanced_sum Q) (by positivity :
    0 ≤ 1+1/ε))
  rw [← optimal_zero P.tab,policy_loss,policy_loss,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  change (if Q.opt y then P.tab y false else P.tab y true) -
    (1+ε)*(if P.opt y then P.tab y false else P.tab y true) ≤ _
  by_cases h : P.opt y = Q.opt y
  · have hh := mul_nonneg (by positivity : 0 ≤ 1+1/ε)
      (Finset.sum_nonneg (s := Finset.univ) fun x _ =>
        Finset.sum_nonneg (s := Finset.univ) fun u _ => P.bill_nn Q y x u)
    rw [h]
    split <;> nlinarith [P.tab_nn y true,P.tab_nn y false]
  · have ht := P.class_bill Q y he h
    revert h ht
    cases P.opt y <;> cases Q.opt y <;> simp

theorem transfer {ε : ℝ} (he : 0 < ε) :
    risk P.tab (deterministicDecoder Q.opt) - (1+ε)*bayesRisk P.tab ≤
      (1+1/ε)*∑ z, ∑ t, P.edgeGap Q z t :=
  (P.balanced_transfer Q he).trans (mul_le_mul_of_nonneg_left (P.balanced_le Q) (by positivity))

end Law
end
end RenewalQEC.Distance
