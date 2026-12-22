import RenewalQEC.GOne

/-! # Supplement G.2, step 2 on the renewal family. Uniform estimates G1 and G2 -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter SuppG
variable {K : ℕ} {p : ℝ} {J : Set ℝ}

theorem Model.G1 (G : Model K p) (hc : IsCompact J) (hj : J ⊆ Set.Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ v ∈ J, ∀ w ∈ J,
      let d := (2:ℝ)*m+1
      0 ≤ excess p (design K m p w) v ∧
      excess p (design K m p w) v ≤ C*exp (C*d*(v-w)^2)*(√d*|v-w|+d*(v-w)^2) := by
  rcases J.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,one_pos,Eventually.of_forall (by simp)⟩
  obtain ⟨e,he,he',hb⟩ := G.compact_box hc hj hne
  let C := max (1+Box.price p e) (Box.scaleCost p e)
  have hp := Box.price_pos G.hp he he'
  have hu : 1+Box.price p e ≤ C := le_max_left _ _
  have hC : 0 < C := by linarith
  refine ⟨C,hC,?_⟩
  filter_upwards [distance_grows K] with m hd
  intro v hv w hw
  have hv' := hj hv
  have hw' := hj hw
  refine ⟨(G.bounds ⟨hv'.1.le,hv'.2⟩ _).1,?_⟩
  by_cases h : v = w
  · subst w
    simp [excess,design,optimal_zero]
  have ha := hb hd v hv
  have hb' := hb hd w hw
  have hh := ha.gap_both hb' (t := v-w)
    (by simp only [law,finiteLaw,quietMass]; ring)
    (by simp only [law,finiteLaw]; ring)
    (by simp only [law,finiteLaw]; ring)
  refine (ha.decision hb' (abs_pos.mpr (sub_ne_zero.mpr h)) hh).trans ?_
  dsimp only
  gcongr
  exact le_max_right _ _

theorem Model.G2 (G : Model K p) (hc : IsCompact J) (hj : J ⊆ Set.Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃m : ℕ⦄ (hd : (K:ℝ)+1 < 2^(2*m+1)),
      ∀ v, ∀ hv : v ∈ J, ∀ w, ∀ hw : w ∈ J, ∀ t : Bool, ∀ d : ℕ, 0 < d →
      let P := G.law hd (hj hv)
      let Q := G.law hd (hj hw)
      (∑ z : Words d, wt (P.nu Q t) z * integrand (P.nu Q t) (Q.oddsRoot t) z) ≤
        C/√(d:ℝ) := by
  rcases J.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨e,he,he',hb⟩ := G.compact_box hc hj hne
  refine ⟨136*(4/√e)/e^2,by positivity,?_⟩
  intro m hd v hv w hw t d hd'
  let P := G.law hd (hj hv)
  let Q := G.law hd (hj hw)
  have h := hb hd v hv
  have k := hb hd w hw
  have hr := h.reserve k
  apply (P.G2 Q t (pow_pos he 2) hr.1 hr.2 k.sep d hd').trans
  have hm : P.tiltSum Q ≤ 4/√e := by
    have h1 (z : Boundary) : P.tilted Q t z ≤ 1/√e := by
      have hh : 0 < Q.oddsRoot t (toggle t z) := Q.root_pos _ _
      refine (mul_le_of_le_one_left hh.le (h.high z)).trans ?_
      change √(Q.atoms (toggle t z))/√(Q.atoms (toggle t (toggle t z))) ≤ _
      exact div_le_div₀ zero_le_one (sqrt_le_one.mpr (k.high _))
        (sqrt_pos.mpr he) (sqrt_le_sqrt (k.low _))
    rw [← P.tilted_sum Q t]
    exact (sum_le_sum fun i _ => h1 i).trans_eq (by simp [Boundary]; ring)
  gcongr

end
end RenewalQEC.Distance.Interval
