import RenewalQEC.IntervalPower

/-! # Theorem 3(i), sufficiency including the closed critical endpoint -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Filter Topology

variable {K m : ℕ} {p v ε : ℝ} {V : Set ℝ}

def prefactor (K : ℕ) (p : ℝ) :=
  let w := cutoff K p
  16*coeff K p w * (inner K p w)^2/(p*(slope K p w)^2)

theorem Model.power_relative (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hv : v ∈ Set.Ico (cutoff K p) 1) :
    let P := G.law hd (show v ∈ Set.Ioo (0:ℝ) 1 from ⟨G.critical.1.trans_le hv.1,hv.2⟩)
    let Q := G.law hd G.critical
    4*((P.tiltSum Q)^(2*m+1)-P.aff^(2*m+1))*√((m:ℝ)+1) ≤
      prefactor K p * bayesRisk P.tab := by
  let w := cutoff K p
  have hw := G.critical
  have hv' : v ∈ Set.Ioo (0:ℝ) 1 := ⟨hw.1.trans_le hv.1,hv.2⟩
  let P := G.law hd hv'
  let Q := G.law hd hw
  have hs := G.slope_pos
  have hc := G.coeff_pos
  have hp := G.hp
  have hu : 0 ≤ P.aff := by unfold Law.aff; positivity
  have hh : P.aff ≤ P.tiltSum Q := by
    rw [← sub_nonneg,P.single_gap Q]
    exact add_nonneg (gap_nn P.posA.le P.hb.le Q.posA Q.hb) (gap_nn P.hc.le P.hb.le Q.hc Q.hb)
  let D := (P.tiltSum Q)^(2*m+1)-P.aff^(2*m+1)
  let I := inner K p w
  let C := coeff K p w
  let s := slope K p w
  have hdif : ((m:ℝ)+1)*s^2*D ≤ 2*C*I^2*I^(2*m) :=
    power_slack hu hh hs (sub_nonneg.mpr hv.1) hc.le
      ((G.linear hd hv' hw).trans G.at_root.1) (G.quadratic hd hv' hw hv.1) m
  have ha : Q.a ≤ P.a := by
    change quietMass K p (cutoff K p) ≤ quietMass K p v
    unfold quietMass
    nlinarith [hv.1]
  have hf : p*I^(2*m) ≤ 2*√((m:ℝ)+1)*bayesRisk P.tab :=
    (oracle_scale hp Q.posA m).trans
      (mul_le_mul_of_nonneg_left (P.floor Q.posA ha) (by positivity))
  have hr : 4*D*√((m:ℝ)+1) ≤ prefactor K p * bayesRisk P.tab := by
    let r := √((m:ℝ)+1)
    have hr : 0 < r := by unfold r; positivity
    have hr2 : r^2 = (m:ℝ)+1 := sq_sqrt (by positivity)
    have heq : 0 < s := hs
    change 4*D*r ≤ 16*C*I^2/(p*s^2)*bayesRisk P.tab
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hr
    change p*I^(2*m) ≤ 2*r*bayesRisk P.tab at hf
    have hC : 0 < C := hc
    rw [← hr2] at hdif
    linarith only [mul_le_mul_of_nonneg_left hdif hp.le,
      mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ C*I^2)]
  exact hr

theorem Model.finite_upper (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hv : v ∈ Set.Ico (cutoff K p) 1) (he : 0 < ε) :
    excess p (design K m p (cutoff K p)) v ≤
    ε + (1+1/ε)*prefactor K p / √((m:ℝ)+1) := by
  let w := cutoff K p
  have hw := G.critical
  have hv' : v ∈ Set.Ioo (0:ℝ) 1 := ⟨hw.1.trans_le hv.1,hv.2⟩
  let P := G.law hd hv'
  let Q := G.law hd hw
  have hpos : 0 < bayesRisk P.tab := G.pos ⟨hv'.1.le,hv'.2⟩ m
  have hr := G.power_relative hd hv
  dsimp only at hr
  change (risk P.tab (deterministicDecoder Q.opt) - bayesRisk P.tab)/bayesRisk P.tab ≤ _
  rw [div_le_iff₀ hpos,add_mul]
  refine (P.relative_transfer Q he).trans (add_le_add le_rfl ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1+1/ε)]

theorem Model.uniform (G : Model K p) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ v ∈ Set.Ico (cutoff K p) 1,
      excess p (design K m p (cutoff K p)) v ≤ ε := by
  have ht : Tendsto (fun m : ℕ => √((m:ℝ)+1)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ))
      (fun m => by simp) tendsto_natCast_atTop_atTop)
  have hl := (tendsto_const_nhds (x := (1+1/(ε/2))*prefactor K p)).div_atTop ht
  filter_upwards [distance_grows K,hl.eventually_lt_const (half_pos he)] with m hd hu v hv
  exact (G.finite_upper hd hv (half_pos he)).trans (by linarith)

theorem Model.design_limit (G : Model K p) (hn : V.Nonempty)
    (hs : V ⊆ Set.Ico (cutoff K p) 1) :
    Tendsto (fun m => worst V p (design K m p (cutoff K p))) atTop (𝓝 0) := by
  have hv : V ⊆ Set.Ico 0 1 := fun _ h => ⟨G.critical.1.le.trans (hs h).1,(hs h).2⟩
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards with m
    exact hb.trans_le ((G.penalty_bounds hv hn (design K m p (cutoff K p))).1.trans
      (G.penalty_bounds hv hn (design K m p (cutoff K p))).2)
  · intro b hb
    filter_upwards [G.uniform (half_pos hb)] with m hm
    exact lt_of_le_of_lt (csSup_le (hn.image _) (Set.forall_mem_image.mpr fun v h => hm v (hs h)))
      (half_lt_self hb)

theorem Model.sufficiency (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (hn : V.Nonempty) (h : cutoff K p ≤ sInf V) :
    Tendsto (fun m => penalty K m p V) atTop (𝓝 0) := by
  have hs : V ⊆ Set.Ico (cutoff K p) 1 := fun _ hv =>
    ⟨h.trans (csInf_le ⟨0,fun _ hu => (hV hu).1⟩ hv),(hV hv).2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (G.design_limit hn hs)
    (fun m => (G.penalty_bounds hV hn (design K m p (cutoff K p))).1)
    (fun m => (G.penalty_bounds hV hn (design K m p (cutoff K p))).2)

end
end RenewalQEC.Distance.Interval
