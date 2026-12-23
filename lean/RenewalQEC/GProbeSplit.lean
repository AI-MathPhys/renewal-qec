import RenewalQEC.GOrdinaryCost

/-! # G.3. Explicit deviations and risk bounds for the physical lag probes -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter Topology SuppG
variable {X : Type} [Fintype X] {A : ℝ → X → ℝ} {K N m : ℕ}
variable {L p v s C : ℝ} {V : Set ℝ}


theorem probe_deriv (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (probe p) (-4*p*(1-4*p*(1-v))) v ∧
      -4*p*(1-4*p*(1-v)) ≤ -p := by
  constructor
  · unfold probe
    convert ((hasDerivAt_const v (1:ℝ)).sub (((hasDerivAt_const v (1:ℝ)).sub
      (((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_id' v)).const_mul (4*p))).pow 2)).div_const 2
      using 1
    simp only [Pi.sub_apply]
    ring
  · have hh : 1/4 ≤ 1-4*p*(1-v) := by nlinarith [G.small,hv.1,G.hp]
    nlinarith [G.hp]

theorem Model.probe_split (G : Model K p) (hV : V ⊆ Set.Ioo 0 1) (hc : IsCompact V)
    (hne : V.Nonempty) :
    ∃ L C : ℝ, 0 < L ∧ 0 < C ∧ ∀ᶠ m in atTop, ∀ N : ℕ, 0 < N →
      L*√(widthD m/N) ≤ 1 → C*(L*√(widthD m/N))^2 ≤ 1/32 →
      ∃ est : (Fin N → Bool) → ℝ, (∀ x, est x ∈ V) ∧
        ∀ v ∈ V, ∀ s : ℝ, 0 ≤ s →
          let W := fun x => iidMass (probes p v) x * excess p (design K m p (est x)) v
          (∑ x with s < |v-est x|, iidMass (probes p v) x) ≤
            2*exp (-(estimatePower L*N*s^2)) ∧
          (∑ x with |v-est x| ≤ s, W x) ≤ 65*C*L*exp 1*√(widthD m/N) ∧
          (∑ x with s < |v-est x|, W x) ≤
            2*exp (log (2/p)*widthD m-estimatePower L*N*s^2) ∧
          paid p (samples (probes p) N) (fun x => design K m p (est x)) v ≤
            65*C*L*exp 1*√(widthD m/N) := by
  obtain ⟨L,hL,hs⟩ := G.probe_predicts hV hc hne
  obtain ⟨C,hC,hh⟩ := G.G1 hc hV
  refine ⟨L,C,hL,hC,?_⟩
  filter_upwards [hh] with m hm
  intro N hN hu hr
  obtain ⟨est,he,ha⟩ := hs N hN
  refine ⟨est,he,?_⟩
  intro v hv s h0 W
  obtain ⟨hp,hn⟩ := G.probe_sampling hV v hv
  have hg : Accurate (probes p) L v est := ha v hv
  have ht := ordinary_cost hL hN hg hp hn hC hu hr
    (fun x => (hm v hv (est x) (he x)).2)
  exact ⟨tail_mgf hL hN hg hp hn h0,ht _,far_cost G (hV hv) hL hN hg hp hn h0
    (fun x => design K m p (est x)),ht univ⟩

end
end RenewalQEC.Distance.Interval
