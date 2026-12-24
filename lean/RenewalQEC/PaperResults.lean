import RenewalQEC.GRecordBudget
import RenewalQEC.HorizonNonIdentifiability
import RenewalQEC.GStripMinimax
import RenewalQEC.GOneBudget
import RenewalQEC.GSurface
import RenewalQEC.MethodsRootSlope
import RenewalQEC.TerminalReadoutCSS
import RenewalQEC.SpatiallyCorrelatedCSS
import RenewalQEC.IntervalTheorem
import RenewalQEC.RateTheorem
import RenewalQEC.DistanceSeparation
import RenewalQEC.DistancePolicies
import RenewalQEC.CutoffExpansion

/-! # Joint statements and concrete witnesses for the manuscript

The results use the original experiment and loss definitions. The examples
instantiate the hypotheses, including the two distinct fixed-pair regimes. -/
namespace RenewalQEC.PaperResults
noncomputable section
open scoped Classical
open Filter Topology Real Distance Distance.Interval

-- The existence statements in Theorem 1 can be applied to actual laws.
theorem laws :
    ∃ A B : ℝ → WaitingTimeLaw,
      (∀ p : ℝ, 0 < p → p < 1 / ((2:ℝ)+1) →
        (A p).rate = p ∧ (B p).rate = p ∧
        returnProb (A p).pmf 2 = p ∧ returnProb (B p).pmf 2 = 3/4) ∧
      Tendsto (fun p => horizonMinimaxRelRiskOfLaws 2 (A p) (B p))
        (𝓝[>] 0) (𝓝 (2/7)) := by
  obtain ⟨proof,A,B,h⟩ := horizon_k_theorem1_waitingTimeLaws (K := 2) (by decide)
  refine ⟨A,B,?_,?_⟩
  · intro p hp hr
    obtain ⟨u,v,_,w⟩ := h p hp (by norm_num at *; linarith)
    exact ⟨u,v,w⟩
  · have ha := (proof A B h).2
    norm_num at ha ⊢
    exact ha

-- Nonempty CSS assumptions with genuinely different logical labels.
theorem manyClasses :
    ∃ C : CSSCode 6 4, Fintype.card C.LogicalClass = 4 ∧
      ∃ P : C.WitnessPartition,
        1 ≤ cssMult C P C.zeroClass ∧ 1 ≤ cssMult C P C.barLClass ∧
        0 < kappaCrit C P 2 := by
  let C := twoBlockRep3CSSCode
  obtain ⟨P⟩ := C.exists_witnessPartition
  exact ⟨C,twoBlockRep3CSSCode_card_logicalClass,P,cssMult_zero_pos C P,
    cssMult_barL_pos C P,kappaCrit_pos C P (by decide)⟩

-- Discharge the repeated positive margin assumption in the readout bridge.
theorem readoutMargin {n r K : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)
    (hk : 2 ≤ K) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < kappaCrit C P K) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, ∀ v ∈ Set.Ioo x 1, 0 < noisyLimitingMargin C P K κ v := by
  obtain ⟨x,⟨hx,hr⟩,_⟩ := existsUnique_noisy_crossing C P hk h0 h1
  refine ⟨x,hx,fun v hv => ?_⟩
  exact (Methods.Readout.signs C P hk h0 hx hr
    (v := v) ⟨hx.1.le.trans hv.1.le,hv.2⟩).2 hv.1

-- Theorem 3(i). Show the actual exponential envelope on the paper's D.
theorem originalPair {K : ℕ} {p : ℝ} (G : Model K p) :
    ∀ᶠ m : ℕ in atTop, 0 ≤ D K m p {p,3/4} ∧
      D K m p {p,3/4} ≤ (2*(m:ℝ)+1)*(2*(m:ℝ)+2)*(9/10)^(2*m) := by
  filter_upwards [distance_grows K] with m hm
  rw [G.pair_eq]
  exact Regime.geometric (K := K) (m := m) (p := p) ⟨G.hk,hm,G.hp,G.rate⟩

-- One deployment record, K=2, p=0.03. Two different *fixed pairs*.
theorem opposingPairs :
    Tendsto (fun m => D 2 m 0.03 {0.03,3/4}) atTop (𝓝 0) ∧
    Tendsto (fun m => D 2 m 0.03 {0.03,0.10}) atTop atTop := by
  constructor
  · simp only [TwoRecords.model.pair_eq]
    exact (distance_separation TwoRecords.model.hk TwoRecords.model.hp TwoRecords.model.rate).1
  · obtain ⟨c,hc,h⟩ := OneRecord.one_record (OneRecord.inside.trans TwoRecords.interiorJ)
      (by simp [OneRecord.endpoints]) (by simp [OneRecord.endpoints])
    have hd : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
      tendsto_atTop_mono (fun m => show m ≤ 2*m+1 by omega) tendsto_id
    have hg := (tendsto_pow_atTop_atTop_of_one_lt
      (show (1:ℝ) < exp 0.00006 by rw [one_lt_exp_iff]; norm_num)).comp hd
    exact tendsto_atTop_mono' atTop (h.mono fun _ h' => h'.1)
      (hg.const_mul_atTop hc)

-- A positive-length interval touching the cutoff, and one crossing below it.
theorem twoSides {K : ℕ} {p : ℝ} (G : Model K p) :
    Tendsto (fun m => D K m p (Set.Ico (cutoff K p) 1)) atTop (𝓝 0) ∧
    ∃ c > (0:ℝ), ∀ᶠ m in atTop, c ≤ D K m p (Set.Ico 0 1) := by
  have h := G.critical
  have hs : Set.Ico (cutoff K p) 1 ⊆ Set.Ico 0 1 :=
    fun _ hv => ⟨h.1.le.trans hv.1,hv.2⟩
  constructor
  · simp only [G.paper_penalty hs]
    exact G.sufficiency hs ⟨_,le_rfl,h.2⟩ (by rw [csInf_Ico h.2])
  · simp only [G.paper_penalty (Set.Subset.refl (Set.Ico (0:ℝ) 1))]
    exact G.necessity (Set.Subset.refl _) (by infer_instance)
      ⟨0,by norm_num,1/2,by norm_num,by norm_num⟩ (by rw [csInf_Ico zero_lt_one]; exact h.1)

-- No reliance on a strict inequality's converse. The matching rule has
-- ratio exactly one for every finite odd distance and zero log exponent.
theorem matched {K : ℕ} {p : ℝ} (G : Model K p) :
    let v := p / (1-K*p+p)
    let P := source K p v
    let Q := markov K (1-K*p) p
    (∀ m : ℕ, deploy P Q 0 (2*m) / oracle P 0 (2*m) = 1) ∧
    Tendsto (fun m : ℕ => log (deploy P Q 0 (2*m) / oracle P 0 (2*m)) /
      ((2*m+1:ℕ):ℝ)) atTop (𝓝 0) := by
  let v := p / (1-K*p+p)
  have hp := G.hp
  have hh := G.room
  have hv : v ∈ Set.Ico (0:ℝ) 1 := by
    have h : 0 < 1-K*p+p := by linarith
    exact ⟨(div_pos hp h).le,(div_lt_one h).mpr (by linarith)⟩
  have he (m : ℕ) : deploy (source K p v) (markov K (1-K*p) p) 0 (2*m) /
      oracle (source K p v) 0 (2*m) = 1 := by
    change risk (table K m p v) (deterministicDecoder (mapZero (table K m p v))) /
      bayesRisk (table K m p v) = 1
    rw [optimal_zero, div_self (G.pos hv m).ne']
  refine ⟨he,?_⟩
  simpa only [v,he,Real.log_one,zero_div] using
    (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))

-- The square criterion is met at the higher benchmark, regardless of sign.
theorem squareConditions :
    Distance.Surface.bulk 0.005 0.008 < 1/2 ∧ Distance.Surface.rho 0.005 0.008 < 1 :=
  ⟨Distance.Surface.P1.2.1,Distance.Surface.P1.2.2.1.trans (by norm_num)⟩

-- The oracle part of S7 also works if the family includes v = 0.
theorem zeroRecurrence {K : ℕ} {p q : ℝ} (hk : 2 ≤ K) (hp : 0 < p)
    (hr : p < 1/((K:ℝ)+1)) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    let P := source K p 0
    limsup (rateRoot (oracle P q)) atTop ≤ radius (transfer P P q) := by
  have hh := (source_regime hk hp hr).2.1
  apply oracle_spectral _ hq
  intro z
  unfold source renewal
  apply site_nn _ _ _ hp.le z <;> nlinarith

-- The hypotheses of the widening result admit a genuine strip with an exterior.
open Distance.Surface.Square.Strip in
theorem stripCase :
    ∃ S : ∀ m, Region m, Tendsto (fun m => width (S m)) atTop atTop ∧
      (∀ m : ℕ, 0 < m → width (S m) < 2*m+1) ∧
      Tendsto (fun m => Distance.Surface.Square.Strip.penalty (S m)
        (V := ({0.03,0.10} : Finset ℝ)) (by simp) 0.005 0.008 0.008) atTop (𝓝 0) := by
  let S (m : ℕ) : Region m := ⟨m,0,le_rfl,Nat.zero_le _⟩
  have h : Tendsto (fun m => width (S m)) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ width (S m) by simp [S,width]) tendsto_id
  refine ⟨S,h,?_,strip_minimax S h _ ?_⟩
  · intro m hm
    simp only [S,width]
    omega
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl <;> constructor <;> norm_num [Set.mem_Ioc, Set.mem_Icc, Set.mem_Ico]

-- Instantiate the three indistinguishability lemmas with different renewal
-- returns at K and derive the common input law, rather than assuming it.
theorem channels {n r K : ℕ} (C : CSSCode n r) (hk : 2 ≤ K) {p : ℝ}
    (hp : 0 < p) (hr : p < 1/((K:ℝ)+1)) :
    ∃ A B : WaitingTimeLaw, A.rate = p ∧ B.rate = p ∧
      returnProb A.pmf K ≠ returnProb B.pmf K ∧
      ∀ (q s : ℝ) (bg : (Fin K → Finset (Fin n)) → ℝ) (y : Fin K → Fin r → Bool),
        noisyKRoundDistOfLaw C K A q y = noisyKRoundDistOfLaw C K B q y ∧
        (∑ ξ : Finset (Fin n), termReadoutProb s ξ * noisyKRoundDistOfLaw C K A q y) =
          (∑ ξ : Finset (Fin n), termReadoutProb s ξ * noisyKRoundDistOfLaw C K B q y) ∧
        combinedKRoundDistOfLaw C K A q bg y = combinedKRoundDistOfLaw C K B q bg y := by
  obtain ⟨_,A,B,h⟩ := horizon_k_theorem1_waitingTimeLaws hk
  obtain ⟨ha,hb,hzero,hpa,hpb⟩ := h p hp hr
  refine ⟨A p,B p,ha,hb,?_,?_⟩
  · rw [hpa,hpb]
    have hK : (2:ℝ) ≤ K := by exact_mod_cast hk
    have h3 : p ≤ 1/3 := hr.le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    linarith
  · have same : ∀ Z : Fin n → Fin K → Bool,
        multiWordProb (A p).rate (returnProb (A p).pmf) Z =
        multiWordProb (B p).rate (returnProb (B p).pmf) Z := by
      rw [ha,hb]
      exact multiWordProb_deadTime_horizon_eq p (fun k lo hi => (hzero k lo hi).1)
        (fun k lo hi => (hzero k lo hi).2)
    intro q s bg y
    exact ⟨noisy_k_round_indistinguishability C (A p) (B p) q same y,
      noisyTerm_k_round_indistinguishability C (A p) (B p) q s same y,
      combined_k_round_indistinguishability C (A p) (B p) q bg same y⟩

-- One reader-facing type for all three parts. No input interval is needed
-- for the pair or exponent statements. The matched case has its own proof.
open Asymptotics in
theorem allThreeParts {K : ℕ} (hk : 2 ≤ K) {p : ℝ}
    (hp : 0 < p) (hr : p ≤ 1/((K:ℝ)+17)) :
    (∀ᶠ m : ℕ in atTop, 0 ≤ D K m p {p,3/4} ∧
      D K m p {p,3/4} ≤ (2*(m:ℝ)+1)*(2*(m:ℝ)+2)*(9/10)^(2*m)) ∧
    ((fun x : ℝ => cutoff K x - 4*x) =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x^2)) ∧
    (∀ V : Set ℝ, V ⊆ Set.Ico 0 1 → Set.OrdConnected V →
      (∃ a ∈ V, ∃ b ∈ V, a < b) →
      (Tendsto (fun m => D K m p V) atTop (𝓝 0) ↔ cutoff K p ≤ sInf V) ∧
      (sInf V < cutoff K p → 0 < liminf (fun m => ENNReal.ofReal (D K m p V)) atTop)) ∧
    ((fun m => worst (Set.Ico (cutoff K p) 1) p (design K m p (cutoff K p))) =O[atTop]
      (fun m : ℕ => 1 / √((2*m+1:ℕ):ℝ))) ∧
    ∀ v ∈ Set.Ioo (0:ℝ) 1,
      let h := 1-K*p
      let rate := log (2*√(h*p)/H K p v)
      Tendsto (fun m : ℕ => log (deploy (source K p v) (markov K h p) 0 (2*m) /
        oracle (source K p v) 0 (2*m))/((2*m+1:ℕ):ℝ)) atTop (𝓝 rate) ∧
      (v ≠ p/(h+p) → 0 < rate) ∧ (v = p/(h+p) → rate = 0) := by
  let G : Model K p := ⟨hk,hp,hr⟩
  refine ⟨originalPair G,cutoff_asymptotic hk,?_,(uniform_rate hk hp hr).1,?_⟩
  · intro V hV ho hn
    have main := theorem3 hk hp hr hV ho hn
    exact ⟨main.1,main.2.2.1⟩
  · intro v hv
    have hs : p < 1/((K:ℝ)+2) :=
      hr.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
    obtain ⟨hl,hsign⟩ := recurrence_log_ratio hk hp hs hv.1 hv.2
    refine ⟨hl,hsign.mpr,?_⟩
    intro h
    subst v
    exact tendsto_nhds_unique hl (matched G).2

/-- Theorem 4. The two sample-size thresholds concern independent calibration
data. Revealing the complete site histories leaves the record threshold intact.
For short blocks, even a joint finite-valued statistic of all prefixes is useless. -/
theorem calibrationBudgets {K : ℕ} (hk : 2 ≤ K) {p : ℝ}
    (hp : 0 < p) (hr : p ≤ 1/((K:ℝ)+17)) {V : Set ℝ}
    (hv : V ⊆ Set.Ioo 0 1) (hc : IsCompact V) (ho : Set.OrdConnected V)
    (hn : ∃ a ∈ V, ∃ b ∈ V, a < b) (h : sInf V < cutoff K p) :
    (∀ N : ℕ → ℕ,
      Tendsto (fun m => cost K m p V (samples (probes p) (N m))) atTop (𝓝 0) ↔
      Tendsto (fun m => (N m:ℝ)/widthD m) atTop atTop) ∧
    (∀ N : ℕ → ℕ,
      (Tendsto (fun m => recordCost K m p V (N m)) atTop (𝓝 0) ↔ Tendsto N atTop atTop) ∧
      (Tendsto (fun m => cost K m p V (samples (source K p) ((2*m+1)*N m))) atTop (𝓝 0)
        ↔ Tendsto N atTop atTop)) ∧
    ∀ (X : Type) [Fintype X] (m n : ℕ) (f : (Fin n → Fin (2*m+1) → Mask K) → X),
      cost K m p V (observed (samples (samples (source K p) (2*m+1)) n)
        (fun x => f (fun i => Prod.fst ∘ x i))) = D K m p V := by
  let G : Model K p := ⟨hk,hp,hr⟩
  refine ⟨G.probe_iff hv hc ho hn h,G.records_iff hv hc ho hn h,?_⟩
  obtain ⟨v,hv',_⟩ := hn
  intro X inst m n f
  exact G.short_blocks hv ⟨v,hv'⟩ m n f

end
end RenewalQEC.PaperResults
