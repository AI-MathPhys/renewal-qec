import RenewalQEC.MethodsBackgroundMass

/-! # Positivity and a uniform oracle risk bound for the perturbed experiment -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Spatial

variable {n r K : ℕ} {p q : ℕ → ℝ}
variable (C : CSSCode n r) (P : C.WitnessPartition)

theorem positive (hK : 2 ≤ K) {u v w : ℝ}
    (hu : 0 < u) (huK : ((K : ℝ) + 1) * u ≤ 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hw : 0 ≤ w) (hw' : w < 1) {b : Fin (K+1) → Step n}
    (hn : ∀ ζ, 0 ≤ pathProb b ζ) (he : 0 < pathProb b (fun _ => ∅)) :
    0 < bayesRisk (mass C P K u v w b) := by
  have hnn (Z : (Fin n → Fin (K+1) → Bool) × Path n K) (y : Fin (K+1) → Fin r → Bool) :=
    mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hu.le huK hv0.le hv1.le Z.1)
      (hn Z.2)) (noisyReadoutProb_nonneg hw hw'.le
        (cumSyndromeRecord C (totalTraj Z.1 Z.2)) y)
  have hpos (ℓ : C.LogicalClass) (hmult : 0 < cssMult C P ℓ) :
      0 < mass C P K u v w b (noisyWitnessRecord C P K) ℓ := by
    obtain ⟨hlead_card, hlead_adm⟩ := leadTraj_equiv_pairs C P hK ℓ
    have hlead_pos : 0 < (Finset.univ.filter fun Z : Fin n → Fin (K + 1) → Bool =>
        cssSyndromeRecord C Z = witnessRecord P K ∧
        cssTrajClass C (P.S₁ ∪ P.S₂) Z = some ℓ ∧
        trajWeight Z = C.halfDist + 1).card := by rw [hlead_card]; exact hmult
    obtain ⟨Z1, hZ1_lead⟩ := Finset.card_pos.mp hlead_pos
    have hZ1_adm : isCSSDeadTimeTraj Z1 := hlead_adm Z1 hZ1_lead
    have hZ1_rec : cssSyndromeRecord C Z1 = witnessRecord P K := (Finset.mem_filter.mp hZ1_lead).2.1
    have hZ1_cls : cssTrajClass C (P.S₁ ∪ P.S₂) Z1 = some ℓ := (Finset.mem_filter.mp hZ1_lead).2.2.1
    have hcum := (cumSyndromeRecord_eq_noisyWitness_iff C P hK Z1).mpr hZ1_rec
    have hZ1_mem : Z1 ∈ Finset.univ.filter (fun Z : Fin n → Fin (K + 1) → Bool =>
        C.syndrome (terminalErr Z) = noisyWitnessRecord C P K (Fin.last K) ∧
        cssTrajClass C (noisyRefCorr C P K (noisyWitnessRecord C P K)) Z = some ℓ) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlast := congrFun hcum (Fin.last K); rw [cumSyndromeRecord_last] at hlast
      exact ⟨hlast, by simpa [noisyRefCorr_witness] using hZ1_cls⟩
    obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK u v hZ1_adm
    have h1mv_pos : 0 < 1 - v := sub_pos.mpr hv1
    have hbase_pos : 0 < 1 - ((K : ℝ) + 1) * u + u * v := by nlinarith only [hu, huK, hv0]
    have hmp_pos : 0 < multiWordProb u (cssDeadTimeRet K v) Z1 := by rw [hex]; positivity
    have hro_pos : 0 < noisyReadoutProb w (cumSyndromeRecord C Z1) (noisyWitnessRecord C P K) := by
      have hfl : interFlipCount (cumSyndromeRecord C Z1) (noisyWitnessRecord C P K) = 0 :=
        (interFlipCount_eq_zero_iff _ _).mpr fun t => by rw [hcum]
      unfold noisyReadoutProb
      rw [if_pos (by rw [hcum]), hfl, pow_zero, one_mul]
      exact pow_pos (sub_pos.mpr hw') _
    let Z := (Z1,fun _ : Fin (K+1) => (∅ : Finset (Fin n)))
    have ht : totalTraj Z.1 Z.2 = Z1 := by funext i t; simp [Z,totalTraj]
    unfold mass
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun Z' _ => hnn Z' _) (a := Z) ?_)
    · rw [ht]
      exact mul_pos (mul_pos hmp_pos he) hro_pos
    · rw [Finset.mem_filter,ht]
      exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp hZ1_mem).2⟩
  exact bayesRisk_pos_of_two_pos_classes
    (fun y _ => Finset.sum_nonneg fun Z _ => hnn Z y) C.barLClass_ne_zeroClass.symm
    (hpos _ (cssMult_zero_pos C P)) (hpos _ (cssMult_barL_pos C P))

def constant (K : ℕ) (lam : Step n) : ℝ :=
  budget lam K * ((Nat.choose n (C.halfDist + 1) : ℝ) * (2 : ℝ) ^ (C.halfDist + 1) *
      ((K : ℝ) + 1) ^ (C.halfDist + 1) * (Fintype.card (Path n K) : ℝ) *
      (max 1 (∑ s : Finset (Fin n), ones n s)) ^ (K + 1))

theorem constant_pos (K : ℕ) {lam : Step n} (hnn : ∀ s, 0 ≤ lam s) :
    0 < constant C K lam := by
  have hn : C.halfDist + 1 ≤ n := by
    have hL : C.minLogical.card ≤ n := by simpa using Finset.card_le_univ C.minLogical
    rw [C.minLogical_card] at hL
    omega
  have hch : (0 : ℝ) < (Nat.choose n (C.halfDist + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hcard : (0 : ℝ) < (Fintype.card (Path n K) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ => ∅⟩
  have hD : 0 < budget lam K := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hnn _)
  unfold constant
  positivity

theorem bounds (hK : 2 ≤ K) {b : ℕ → Fin (K+1) → Step n}
    {lam : Step n} (hl : lam ∅ = 1) (hn : ∀ s, 0 ≤ lam s) (hs : Scales p b lam)
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0)) (hb : ∀ᶠ j in atTop, ∀ t s, 0 ≤ b j t s) :
    ∀ᶠ j in atTop, ∀ v ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      (w < 1 → 0 < bayesRisk (mass C P K (p j) v w (b j))) ∧
      bayesRisk (mass C P K (p j) v w (b j)) ≤ constant C K lam * p j ^ (C.halfDist+1) := by
  have hkp : ∀ᶠ j in atTop, ((K : ℝ) + 1) * p j < 1 :=
    (hp0.const_mul _).eventually_lt_const (by simp)
  have ht : Tendsto (fun j => pathProb (b j) (fun _ => ∅)) atTop (𝓝 1) := by
    simpa [bgWeight,hl] using path_limit hs (fun _ => ∅)
  have hD : 0 ≤ budget lam K := add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hn _)
  filter_upwards [hp,hkp,domination hp hp0 hs hn,hb,hp0.eventually_lt_const zero_lt_one,
    ht.eventually_const_lt zero_lt_one,(nonempty_limit hp0 (ones n)).eventually_lt_const zero_lt_one]
    with j hj hK' hd hb' hj' he he'
  intro v hv w hw
  refine ⟨fun h => positive C P hK hj hK'.le hv.1 hv.2 hw.1 h
    (fun _ => Finset.prod_nonneg fun t _ => hb' t _) he,?_⟩
  apply (risk_le (mass_le C P hK hj.le hK'.le hv.1.le hv.2.le hw.1 hw.2 hd)).trans
  rw [constant,mul_assoc]
  exact mul_le_mul_of_nonneg_left (combined_bayesRisk_le_union C P hK
    (lam := ones n) (fun _ => zero_le_one) hj.le hj'.le hK'.le hv.1.le hv.2.le hw.1 hw.2 he'.le) hD

end Spatial
end
end RenewalQEC.Methods
