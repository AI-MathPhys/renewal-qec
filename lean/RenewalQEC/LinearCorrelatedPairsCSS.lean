import RenewalQEC.MethodsReversal

/-!
# Linear-Rate Spatially Correlated Pairs: Geometric Trichotomy & Order-`Θ(p)` Counterexample (Proposition S1)

This file formalizes **Proposition S1** (`prop:supp_linear_pairs`, SI Section A.6; original Lean
identifiers `prop_S4_*`) of *Temporal fault memory and the limits of local noise calibration in
quantum error correction*:

1. **Part (i) — Distance-preserving pairs (`d_eff = 3`, `prop_S4_distance_preserving_pairs`)**:
   no pair matches any single-qubit syndrome (`prop_S4_pair_syndrome_ne_single`), generalized
   cost-1 terminal decoding achieves `R_h* ≤ B_eff(c) p²`, all pair contributions to the witness
   record `σ̃*` are `o(p²)`, and positive relative minimax excess risk survives simultaneously
   with `q^{K μ_min} / p → κ < κ_c` for arbitrarily large pair rates `c_e ≥ 0`.
2. **Part (ii) — Distance-reducing pairs (`d_eff = 2`): original witness collapse
   (`prop_S4_distance_reducing_witness_collapse`)**:
   a linear pair `e₀ ⊂ L'` gives `R_h* = Θ(p)`. The original witness has mass
   `O(p² + p q^K)` and relative excess at most `O(p + q^K)` uniformly over
   recurrence sequences bounded away from one (`linearPairs_collapse_rate`).
3. **Part (iii) — Distance-reducing pairs (`d_eff = 2`): order-`Θ(p)` global obstruction
   (`prop_S4_distance_reducing_order_p_counterexample` & `rep3_linear_pair_counterexample_exact`)**:
   whenever `M_single (1 - v_B) < C_pair < M_single`, the boundary single-increment record
   `y_lin = (0, …, 0, H_Z {u₃})` reverses optimal recovery at **order `Θ(p)`** (for EVERY
   `q → 0⁺`), yielding strictly positive global relative minimax excess risk despite `d_eff = 2`!
   Specialized to `Rep [[3,1,3]]` (`e₀ = {0, 1}` at rate `(1/2) p`, `v_A = p`, `v_B = 3/4`),
   checking the leading absolute coefficients `1 / 6` and `1 / 3`, and the relative minimax
   limit `2 / (3K + 1)`. The full probability calculation is in DistancePairLimit.
-/

open scoped BigOperators Topology
open Filter

namespace RenewalQEC

section LinearCorrelatedPairsSection

variable {n r : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

/-! ### 5. Proposition S4 — Linear-rate correlated pairs (`d_eff = 3` vs `d_eff = 2` counterexample) -/

/-- Predicate expressing that the generalized elementary-event fault distance satisfies
`d_eff(C, edges) ≥ 3`: no nontrivial logical operator `x ∈ ker H_Z \ stabX` is the symmetric
difference of at most `2` elementary cost-1 events (single qubits or hyperedges in `edges`). -/
def hasEffectiveDist3 (edges : Finset (Finset (Fin n))) : Prop :=
  ∀ x : Finset (Fin n), C.inKer x → x ∉ C.stabX →
    ∀ e₁ e₂ : Finset (Fin n),
      (e₁ = ∅ ∨ e₁.card = 1 ∨ e₁ ∈ edges) →
      (e₂ = ∅ ∨ e₂.card = 1 ∨ e₂ ∈ edges) →
      x ≠ symmDiff e₁ e₂

/-- **Proposition S4(i), syndrome exclusion lemma**:
on any admissible `d_X = 3` even-stabilizer CSS code with `d_eff(C, edges) ≥ 3`, NO linear-rate
pair `e ∈ edges` (`|e| = 2`) can match ANY single-qubit syndrome `H_Z {u}` (and in particular no
pair can match `s_1 = H_Z S₁`, `s_2 = H_Z S₂`, or `s_tot = H_Z R`). -/
theorem prop_S4_pair_syndrome_ne_single
    (hEven : ∀ s ∈ C.stabX, s.card % 2 = 0)
    {edges : Finset (Finset (Fin n))} (hpair : ∀ e ∈ edges, e.card = 2)
    (hdeff : hasEffectiveDist3 C edges)
    {e : Finset (Fin n)} (he : e ∈ edges) (u : Fin n) :
    C.syndrome e ≠ C.syndrome {u} := by
  intro hsyn
  have hker : C.inKer (symmDiff e {u}) := (C.syndrome_eq_iff_symmDiff_inKer _ _).mp hsyn
  have hodd : (symmDiff e {u}).card % 2 = 1 := by
    rw [card_symmDiff_mod_two, hpair e he, Finset.card_singleton]
  have hnot_stab : symmDiff e {u} ∉ C.stabX := fun hm => by
    have := hEven _ hm; omega
  exact hdeff (symmDiff e {u}) hker hnot_stab e {u} (Or.inr (Or.inr he))
    (Or.inr (Or.inl (Finset.card_singleton u))) rfl

/-- Exact per-round probability distribution of independent linear-rate pair faults `e ∈ edges`,
each firing independently with probability `c e * p`. -/
def linearPairsStepProb (edges : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ) (p : ℝ)
    (s : Finset (Fin n)) : ℝ :=
  ∑ F ∈ edges.powerset.filter (fun F => totalSymmDiff F id = s),
    (∏ e ∈ F, c e * p) * (∏ e ∈ edges \ F, (1 - c e * p))

lemma linearPairsStepProb_nonneg {edges : Finset (Finset (Fin n))} {c : Finset (Fin n) → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hc0 : ∀ e ∈ edges, 0 ≤ c e) (hcp1 : ∀ e ∈ edges, c e * p ≤ 1)
    (s : Finset (Fin n)) :
    0 ≤ linearPairsStepProb edges c p s := by
  refine Finset.sum_nonneg fun F hF => ?_
  have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
  refine mul_nonneg (Finset.prod_nonneg fun e he => mul_nonneg (hc0 e (hFsub he)) hp0)
    (Finset.prod_nonneg fun e he => sub_nonneg.mpr (hcp1 e (Finset.mem_sdiff.mp he).1))

lemma sum_linearPairsStepProb_eq_one (edges : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ) (p : ℝ) :
    ∑ s : Finset (Fin n), linearPairsStepProb edges c p s = 1 := by
  unfold linearPairsStepProb
  rw [← Finset.sum_biUnion]
  · have hbi : (Finset.univ : Finset (Finset (Fin n))).biUnion
        (fun s => edges.powerset.filter (fun F => totalSymmDiff F id = s)) = edges.powerset := by
      ext F; simp
    rw [hbi]
    -- Standard binomial product identity `∑_{F ⊆ edges} ∏_{e ∈ F} x_e ∏_{e ∈ edges \ F} (1 - x_e) = 1`
    have hprod : ∑ F ∈ edges.powerset, (∏ e ∈ F, c e * p) * (∏ e ∈ edges \ F, (1 - c e * p)) =
        ∏ e ∈ edges, (c e * p + (1 - c e * p)) := by
      rw [Finset.prod_add]
    rw [hprod]
    exact Finset.prod_eq_one fun e _ => by ring
  · intro s₁ _ s₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro F h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma totalSymmDiff_singleton {n : ℕ} (e : Finset (Fin n)) :
    totalSymmDiff ({e} : Finset (Finset (Fin n))) id = e := by
  have h : ({e} : Finset (Finset (Fin n))) = insert e ∅ := rfl
  rw [h, totalSymmDiff_insert (Finset.notMem_empty e), totalSymmDiff_empty, symmDiff_empty_right]; rfl

set_option maxHeartbeats 1200000 in
/-- Proposition S1(iii), terminal increment. The leading coefficients are uniform
in recurrence. They hold without imposing the crossing window. -/
theorem linearPairs_end_masses {K : ℕ} (hK : 2 ≤ K)
    (hm1 : C.halfDist = 1)
    {edges : Finset (Finset (Fin n))} (hpair : ∀ e ∈ edges, e.card = 2)
    {c : Finset (Fin n) → ℝ} (hc_nn : ∀ e ∈ edges, 0 ≤ c e)
    {u₃ : Fin n} {e₀ : Finset (Fin n)} (_he₀ : e₀ ∈ edges)
    (hL'_ker : C.inKer (symmDiff e₀ {u₃})) (hL'_not : symmDiff e₀ {u₃} ∉ C.stabX)
    -- Every pair `e ∈ edges` matching `H_Z {u₃}` lies in the SAME logical coset `ℓ(L')`
    (hpair_coset : ∀ e ∈ edges, C.syndrome e = C.syndrome {u₃} →
      symmDiff e e₀ ∈ C.stabX)
    {p q : ℕ → ℝ} (hp_pos : ∀ᶠ j in atTop, 0 < p j) (hp_zero : Tendsto p atTop (𝓝 0))
    (hq_nn : ∀ᶠ j in atTop, 0 ≤ q j) (hq_zero : Tendsto q atTop (𝓝 0)) :
    let sStar : Fin r → Bool := C.syndrome {u₃}
    let M_single : ℕ := (Finset.univ.filter fun u : Fin n => C.syndrome {u} = sStar).card
    let C_pair : ℝ := ∑ e ∈ edges.filter (fun e => C.syndrome e = sStar), c e
    let yLin : Fin (K + 1) → Fin r → Bool := fun t => if t = Fin.last K then sStar else fun _ => false
    ∃ (hu : C.inKer (symmDiff {u₃} (noisyRefCorr C P K yLin)))
      (he : C.inKer (symmDiff e₀ (noisyRefCorr C P K yLin))),
      let ℓ_single := C.classOf _ hu
      let ℓ_pair := C.classOf _ he
      ℓ_pair ≠ ℓ_single ∧
      ∀ ℓ : C.LogicalClass, ∀ δ' > 0, ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        |combinedJointMass C P K (p j) v (q j) (linearPairsStepProb edges c (p j)) yLin ℓ / p j -
          (if ℓ = ℓ_single then (M_single : ℝ) * (1 - v)
           else if ℓ = ℓ_pair then C_pair else 0)| < δ' := by
  classical
  intro sStar M_single C_pair
  dsimp only
  let yLin : Fin (K + 1) → Fin r → Bool := fun t => if t = Fin.last K then sStar else fun _ => false
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hsStar_ne0 : sStar ≠ fun _ => false := fun hz =>
    C.no_weight_one_ker ((C.inKer_iff_syndrome_zero _).mpr hz) (Finset.card_singleton u₃)
  have he₀_syn : C.syndrome e₀ = sStar := (C.syndrome_eq_iff_symmDiff_inKer _ _).mpr hL'_ker
  -- Reference classes on `yLin`: `ℓ_single` (class of `{u₃}`) vs `ℓ_pair` (class of `e₀`), strictly distinct!
  have hker_u3 : C.inKer (symmDiff {u₃} (noisyRefCorr C P K yLin)) :=
    noisyRefCorr_syndrome_compat C P (by simp [yLin, sStar])
  have hker_e0 : C.inKer (symmDiff e₀ (noisyRefCorr C P K yLin)) :=
    noisyRefCorr_syndrome_compat C P (by simp [yLin, he₀_syn])
  let ℓ_single : C.LogicalClass := C.classOf _ hker_u3
  let ℓ_pair : C.LogicalClass := C.classOf _ hker_e0
  have hℓ_ne : ℓ_pair ≠ ℓ_single := by
    intro heq
    have hst := (C.classOf_eq_iff hker_e0 hker_u3).mp heq
    rw [symmDiff_cancel_right_both] at hst
    exact hL'_not hst
  -- 2. Uniform order-`p` limits on `yLin = (0, …, 0, sStar)` for EVERY logical class `ℓ`!
  let C_bg : ℝ := ∑ F ∈ edges.powerset, ∏ e ∈ F, c e
  have hC_bg_ge1 : 1 ≤ C_bg := by
    dsimp only [C_bg]
    have hpt : (∏ e ∈ (∅ : Finset (Finset (Fin n))), c e) = 1 := by simp
    rw [← hpt]
    exact Finset.single_le_sum (f := fun F => ∏ e ∈ F, c e)
      (fun F hF => Finset.prod_nonneg fun e he => hc_nn e (Finset.mem_powerset.mp hF he))
      (Finset.empty_mem_powerset edges)
  have hC_bg_pos : 0 < C_bg := lt_of_lt_of_le zero_lt_one hC_bg_ge1
  have hstep_le_pow : ∀ {p' : ℝ} (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
      (hcp1 : ∀ e ∈ edges, c e * p' ≤ 1) (s : Finset (Fin n)) (k : ℕ),
      (∀ F ∈ edges.powerset, totalSymmDiff F id = s → k ≤ F.card) →
      linearPairsStepProb edges c p' s ≤ C_bg * p' ^ k := by
    intro p' hp'0 hp'1 hcp1 s k hk
    unfold linearPairsStepProb
    calc ∑ F ∈ edges.powerset.filter (fun F => totalSymmDiff F id = s),
          (∏ e ∈ F, c e * p') * (∏ e ∈ edges \ F, (1 - c e * p'))
        ≤ ∑ F ∈ edges.powerset.filter (fun F => totalSymmDiff F id = s),
            (∏ e ∈ F, c e) * p' ^ k := by
          refine Finset.sum_le_sum fun F hF => ?_
          have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
          have hFk := hk F (Finset.mem_filter.mp hF).1 (Finset.mem_filter.mp hF).2
          have hprod1 : (∏ e ∈ F, c e * p') = (∏ e ∈ F, c e) * p' ^ F.card := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
          have hprod2 : ∏ e ∈ edges \ F, (1 - c e * p') ≤ 1 :=
            Finset.prod_le_one
              (fun e he => sub_nonneg.mpr (hcp1 e (Finset.mem_sdiff.mp he).1))
              (fun e he => by linarith [mul_nonneg (hc_nn e (Finset.mem_sdiff.mp he).1) hp'0])
          have hcprod_nn : 0 ≤ ∏ e ∈ F, c e := Finset.prod_nonneg fun e he => hc_nn e (hFsub he)
          rw [hprod1]
          exact le_trans (mul_le_of_le_one_right (mul_nonneg hcprod_nn (pow_nonneg hp'0 _)) hprod2)
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp'0 hp'1 hFk) hcprod_nn)
      _ ≤ ∑ F ∈ edges.powerset, (∏ e ∈ F, c e) * p' ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun F hF _ =>
            mul_nonneg (Finset.prod_nonneg fun e he => hc_nn e (Finset.mem_powerset.mp hF he))
              (pow_nonneg hp'0 _)
      _ = C_bg * p' ^ k := by rw [← Finset.sum_mul]
  have hstep_le1 : ∀ {p' : ℝ} (hp'0 : 0 ≤ p') (hcp1 : ∀ e ∈ edges, c e * p' ≤ 1)
      (s : Finset (Fin n)), linearPairsStepProb edges c p' s ≤ 1 := by
    intro p' hp'0 hcp1 s
    rw [← sum_linearPairsStepProb_eq_one edges c p']
    exact Finset.single_le_sum (fun s' _ => linearPairsStepProb_nonneg hp'0 hc_nn hcp1 s')
      (Finset.mem_univ s)
  have hstep_ne_empty : ∀ {p' : ℝ} (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
      (hcp1 : ∀ e ∈ edges, c e * p' ≤ 1) {s : Finset (Fin n)}, s ≠ ∅ →
      linearPairsStepProb edges c p' s ≤ C_bg * p' := by
    intro p' hp'0 hp'1 hcp1 s hs
    have h := hstep_le_pow hp'0 hp'1 hcp1 s 1 (fun F _ hF => by
      by_contra h0
      have hFemp : F = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hFemp, totalSymmDiff_empty] at hF
      exact hs hF.symm)
    simpa using h
  -- Exact decomposition of `linearPairsStepProb edges c p' e` for `e ∈ edges`:
  -- `c e * p' * ∏_{e' ∈ edges \ {e}} (1 - c e' * p') + rem_e` with `0 ≤ rem_e ≤ C_bg * p'^2`!
  have hstep_edge_approx : ∀ {p' : ℝ} (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1)
      (hcp1 : ∀ e ∈ edges, c e * p' ≤ 1) {e : Finset (Fin n)} (he : e ∈ edges),
      0 ≤ linearPairsStepProb edges c p' e -
            c e * p' * (∏ e' ∈ edges.erase e, (1 - c e' * p')) ∧
      linearPairsStepProb edges c p' e -
            c e * p' * (∏ e' ∈ edges.erase e, (1 - c e' * p')) ≤ C_bg * p' ^ 2 := by
    intro p' hp'0 hp'1 hcp1 e he
    have hsing_mem : ({e} : Finset (Finset (Fin n))) ∈
        edges.powerset.filter (fun F => totalSymmDiff F id = e) := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
      refine ⟨he, totalSymmDiff_singleton e⟩
    have hsplit := Finset.add_sum_erase
      (s := edges.powerset.filter (fun F => totalSymmDiff F id = e))
      (f := fun F => (∏ e' ∈ F, c e' * p') * (∏ e' ∈ edges \ F, (1 - c e' * p')))
      (a := {e}) hsing_mem
    have hterm_eq : (∏ e' ∈ ({e} : Finset (Finset (Fin n))), c e' * p') *
        (∏ e' ∈ edges \ {e}, (1 - c e' * p')) =
        c e * p' * (∏ e' ∈ edges.erase e, (1 - c e' * p')) := by
      rw [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase]
    have hdiff_eq : linearPairsStepProb edges c p' e -
          c e * p' * (∏ e' ∈ edges.erase e, (1 - c e' * p')) =
        ∑ F ∈ (edges.powerset.filter (fun F => totalSymmDiff F id = e)).erase {e},
          (∏ e' ∈ F, c e' * p') * (∏ e' ∈ edges \ F, (1 - c e' * p')) := by
      unfold linearPairsStepProb; dsimp only at hsplit; rw [hterm_eq] at hsplit; linarith only [hsplit]
    rw [hdiff_eq]
    constructor
    · refine Finset.sum_nonneg fun F hF => ?_
      have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hF).2).1
      exact mul_nonneg (Finset.prod_nonneg fun e' he' => mul_nonneg (hc_nn e' (hFsub he')) hp'0)
        (Finset.prod_nonneg fun e' he' => sub_nonneg.mpr (hcp1 e' (Finset.mem_sdiff.mp he').1))
    · calc ∑ F ∈ (edges.powerset.filter (fun F => totalSymmDiff F id = e)).erase {e},
            (∏ e' ∈ F, c e' * p') * (∏ e' ∈ edges \ F, (1 - c e' * p'))
          ≤ ∑ F ∈ (edges.powerset.filter (fun F => totalSymmDiff F id = e)).erase {e},
              (∏ e' ∈ F, c e') * p' ^ 2 := by
            refine Finset.sum_le_sum fun F hF => ?_
            have hne := (Finset.mem_erase.mp hF).1
            have hFmem := Finset.mem_filter.mp (Finset.mem_erase.mp hF).2
            have hFsub := Finset.mem_powerset.mp hFmem.1
            have hF2 : 2 ≤ F.card := by
              by_contra hlt
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : F.card ≤ 1) with h0 | h1
              · have hF0 : F = ∅ := Finset.card_eq_zero.mp h0
                rw [hF0, totalSymmDiff_empty] at hFmem
                have := hpair e he; rw [← hFmem.2, Finset.card_empty] at this; omega
              · rcases Finset.card_eq_one.mp h1 with ⟨e', rfl⟩
                rw [totalSymmDiff_singleton] at hFmem; exact hne (by rw [hFmem.2])
            have hprod1 : (∏ e' ∈ F, c e' * p') = (∏ e' ∈ F, c e') * p' ^ F.card := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
            have hprod2 : ∏ e' ∈ edges \ F, (1 - c e' * p') ≤ 1 :=
              Finset.prod_le_one
                (fun e' he' => sub_nonneg.mpr (hcp1 e' (Finset.mem_sdiff.mp he').1))
                (fun e' he' => by linarith [mul_nonneg (hc_nn e' (Finset.mem_sdiff.mp he').1) hp'0])
            have hcprod_nn : 0 ≤ ∏ e' ∈ F, c e' := Finset.prod_nonneg fun e' he' => hc_nn e' (hFsub he')
            rw [hprod1]
            exact le_trans (mul_le_of_le_one_right (mul_nonneg hcprod_nn (pow_nonneg hp'0 _)) hprod2)
              (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp'0 hp'1 hF2) hcprod_nn)
        _ ≤ ∑ F ∈ edges.powerset, (∏ e' ∈ F, c e') * p' ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.filter_subset _ _))
              fun F hF _ => mul_nonneg (Finset.prod_nonneg fun e' he' => hc_nn e' (Finset.mem_powerset.mp hF he'))
                (pow_nonneg hp'0 2)
        _ = C_bg * p' ^ 2 := by rw [← Finset.sum_mul]
  -- Explicit canonical trajectories on `yLin`
  let singleU : Finset (Fin n) := Finset.univ.filter fun u : Fin n => C.syndrome {u} = sStar
  let pairE : Finset (Finset (Fin n)) := edges.filter fun e => C.syndrome e = sStar
  let Z_of_u : Fin n → (Fin n → Fin (K + 1) → Bool) := fun u i t => decide (i = u ∧ t = Fin.last K)
  let Z0 : Fin n → Fin (K + 1) → Bool := fun _ _ => false
  let ζ0 : Fin (K + 1) → Finset (Fin n) := fun _ => ∅
  let ζ_of_e : Finset (Fin n) → (Fin (K + 1) → Finset (Fin n)) := fun e t =>
    if t = Fin.last K then e else ∅
  -- Properties of `(Z_of_u u, ζ0)` for `u ∈ singleU`
  have hsingle_props : ∀ u ∈ singleU,
      isCSSDeadTimeTraj (Z_of_u u) ∧
      terminalErr (totalTraj (Z_of_u u) ζ0) = {u} ∧
      C.syndrome (terminalErr (totalTraj (Z_of_u u) ζ0)) = sStar ∧
      cssTrajClass C (noisyRefCorr C P K yLin) (totalTraj (Z_of_u u) ζ0) = some ℓ_single ∧
      interFlipCount (cumSyndromeRecord C (totalTraj (Z_of_u u) ζ0)) yLin = 0 ∧
      (∀ p' v' : ℝ, multiWordProb p' (cssDeadTimeRet K v') (Z_of_u u) =
        p' * (1 - v') * (1 - ((K : ℝ) + 1) * p' + p' * v') ^ (n - 1)) := by
    intro u hu
    have husyn : C.syndrome {u} = sStar := (Finset.mem_filter.mp hu).2
    have htot_eq : totalTraj (Z_of_u u) ζ0 = Z_of_u u := by
      funext i t; simp [totalTraj, ζ0]
    have hround : ∀ t : Fin (K + 1), roundSupp (Z_of_u u) t = if t = Fin.last K then {u} else ∅ := by
      intro t; ext i; by_cases ht : t = Fin.last K <;> simp [roundSupp, Z_of_u, ht]
    have hadm : isCSSDeadTimeTraj (Z_of_u u) := by
      intro i
      by_cases hi : i = u
      · subst hi; refine Or.inr (Or.inl ?_)
        have hws : wordSupport (Z_of_u i i) = {Fin.last K} := by ext t; simp [wordSupport, Z_of_u]
        rw [hws, Finset.card_singleton]
      · refine Or.inl ?_; ext t; simp [wordSupport, Z_of_u, hi]
    have hterm : terminalErr (totalTraj (Z_of_u u) ζ0) = {u} := by
      rw [htot_eq]; ext i
      simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and, hround,
        Finset.mem_singleton]
      have hf : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ if t = Fin.last K then ({u} : Finset (Fin n)) else ∅) =
          if i = u then {Fin.last K} else ∅ := by
        ext t; by_cases ht : t = Fin.last K <;> by_cases hi : i = u <;> simp [ht, hi]
      rw [hf]; by_cases hi : i = u <;> simp [hi]
    have hsyn : C.syndrome (terminalErr (totalTraj (Z_of_u u) ζ0)) = sStar := by rw [hterm, husyn]
    have hcls : cssTrajClass C (noisyRefCorr C P K yLin) (totalTraj (Z_of_u u) ζ0) = some ℓ_single := by
      have hker := noisyRefCorr_syndrome_compat C P (y := yLin) (by rw [hsyn]; simp [yLin])
      unfold cssTrajClass; rw [dif_pos hker]; congr 1
      dsimp only [ℓ_single]
      rw [C.classOf_eq_iff, hterm, symmDiff_cancel_right_both]
      have hker1 : C.inKer (symmDiff {u} {u₃}) := (C.syndrome_eq_iff_symmDiff_inKer _ _).mp husyn
      have hlt : (symmDiff ({u} : Finset (Fin n)) {u₃}).card < 2 * C.halfDist + 1 := by
        have := card_symmDiff_le_add ({u} : Finset (Fin n)) {u₃}
        simp only [Finset.card_singleton] at this; omega
      exact C.mem_stabX_of_inKer_of_card_lt hker1 hlt
    have hfl : interFlipCount (cumSyndromeRecord C (totalTraj (Z_of_u u) ζ0)) yLin = 0 := by
      rw [interFlipCount_eq_zero_iff]; intro t
      have hne : t.castSucc ≠ Fin.last K := Fin.castSucc_ne_last t
      have hcum : cumErr (totalTraj (Z_of_u u) ζ0) t.castSucc = ∅ := by
        rw [htot_eq]; ext i
        simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and, hround,
          Finset.notMem_empty, iff_false]
        have hf : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.castSucc).filter
            fun τ => i ∈ if τ = Fin.last K then ({u} : Finset (Fin n)) else ∅) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro τ hτ
          have hle : τ ≤ t.castSucc := (Finset.mem_filter.mp hτ).2
          have hτL : τ ≠ Fin.last K := by
            intro hL; rw [hL] at hle
            have := Fin.le_iff_val_le_val.mp hle
            simp only [Fin.val_last, Fin.val_castSucc] at this; omega
          simp [hτL]
        rw [hf]; simp
      simp only [cumSyndromeRecord, hcum, yLin, if_neg hne]
      exact (C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty
    have hmw : ∀ p' v' : ℝ, multiWordProb p' (cssDeadTimeRet K v') (Z_of_u u) =
        p' * (1 - v') * (1 - ((K : ℝ) + 1) * p' + p' * v') ^ (n - 1) := by
      intro p' v'
      obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK p' v' hadm
      have hint0 : ∑ t ∈ interiorRounds K, (roundSupp (Z_of_u u) t).card = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have htL : t ≠ Fin.last K := (Finset.mem_filter.mp ht).2.2
          simp [hround t, htL]
      rw [hex, hround 0, hround (Fin.last K), if_neg h0ne, if_pos rfl, hint0]
      simp only [Finset.empty_union, Finset.card_singleton, add_zero, pow_one, symmDiff_empty_left,
        Finset.empty_inter, Finset.card_empty, pow_zero, mul_one]
      ring
    exact ⟨hadm, hterm, hsyn, hcls, hfl, hmw⟩
  -- Properties of `(Z0, ζ_of_e e)` for `e ∈ pairE`
  have hpair_props : ∀ e ∈ pairE,
      isCSSDeadTimeTraj Z0 ∧
      terminalErr (totalTraj Z0 (ζ_of_e e)) = e ∧
      C.syndrome (terminalErr (totalTraj Z0 (ζ_of_e e))) = sStar ∧
      cssTrajClass C (noisyRefCorr C P K yLin) (totalTraj Z0 (ζ_of_e e)) = some ℓ_pair ∧
      interFlipCount (cumSyndromeRecord C (totalTraj Z0 (ζ_of_e e))) yLin = 0 ∧
      (∀ p' v' : ℝ, multiWordProb p' (cssDeadTimeRet K v') Z0 =
        (1 - ((K : ℝ) + 1) * p' + p' * v') ^ n) ∧
      (∀ p' : ℝ, bgSeqProb (linearPairsStepProb edges c p') (ζ_of_e e) =
        (linearPairsStepProb edges c p' ∅) ^ K * linearPairsStepProb edges c p' e) := by
    intro e he
    have he_edges : e ∈ edges := (Finset.mem_filter.mp he).1
    have hesyn : C.syndrome e = sStar := (Finset.mem_filter.mp he).2
    have hround : ∀ t : Fin (K + 1), roundSupp (totalTraj Z0 (ζ_of_e e)) t = if t = Fin.last K then e else ∅ := by
      intro t; rw [roundSupp_totalTraj]
      have hZ0r : roundSupp Z0 t = ∅ := by ext i; simp [roundSupp, Z0]
      rw [hZ0r, symmDiff_empty_left]
    have hadm : isCSSDeadTimeTraj Z0 := fun _ => Or.inl (by ext t; simp [wordSupport, Z0])
    have hterm : terminalErr (totalTraj Z0 (ζ_of_e e)) = e := by
      ext i
      simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and, hround]
      have hf : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ if t = Fin.last K then e else ∅) =
          if i ∈ e then {Fin.last K} else ∅ := by
        ext t; by_cases ht : t = Fin.last K <;> by_cases hi : i ∈ e <;> simp [ht, hi]
      rw [hf]; by_cases hi : i ∈ e <;> simp [hi]
    have hsyn : C.syndrome (terminalErr (totalTraj Z0 (ζ_of_e e))) = sStar := by rw [hterm, hesyn]
    have hcls : cssTrajClass C (noisyRefCorr C P K yLin) (totalTraj Z0 (ζ_of_e e)) = some ℓ_pair := by
      have hker := noisyRefCorr_syndrome_compat C P (y := yLin) (by rw [hsyn]; simp [yLin])
      unfold cssTrajClass; rw [dif_pos hker]; congr 1
      dsimp only [ℓ_pair]
      rw [C.classOf_eq_iff, hterm, symmDiff_cancel_right_both]
      exact hpair_coset e he_edges hesyn
    have hfl : interFlipCount (cumSyndromeRecord C (totalTraj Z0 (ζ_of_e e))) yLin = 0 := by
      rw [interFlipCount_eq_zero_iff]; intro t
      have hne : t.castSucc ≠ Fin.last K := Fin.castSucc_ne_last t
      have hcum : cumErr (totalTraj Z0 (ζ_of_e e)) t.castSucc = ∅ := by
        ext i
        simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and, hround,
          Finset.notMem_empty, iff_false]
        have hf : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.castSucc).filter
            fun τ => i ∈ if τ = Fin.last K then e else ∅) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro τ hτ
          have hle : τ ≤ t.castSucc := (Finset.mem_filter.mp hτ).2
          have hτL : τ ≠ Fin.last K := by
            intro hL; rw [hL] at hle
            have := Fin.le_iff_val_le_val.mp hle
            simp only [Fin.val_last, Fin.val_castSucc] at this; omega
          simp [hτL]
        rw [hf]; simp
      simp only [cumSyndromeRecord, hcum, yLin, if_neg hne]
      exact (C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty
    have hmw : ∀ p' v' : ℝ, multiWordProb p' (cssDeadTimeRet K v') Z0 =
        (1 - ((K : ℝ) + 1) * p' + p' * v') ^ n := by
      intro p' v'
      obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK p' v' hadm
      have hr0 : ∀ t, roundSupp Z0 t = ∅ := fun t => by ext i; simp [roundSupp, Z0]
      simp only [hr0, Finset.empty_union, Finset.card_empty, Finset.sum_const_zero, add_zero,
        Nat.sub_zero, Finset.empty_inter, symmDiff_empty_left, pow_zero, mul_one, one_mul] at hex
      exact hex
    have hbg : ∀ p' : ℝ, bgSeqProb (linearPairsStepProb edges c p') (ζ_of_e e) =
        (linearPairsStepProb edges c p' ∅) ^ K * linearPairsStepProb edges c p' e := by
      intro p'
      unfold bgSeqProb
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last K))]
      have h1 : linearPairsStepProb edges c p' (ζ_of_e e (Fin.last K)) = linearPairsStepProb edges c p' e := by
        simp [ζ_of_e]
      have h2 : ∏ t ∈ Finset.univ.erase (Fin.last K), linearPairsStepProb edges c p' (ζ_of_e e t) =
          (linearPairsStepProb edges c p' ∅) ^ K := by
        have hcongr : ∀ t ∈ Finset.univ.erase (Fin.last K),
            linearPairsStepProb edges c p' (ζ_of_e e t) = linearPairsStepProb edges c p' ∅ := by
          intro t ht; simp [ζ_of_e, (Finset.mem_erase.mp ht).1]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        simp
      rw [h1, h2, mul_comm]
    exact ⟨hadm, hterm, hsyn, hcls, hfl, hmw, hbg⟩
  -- Complete classification of all `(Z, ζ)` with `eventOrder = 1` and `interFlipCount = 0`
  let S_single : Finset ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) :=
    singleU.image fun u => (Z_of_u u, ζ0)
  let S_pair : Finset ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) :=
    pairE.image fun e => (Z0, ζ_of_e e)
  have hinj_u : Set.InjOn (fun u : Fin n => (Z_of_u u, ζ0)) singleU := by
    intro u₁ _ u₂ _ heq
    have h1 : Z_of_u u₁ u₁ (Fin.last K) = Z_of_u u₂ u₁ (Fin.last K) :=
      congrFun (congrFun (congrArg Prod.fst heq) u₁) (Fin.last K)
    simpa [Z_of_u] using h1
  have hinj_e : Set.InjOn (fun e : Finset (Fin n) => (Z0, ζ_of_e e)) pairE := by
    intro e₁ _ e₂ _ heq
    have h1 := congrFun (congrArg Prod.snd heq) (Fin.last K)
    simpa [ζ_of_e] using h1
  -- Uniform convergence of `combinedJointMass ... yLin ℓ / p j` for EVERY `ℓ`
  have hlim_all : ∀ ℓ : C.LogicalClass, ∀ δ' > 0, ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |combinedJointMass C P K (p j) v (q j) (linearPairsStepProb edges c (p j)) yLin ℓ / p j -
        (if ℓ = ℓ_single then (M_single : ℝ) * (1 - v)
         else if ℓ = ℓ_pair then C_pair else 0)| < δ' := by
    intro ℓ δ' hδ'
    let T_all : Finset ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) :=
      Finset.univ.filter fun Zζ =>
        C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = sStar ∧
        cssTrajClass C (noisyRefCorr C P K yLin) (totalTraj Zζ.1 Zζ.2) = some ℓ
    have hT_eq : (Finset.univ.filter fun Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) =>
        C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = yLin (Fin.last K) ∧
        cssTrajClass C (noisyRefCorr C P K yLin) (totalTraj Zζ.1 Zζ.2) = some ℓ) = T_all := by
      ext Zζ; simp [T_all, yLin]
    let S_lead := if ℓ = ℓ_single then S_single else if ℓ = ℓ_pair then S_pair else ∅
    have hS_lead_sub : S_lead ⊆ T_all := by
      dsimp only [S_lead]
      split_ifs with h1 h2
      · subst h1; intro Zζ hZζ
        rcases Finset.mem_image.mp hZζ with ⟨u, hu, rfl⟩
        have hp := hsingle_props u hu
        simp only [T_all, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp.2.2.1, hp.2.2.2.1⟩
      · subst h2; intro Zζ hZζ
        rcases Finset.mem_image.mp hZζ with ⟨e, he, rfl⟩
        have hp := hpair_props e he
        simp only [T_all, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp.2.2.1, hp.2.2.2.1⟩
      · exact Finset.empty_subset _
    let S_rem := T_all \ S_lead
    -- Every `Zζ ∈ S_rem` contributes `≤ C_bg^(K+1) * (p' + q')` after dividing by `p'`!
    have hrem_le : ∀ {p' v' q' : ℝ}, 0 < p' → p' ≤ 1 → ((K : ℝ) + 1) * p' ≤ 1 →
        0 ≤ v' → v' ≤ 1 → 0 ≤ q' → q' ≤ 1 → (∀ e ∈ edges, c e * p' ≤ 1) →
        (∑ Zζ ∈ S_rem, multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
          noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p' ≤
        (S_rem.card : ℝ) * C_bg ^ (K + 1) * (p' + q') := by
      intro p' v' q' hp'0 hp'1 hp'K hv'0 hv'1 hq'0 hq'1 hcp1
      rw [Finset.sum_div]
      calc ∑ Zζ ∈ S_rem, (multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
            bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
            noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p'
          ≤ ∑ _Zζ ∈ S_rem, C_bg ^ (K + 1) * (p' + q') := by
            refine Finset.sum_le_sum fun Zζ hZζ => ?_
            have hTmem := (Finset.mem_sdiff.mp hZζ).1
            have hnotL := (Finset.mem_sdiff.mp hZζ).2
            have hsyn := (Finset.mem_filter.mp hTmem).2.1
            have hcls := (Finset.mem_filter.mp hTmem).2.2
            by_cases hadm : isCSSDeadTimeTraj Zζ.1
            · set bgCnt : ℕ := ∑ t : Fin (K + 1), if Zζ.2 t = ∅ then 0 else 1
              have hbg_le : bgSeqProb (linearPairsStepProb edges c p') Zζ.2 ≤
                  C_bg ^ (K + 1) * p' ^ bgCnt := by
                unfold bgSeqProb
                have hpt : ∀ t : Fin (K + 1), linearPairsStepProb edges c p' (Zζ.2 t) ≤
                    C_bg * p' ^ (if Zζ.2 t = ∅ then 0 else 1) := by
                  intro t
                  by_cases ht : Zζ.2 t = ∅
                  · simp only [if_pos ht, pow_zero, mul_one]
                    exact le_trans (hstep_le1 (le_of_lt hp'0) hcp1 _) hC_bg_ge1
                  · simp only [if_neg ht, pow_one]
                    exact hstep_ne_empty (le_of_lt hp'0) hp'1 hcp1 ht
                calc ∏ t : Fin (K + 1), linearPairsStepProb edges c p' (Zζ.2 t)
                    ≤ ∏ t : Fin (K + 1), (C_bg * p' ^ (if Zζ.2 t = ∅ then 0 else 1)) :=
                      Finset.prod_le_prod (fun t _ => linearPairsStepProb_nonneg (le_of_lt hp'0) hc_nn hcp1 _)
                        (fun t _ => hpt t)
                  _ = (∏ _t : Fin (K + 1), C_bg) * ∏ t : Fin (K + 1), p' ^ (if Zζ.2 t = ∅ then 0 else 1) :=
                      Finset.prod_mul_distrib
                  _ = C_bg ^ (K + 1) * p' ^ bgCnt := by
                      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_pow_eq_pow_sum]
              have hmw := multiWordProb_cssDeadTime_le_pow hK (le_of_lt hp'0) hp'K hv'0 hv'1 Zζ.1
              have hmw_nn := multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp'0) hp'K hv'0 hv'1 Zζ.1
              have hbg_nn : 0 ≤ bgSeqProb (linearPairsStepProb edges c p') Zζ.2 :=
                Finset.prod_nonneg fun _ _ => linearPairsStepProb_nonneg (le_of_lt hp'0) hc_nn hcp1 _
              have hro_nn := noisyReadoutProb_nonneg hq'0 hq'1 (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin
              have hro1 := noisyReadoutProb_le_one hq'0 hq'1 (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin
              -- Case split on `trajWeight Zζ.1 + bgCnt`
              have hord_pos : 1 ≤ trajWeight Zζ.1 + bgCnt := by
                by_contra h0
                have htw0 : trajWeight Zζ.1 = 0 := by omega
                have hbc0 : bgCnt = 0 := by omega
                have hZ0 : ∀ t, roundSupp Zζ.1 t = ∅ := by
                  intro t
                  by_cases ht0 : t = 0
                  · subst ht0; unfold trajWeight at htw0
                    have : (roundSupp Zζ.1 0).card ≤ (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)).card :=
                      Finset.card_le_card Finset.subset_union_left
                    exact Finset.card_eq_zero.mp (by omega)
                  · by_cases htL : t = Fin.last K
                    · subst htL; unfold trajWeight at htw0
                      have : (roundSupp Zζ.1 (Fin.last K)).card ≤ (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)).card :=
                        Finset.card_le_card Finset.subset_union_right
                      exact Finset.card_eq_zero.mp (by omega)
                    · unfold trajWeight at htw0
                      have h1 : (roundSupp Zζ.1 t).card ≤ ∑ τ ∈ interiorRounds K, (roundSupp Zζ.1 τ).card :=
                        Finset.single_le_sum (f := fun τ => (roundSupp Zζ.1 τ).card) (fun _ _ => Nat.zero_le _)
                          (by simp [interiorRounds, ht0, htL])
                      exact Finset.card_eq_zero.mp (by omega)
                have hζ0' : ∀ t, Zζ.2 t = ∅ := by
                  intro t; by_contra hne
                  have h1 : (if Zζ.2 t = ∅ then 0 else 1) ≤ bgCnt :=
                    Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else 1)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                  simp [hne] at h1; omega
                have hte0 : terminalErr (totalTraj Zζ.1 Zζ.2) = ∅ := by
                  ext i; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ,
                    true_and, roundSupp_totalTraj, hZ0, hζ0', symmDiff_empty_left, Finset.notMem_empty,
                    iff_false]
                  simp
                rw [hte0] at hsyn
                exact hsStar_ne0 (hsyn.symm.trans ((C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty))
              by_cases hord2 : 2 ≤ trajWeight Zζ.1 + bgCnt
              · have hnum : multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
                    bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
                    noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin ≤
                    C_bg ^ (K + 1) * p' ^ 2 := by
                  have h1 := mul_le_mul hmw hbg_le hbg_nn (pow_nonneg (le_of_lt hp'0) _)
                  have h2 : p' ^ trajWeight Zζ.1 * (C_bg ^ (K + 1) * p' ^ bgCnt) =
                      C_bg ^ (K + 1) * p' ^ (trajWeight Zζ.1 + bgCnt) := by rw [pow_add]; ring
                  rw [h2] at h1
                  exact le_trans (mul_le_of_le_one_right (mul_nonneg hmw_nn hbg_nn) hro1)
                    (le_trans h1 (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (le_of_lt hp'0) hp'1 hord2)
                      (pow_nonneg (le_of_lt hC_bg_pos) _)))
                have hdiv : C_bg ^ (K + 1) * p' ^ 2 / p' = C_bg ^ (K + 1) * p' := by
                  rw [sq]; field_simp [ne_of_gt hp'0]
                calc _ ≤ C_bg ^ (K + 1) * p' ^ 2 / p' := div_le_div_of_nonneg_right hnum (le_of_lt hp'0)
                  _ = C_bg ^ (K + 1) * p' := hdiv
                  _ ≤ C_bg ^ (K + 1) * (p' + q') :=
                      mul_le_mul_of_nonneg_left (by linarith only [hq'0]) (pow_nonneg (le_of_lt hC_bg_pos) _)
              · have hord1 : trajWeight Zζ.1 + bgCnt = 1 := by omega
                by_cases hfl0 : interFlipCount (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin = 0
                · -- `eventOrder = 1` AND `interFlipCount = 0`!
                  -- If `trajWeight Zζ.1 = 1, bgCnt = 0`: MUST be in `S_single` (contradicts `hnotL`!)
                  -- If `trajWeight Zζ.1 = 0, bgCnt = 1`: `Zζ.2 (last K) = s`; if `s ∈ edges`, in `S_pair` (contradicts `hnotL`), else `s ∉ edges` ⇒ `F.card ≥ 2` ⇒ `O(p'^2)`!
                  rcases (by omega : (trajWeight Zζ.1 = 1 ∧ bgCnt = 0) ∨ (trajWeight Zζ.1 = 0 ∧ bgCnt = 1))
                    with ⟨htw1, hbc0⟩ | ⟨htw0, hbc1⟩
                  · exfalso
                    have hζ0' : Zζ.2 = ζ0 := by
                      funext t; by_contra hne
                      have h1 : (if Zζ.2 t = ∅ then 0 else 1) ≤ bgCnt :=
                        Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else 1)
                          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                      dsimp only [ζ0] at hne; rw [if_neg hne] at h1; omega
                    -- Show `roundSupp Zζ.1 t = ∅` for every `t ≠ Fin.last K`
                    have hpre0 : ∀ t : Fin K, roundSupp Zζ.1 t.castSucc = ∅ := by
                      intro t
                      -- Induction on `t.val`: or simpler, `cumErr (totalTraj Zζ.1 ζ0) t.castSucc` has card `≤ 1` and syndrome `0`!
                      have hfl_t := (interFlipCount_eq_zero_iff _ _).mp hfl0 t
                      have hne : t.castSucc ≠ Fin.last K := Fin.castSucc_ne_last t
                      simp only [cumSyndromeRecord, yLin, if_neg hne] at hfl_t
                      have hcum_le1 : (cumErr (totalTraj Zζ.1 Zζ.2) t.castSucc).card ≤ 1 := by
                        rw [hζ0']; have htot : totalTraj Zζ.1 ζ0 = Zζ.1 := by funext i τ; simp [totalTraj, ζ0]
                        rw [htot]
                        have hsub : cumErr Zζ.1 t.castSucc ⊆
                            (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)) ∪
                            (interiorRounds K).biUnion (roundSupp Zζ.1) := by
                          intro i hi
                          simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                          have hne' : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.castSucc).filter
                              fun τ => i ∈ roundSupp Zζ.1 τ).Nonempty := by
                            by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hi
                          rcases hne' with ⟨τ, hτ⟩
                          have hiτ := (Finset.mem_filter.mp hτ).2
                          by_cases hτ0 : τ = 0
                          · subst hτ0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hiτ)
                          · by_cases hτL : τ = Fin.last K
                            · subst hτL; exact Finset.mem_union_left _ (Finset.mem_union_right _ hiτ)
                            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                                ⟨τ, by simp [interiorRounds, hτ0, hτL], hiτ⟩)
                        calc (cumErr Zζ.1 t.castSucc).card
                            ≤ ((roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)) ∪
                                (interiorRounds K).biUnion (roundSupp Zζ.1)).card := Finset.card_le_card hsub
                          _ ≤ (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)).card +
                                ((interiorRounds K).biUnion (roundSupp Zζ.1)).card := Finset.card_union_le _ _
                          _ ≤ trajWeight Zζ.1 := by unfold trajWeight; gcongr; exact Finset.card_biUnion_le
                          _ = 1 := htw1
                      have hcum0 : cumErr Zζ.1 t.castSucc = ∅ := by
                        rw [hζ0'] at hfl_t hcum_le1
                        have htot : totalTraj Zζ.1 ζ0 = Zζ.1 := by funext i τ; simp [totalTraj, ζ0]
                        rw [htot] at hfl_t hcum_le1
                        have hker : C.inKer (cumErr Zζ.1 t.castSucc) := (C.inKer_iff_syndrome_zero _).mpr hfl_t
                        by_contra hne0
                        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
                        exact C.no_weight_one_ker hker (by omega)
                      -- Wait: prove for ALL `t' : Fin K` that `cumErr Zζ.1 t'.castSucc = ∅`, then `roundSupp` at `0` and `t.succ` are `∅`!
                      have hall_cum0 : ∀ t' : Fin K, cumErr Zζ.1 t'.castSucc = ∅ := by
                        intro t'
                        have hft' := (interFlipCount_eq_zero_iff _ _).mp hfl0 t'
                        have hne' := Fin.castSucc_ne_last t'
                        simp only [cumSyndromeRecord, yLin, if_neg hne', hζ0'] at hft'
                        have htot : totalTraj Zζ.1 ζ0 = Zζ.1 := by funext i τ; simp [totalTraj, ζ0]
                        rw [htot] at hft'
                        have hker : C.inKer (cumErr Zζ.1 t'.castSucc) := (C.inKer_iff_syndrome_zero _).mpr hft'
                        have hle1 : (cumErr Zζ.1 t'.castSucc).card ≤ 1 := by
                          have hsub : cumErr Zζ.1 t'.castSucc ⊆
                              (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)) ∪
                              (interiorRounds K).biUnion (roundSupp Zζ.1) := by
                            intro i hi
                            simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                            have hne'' : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t'.castSucc).filter
                                fun τ => i ∈ roundSupp Zζ.1 τ).Nonempty := by
                              by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hi
                            rcases hne'' with ⟨τ, hτ⟩
                            have hiτ := (Finset.mem_filter.mp hτ).2
                            by_cases hτ0 : τ = 0
                            · subst hτ0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hiτ)
                            · by_cases hτL : τ = Fin.last K
                              · subst hτL; exact Finset.mem_union_left _ (Finset.mem_union_right _ hiτ)
                              · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                                  ⟨τ, by simp [interiorRounds, hτ0, hτL], hiτ⟩)
                          calc (cumErr Zζ.1 t'.castSucc).card
                              ≤ ((roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)) ∪
                                  (interiorRounds K).biUnion (roundSupp Zζ.1)).card := Finset.card_le_card hsub
                            _ ≤ (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)).card +
                                  ((interiorRounds K).biUnion (roundSupp Zζ.1)).card := Finset.card_union_le _ _
                            _ ≤ trajWeight Zζ.1 := by unfold trajWeight; gcongr; exact Finset.card_biUnion_le
                            _ = 1 := htw1
                        by_contra hne0
                        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
                        exact C.no_weight_one_ker hker (by omega)
                      by_cases ht0 : t.castSucc = 0
                      · have := hall_cum0 t; rw [ht0] at this
                        have hc0 : cumErr Zζ.1 (0 : Fin (K + 1)) = roundSupp Zζ.1 0 := by
                          unfold cumErr
                          have hf : (Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ (0 : Fin (K + 1))) = insert 0 ∅ := by
                            ext τ; simp
                          rw [hf, totalSymmDiff_insert (Finset.notMem_empty 0), totalSymmDiff_empty, symmDiff_empty_right]
                        rw [ht0, ← hc0]; exact this
                      · obtain ⟨t', ht'eq⟩ := Fin.exists_succ_eq.mpr ht0
                        have hprev := hall_cum0 t'
                        have hcur := hall_cum0 t
                        have hstep : cumErr Zζ.1 t'.succ = symmDiff (roundSupp Zζ.1 t'.succ) (cumErr Zζ.1 t'.castSucc) := by
                          unfold cumErr
                          have hnot : t'.succ ∉ Finset.univ.filter (fun τ : Fin (K + 1) => τ ≤ t'.castSucc) := by
                            simp [Fin.le_iff_val_le_val]
                          have hf : (Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t'.succ) =
                              insert t'.succ (Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t'.castSucc) := by
                            ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                              Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
                          rw [hf, totalSymmDiff_insert hnot]
                        rw [← ht'eq, hstep, hprev, symmDiff_empty_right] at hcur
                        rwa [← ht'eq]
                    -- Therefore `roundSupp Zζ.1 (Fin.last K)` has card `1`, say `{u}`, and `Zζ = (Z_of_u u, ζ0)`!
                    have hr0 : roundSupp Zζ.1 0 = ∅ := hpre0 ⟨0, by omega⟩
                    have hrInt : ∀ t ∈ interiorRounds K, roundSupp Zζ.1 t = ∅ := by
                      intro t ht
                      have htL : t ≠ Fin.last K := (Finset.mem_filter.mp ht).2.2
                      obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr htL
                      exact hpre0 t'
                    have hrL_card : (roundSupp Zζ.1 (Fin.last K)).card = 1 := by
                      unfold trajWeight at htw1
                      have hint0 : ∑ t ∈ interiorRounds K, (roundSupp Zζ.1 t).card = 0 :=
                        Finset.sum_eq_zero fun t ht => by simp [hrInt t ht]
                      rw [hr0, Finset.empty_union, hint0, add_zero] at htw1; exact htw1
                    rcases Finset.card_eq_one.mp hrL_card with ⟨u, huL⟩
                    have hZ_eq : Zζ.1 = Z_of_u u := by
                      funext i t
                      by_cases htL : t = Fin.last K
                      · subst htL
                        have : i ∈ roundSupp Zζ.1 (Fin.last K) ↔ i = u := by rw [huL]; simp
                        simp only [roundSupp, Finset.mem_filter, Finset.mem_univ, true_and] at this
                        by_cases hi : i = u
                        · subst hi; simp [Z_of_u, this.mpr rfl]
                        · have hf : Zζ.1 i (Fin.last K) ≠ true := fun h => hi (this.mp h)
                          cases h : Zζ.1 i (Fin.last K) <;> simp_all [Z_of_u]
                      · obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr htL
                        have hmt := hpre0 t'
                        have hf : i ∉ roundSupp Zζ.1 t'.castSucc := by rw [hmt]; exact Finset.notMem_empty i
                        simp only [roundSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hf
                        cases h : Zζ.1 i t'.castSucc <;> simp_all [Z_of_u]
                    have hpair_eq : Zζ = (Z_of_u u, ζ0) := Prod.ext hZ_eq hζ0'
                    have hu_mem : u ∈ singleU := by
                      rw [hpair_eq] at hsyn
                      have htot : totalTraj (Z_of_u u) ζ0 = Z_of_u u := by funext i t; simp [totalTraj, ζ0]
                      have hte : terminalErr (Z_of_u u) = {u} := by
                        ext i; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ,
                          true_and, Finset.mem_singleton]
                        have hf : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ roundSupp (Z_of_u u) t) =
                            if i = u then {Fin.last K} else ∅ := by
                          ext t; by_cases ht : t = Fin.last K <;> by_cases hi : i = u <;> simp [roundSupp, Z_of_u, ht, hi]
                        rw [hf]; by_cases hi : i = u <;> simp [hi]
                      rw [htot, hte] at hsyn; simp [singleU, hsyn]
                    have hcls' := (hsingle_props u hu_mem).2.2.2.1
                    rw [hpair_eq] at hcls
                    have hℓ_eq : ℓ = ℓ_single := Option.some.inj (hcls.symm.trans hcls')
                    apply hnotL
                    dsimp only [S_lead]; rw [if_pos hℓ_eq, hpair_eq]
                    exact Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩
                  · -- `trajWeight Zζ.1 = 0`, `bgCnt = 1`, `interFlipCount = 0`!
                    have hZ_eq : Zζ.1 = Z0 := by
                      funext i t
                      by_contra hne
                      have hi : i ∈ roundSupp Zζ.1 t := by
                        simp only [roundSupp, Finset.mem_filter, Finset.mem_univ, true_and]
                        cases h : Zζ.1 i t <;> simp_all [Z0]
                      have hpos : 1 ≤ (roundSupp Zζ.1 t).card := Finset.card_pos.mpr ⟨i, hi⟩
                      have hle : (roundSupp Zζ.1 t).card ≤ trajWeight Zζ.1 := by
                        unfold trajWeight
                        by_cases ht0 : t = 0
                        · subst ht0; exact le_trans (Finset.card_le_card Finset.subset_union_left) (Nat.le_add_right _ _)
                        · by_cases htL : t = Fin.last K
                          · subst htL; exact le_trans (Finset.card_le_card Finset.subset_union_right) (Nat.le_add_right _ _)
                          · exact le_trans (Finset.single_le_sum (f := fun τ => (roundSupp Zζ.1 τ).card)
                              (fun _ _ => Nat.zero_le _) (by simp [interiorRounds, ht0, htL])) (Nat.le_add_left _ _)
                      omega
                    -- Unique round `t₀` with `Zζ.2 t₀ ≠ ∅`; show `t₀ = Fin.last K`!
                    have hex_t : ∃ t₀ : Fin (K + 1), Zζ.2 t₀ ≠ ∅ ∧ ∀ t ≠ t₀, Zζ.2 t = ∅ := by
                      have hcard1 : (Finset.univ.filter fun t : Fin (K + 1) => Zζ.2 t ≠ ∅).card = 1 := by
                        have hrew : bgCnt = (Finset.univ.filter fun t : Fin (K + 1) => Zζ.2 t ≠ ∅).card := by
                          dsimp only [bgCnt]; rw [Finset.card_filter]
                          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp_all
                        omega
                      rcases Finset.card_eq_one.mp hcard1 with ⟨t₀, ht₀⟩
                      refine ⟨t₀, ?_, ?_⟩
                      · have : t₀ ∈ Finset.univ.filter (fun t : Fin (K + 1) => Zζ.2 t ≠ ∅) := by rw [ht₀]; simp
                        exact (Finset.mem_filter.mp this).2
                      · intro t hne; by_contra htne
                        have : t ∈ Finset.univ.filter (fun τ : Fin (K + 1) => Zζ.2 τ ≠ ∅) := by simp [htne]
                        rw [ht₀, Finset.mem_singleton] at this; exact hne this
                    rcases hex_t with ⟨t₀, ht₀_ne, ht₀_uniq⟩
                    have htot_r : ∀ t, roundSupp (totalTraj Zζ.1 Zζ.2) t = Zζ.2 t := by
                      intro t; rw [roundSupp_totalTraj, hZ_eq]
                      have : roundSupp Z0 t = ∅ := by ext i; simp [roundSupp, Z0]
                      rw [this, symmDiff_empty_left]
                    have hterm : terminalErr (totalTraj Zζ.1 Zζ.2) = Zζ.2 t₀ := by
                      ext i; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ,
                        true_and, htot_r]
                      have hf : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ Zζ.2 t) =
                          if i ∈ Zζ.2 t₀ then {t₀} else ∅ := by
                        ext t; by_cases ht : t = t₀
                        · subst ht; by_cases hi : i ∈ Zζ.2 t <;> simp [hi]
                        · by_cases hi : i ∈ Zζ.2 t₀ <;> simp [ht, ht₀_uniq t ht, hi]
                      rw [hf]; by_cases hi : i ∈ Zζ.2 t₀ <;> simp [hi]
                    have ht₀_last : t₀ = Fin.last K := by
                      by_contra hneL
                      obtain ⟨t', ht'⟩ := Fin.exists_castSucc_eq.mpr hneL
                      have hfl_t := (interFlipCount_eq_zero_iff _ _).mp hfl0 t'
                      simp only [cumSyndromeRecord, yLin, if_neg (Fin.castSucc_ne_last t')] at hfl_t
                      have hcum : cumErr (totalTraj Zζ.1 Zζ.2) t'.castSucc = Zζ.2 t₀ := by
                        ext i; simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ,
                          true_and, htot_r]
                        have hf : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t'.castSucc).filter
                            fun τ => i ∈ Zζ.2 τ) = if i ∈ Zζ.2 t₀ then {t₀} else ∅ := by
                          ext τ; by_cases hτ : τ = t₀
                          · subst hτ; by_cases hi : i ∈ Zζ.2 τ <;> simp [hi, ht']
                          · by_cases hi : i ∈ Zζ.2 t₀ <;> simp [hτ, ht₀_uniq τ hτ, hi]
                        rw [hf]; by_cases hi : i ∈ Zζ.2 t₀ <;> simp [hi]
                      rw [hcum] at hfl_t
                      rw [hterm] at hsyn
                      exact hsStar_ne0 (hsyn.symm.trans hfl_t)
                    subst ht₀_last
                    set s := Zζ.2 (Fin.last K)
                    have hζ_eq : Zζ.2 = ζ_of_e s := by
                      funext t; by_cases ht : t = Fin.last K
                      · subst ht; simp [ζ_of_e, s]
                      · simp [ζ_of_e, ht, ht₀_uniq t ht]
                    have hs_not_edge : s ∉ edges := by
                      intro hs_in
                      have hs_mem : s ∈ pairE := by
                        simp only [pairE, Finset.mem_filter]; rw [hterm] at hsyn; exact ⟨hs_in, hsyn⟩
                      have hpair_eq : Zζ = (Z0, ζ_of_e s) := Prod.ext hZ_eq hζ_eq
                      have hcls' := (hpair_props s hs_mem).2.2.2.1
                      rw [hpair_eq] at hcls
                      have hℓ_eq : ℓ = ℓ_pair := Option.some.inj (hcls.symm.trans hcls')
                      apply hnotL
                      dsimp only [S_lead]; rw [if_neg (hℓ_eq ▸ hℓ_ne), if_pos hℓ_eq, hpair_eq]
                      exact Finset.mem_image.mpr ⟨s, hs_mem, rfl⟩
                    -- Since `s ∉ edges` and `s ≠ ∅`, every `F` generating `s` has `2 ≤ F.card` ⇒ `stepProb s ≤ C_bg * p'^2`!
                    have hs_le2 : linearPairsStepProb edges c p' s ≤ C_bg * p' ^ 2 :=
                      hstep_le_pow (le_of_lt hp'0) hp'1 hcp1 s 2 fun F hF hFs => by
                        by_contra hlt
                        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : F.card ≤ 1) with h0 | h1
                        · have hF0 : F = ∅ := Finset.card_eq_zero.mp h0
                          rw [hF0, totalSymmDiff_empty] at hFs; exact ht₀_ne hFs.symm
                        · rcases Finset.card_eq_one.mp h1 with ⟨e', rfl⟩
                          rw [totalSymmDiff_singleton] at hFs
                          have he'in : e' ∈ edges := Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hF)
                          exact hs_not_edge (hFs ▸ he'in)
                    have hbg_le2 : bgSeqProb (linearPairsStepProb edges c p') Zζ.2 ≤ C_bg ^ (K + 1) * p' ^ 2 := by
                      rw [hζ_eq]; unfold bgSeqProb
                      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last K))]
                      have hlast : linearPairsStepProb edges c p' (ζ_of_e s (Fin.last K)) ≤ C_bg * p' ^ 2 := by
                        simpa [ζ_of_e] using hs_le2
                      have hrest : ∏ t ∈ Finset.univ.erase (Fin.last K), linearPairsStepProb edges c p' (ζ_of_e s t) ≤ 1 :=
                        Finset.prod_le_one (fun t _ => linearPairsStepProb_nonneg (le_of_lt hp'0) hc_nn hcp1 _)
                          (fun t _ => hstep_le1 (le_of_lt hp'0) hcp1 _)
                      have hC_ge : C_bg ≤ C_bg ^ (K + 1) := by
                        simpa using pow_le_pow_right₀ hC_bg_ge1 (by omega : 1 ≤ K + 1)
                      exact le_trans (mul_le_of_le_one_right (linearPairsStepProb_nonneg (le_of_lt hp'0) hc_nn hcp1 _) hrest)
                        (le_trans hlast (mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (le_of_lt hp'0) 2)))
                    have hmw1 : multiWordProb p' (cssDeadTimeRet K v') Zζ.1 ≤ 1 := by
                      have h1 := multiWordProb_cssDeadTime_le_pow hK (le_of_lt hp'0) hp'K hv'0 hv'1 Zζ.1
                      rw [htw0, pow_zero] at h1; exact h1
                    have hnum : multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
                        bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
                        noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin ≤
                        C_bg ^ (K + 1) * p' ^ 2 :=
                      le_trans (mul_le_of_le_one_right (mul_nonneg hmw_nn hbg_nn) hro1)
                        (le_trans (mul_le_of_le_one_left hbg_nn hmw1) hbg_le2)
                    have hdiv : C_bg ^ (K + 1) * p' ^ 2 / p' = C_bg ^ (K + 1) * p' := by
                      rw [sq]; field_simp [ne_of_gt hp'0]
                    calc _ ≤ C_bg ^ (K + 1) * p' ^ 2 / p' := div_le_div_of_nonneg_right hnum (le_of_lt hp'0)
                      _ = C_bg ^ (K + 1) * p' := hdiv
                      _ ≤ C_bg ^ (K + 1) * (p' + q') :=
                          mul_le_mul_of_nonneg_left (by linarith only [hq'0]) (pow_nonneg (le_of_lt hC_bg_pos) _)
                · -- `eventOrder = 1` AND `interFlipCount ≥ 1` ⇒ `≤ C_bg^(K+1) * q'`!
                  have hfl1 : 1 ≤ interFlipCount (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin := by omega
                  have hro_q : noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin ≤ q' := by
                    unfold noisyReadoutProb; split_ifs
                    · have h1 := pow_le_pow_of_le_one hq'0 hq'1 hfl1; rw [pow_one] at h1
                      exact le_trans (mul_le_of_le_one_right (pow_nonneg hq'0 _)
                        (pow_le_one₀ (sub_nonneg.mpr hq'1) (by linarith only [hq'0]))) h1
                    · exact hq'0
                  have hprod_le : multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
                      bgSeqProb (linearPairsStepProb edges c p') Zζ.2 ≤ C_bg ^ (K + 1) * p' := by
                    have h1 := mul_le_mul hmw hbg_le hbg_nn (pow_nonneg (le_of_lt hp'0) _)
                    have h2 : p' ^ trajWeight Zζ.1 * (C_bg ^ (K + 1) * p' ^ bgCnt) =
                        C_bg ^ (K + 1) * p' ^ (trajWeight Zζ.1 + bgCnt) := by rw [pow_add]; ring
                    rw [h2, hord1, pow_one] at h1; exact h1
                  have hnum : multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
                      bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
                      noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin ≤
                      C_bg ^ (K + 1) * p' * q' :=
                    mul_le_mul hprod_le hro_q hro_nn (mul_nonneg (pow_nonneg (le_of_lt hC_bg_pos) _) (le_of_lt hp'0))
                  have hdiv : C_bg ^ (K + 1) * p' * q' / p' = C_bg ^ (K + 1) * q' := by
                    field_simp [ne_of_gt hp'0]
                  calc _ ≤ C_bg ^ (K + 1) * p' * q' / p' := div_le_div_of_nonneg_right hnum (le_of_lt hp'0)
                    _ = C_bg ^ (K + 1) * q' := hdiv
                    _ ≤ C_bg ^ (K + 1) * (p' + q') :=
                        mul_le_mul_of_nonneg_left (by linarith only [hp'0]) (pow_nonneg (le_of_lt hC_bg_pos) _)
            · rw [multiWordProb_cssDeadTime_eq_zero_of_not_adm hK p' v' hadm, zero_mul, zero_mul, zero_div]
              positivity
        _ = (S_rem.card : ℝ) * C_bg ^ (K + 1) * (p' + q') := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    -- Convergence of the scalar factors as `j → ∞`
    have hbg0_tend : Tendsto (fun j => linearPairsStepProb edges c (p j) ∅) atTop (𝓝 1) := by
      -- Squeeze between `1 - (∑ c e) * p j` and `1`
      have hlo : Tendsto (fun j => 1 - (∑ e ∈ edges, c e) * p j) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := ∑ e ∈ edges, c e)).mul hp_zero)
      have hcp_sm : ∀ᶠ j in atTop, ∀ e ∈ edges, c e * p j ≤ 1 := by
        have hce_le : ∀ e ∈ edges, c e ≤ ∑ e' ∈ edges, c e' :=
          fun e he => Finset.single_le_sum hc_nn he
        have hsum_nn : 0 ≤ ∑ e ∈ edges, c e := Finset.sum_nonneg hc_nn
        have hp_bd : ∀ᶠ j in atTop, p j < 1 / (1 + ∑ e ∈ edges, c e) :=
          (tendsto_order.mp hp_zero).2 _ (by positivity)
        filter_upwards [hp_pos, hp_bd] with j hpj hbd
        intro e he
        have h1 : p j * (1 + ∑ e' ∈ edges, c e') < 1 :=
          (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + ∑ e' ∈ edges, c e')).mp hbd
        have h2 : c e * p j ≤ p j * (1 + ∑ e' ∈ edges, c e') := by
          rw [mul_comm (p j)]
          exact mul_le_mul_of_nonneg_right (by linarith [hce_le e he]) (le_of_lt hpj)
        linarith only [h1, h2]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
      · filter_upwards [hp_pos, hcp_sm] with j hpj hcpj
        unfold linearPairsStepProb
        have hmem : (∅ : Finset (Finset (Fin n))) ∈ edges.powerset.filter (fun F => totalSymmDiff F id = ∅) := by
          simp [totalSymmDiff_empty]
        have hle := Finset.single_le_sum
          (f := fun F => (∏ e ∈ F, c e * p j) * (∏ e ∈ edges \ F, (1 - c e * p j)))
          (fun F hF => by
            have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
            exact mul_nonneg (Finset.prod_nonneg fun e he => mul_nonneg (hc_nn e (hFsub he)) (le_of_lt hpj))
              (Finset.prod_nonneg fun e he => sub_nonneg.mpr (hcpj e (Finset.mem_sdiff.mp he).1))) hmem
        simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty] at hle
        have hbern : ∀ s : Finset (Finset (Fin n)), (∀ e ∈ s, 0 ≤ c e * p j ∧ c e * p j ≤ 1) →
            1 - ∑ e ∈ s, c e * p j ≤ ∏ e ∈ s, (1 - c e * p j) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert e s hes ih =>
            intro hs
            rw [Finset.sum_insert hes, Finset.prod_insert hes]
            have he := hs e (Finset.mem_insert_self e s)
            have ih' := ih fun e' he' => hs e' (Finset.mem_insert_of_mem he')
            have hsn : 0 ≤ ∑ e' ∈ s, c e' * p j := Finset.sum_nonneg fun e' he' => (hs e' (Finset.mem_insert_of_mem he')).1
            nlinarith only [he.1, he.2, ih', hsn]
        have hb := hbern edges (fun e he => ⟨mul_nonneg (hc_nn e he) (le_of_lt hpj), hcpj e he⟩)
        rw [← Finset.sum_mul] at hb; linarith only [hle, hb]
      · filter_upwards [hp_pos, hcp_sm] with j hpj hcpj
        exact hstep_le1 (le_of_lt hpj) hcpj ∅
    have hsm : ∀ᶠ j in atTop, p j ≤ 1 ∧ ((K : ℝ) + 1) * p j ≤ 1 ∧
        (∀ e ∈ edges, c e * p j ≤ 1) ∧ q j ≤ 1 := by
      have h1 : ∀ᶠ j in atTop, p j < 1 / ((K : ℝ) + 1) := (tendsto_order.mp hp_zero).2 _ (by positivity)
      have h2 : ∀ᶠ j in atTop, p j < 1 / (1 + ∑ e ∈ edges, c e) :=
        (tendsto_order.mp hp_zero).2 _ (by have := Finset.sum_nonneg hc_nn; positivity)
      have h3 : ∀ᶠ j in atTop, q j < 1 := (tendsto_order.mp hq_zero).2 1 (by norm_num)
      filter_upwards [hp_pos, h1, h2, h3] with j hpj hj1 hj2 hj3
      have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
      have h1' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hj1
      have h2' := (lt_div_iff₀ (by have := Finset.sum_nonneg hc_nn; positivity :
        (0 : ℝ) < 1 + ∑ e ∈ edges, c e)).mp hj2
      refine ⟨by nlinarith only [hpj, h1', hK1], by linarith only [h1'], ?_, le_of_lt hj3⟩
      intro e he
      have hce : c e ≤ ∑ e' ∈ edges, c e' := Finset.single_le_sum hc_nn he
      have : c e * p j ≤ (1 + ∑ e' ∈ edges, c e') * p j :=
        mul_le_mul_of_nonneg_right (by linarith only [hce]) (le_of_lt hpj)
      linarith only [this, h2']
    have hrem_sm : ∀ᶠ j in atTop, (S_rem.card : ℝ) * C_bg ^ (K + 1) * (p j + q j) < δ' / 2 := by
      have ht : Tendsto (fun j => (S_rem.card : ℝ) * C_bg ^ (K + 1) * (p j + q j)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (S_rem.card : ℝ) * C_bg ^ (K + 1))).mul (hp_zero.add hq_zero)
      exact (tendsto_order.mp ht).2 (δ' / 2) (by positivity)
    have hfac_low_tend : Tendsto (fun j =>
        (1 - ((K : ℝ) + 1) * p j) ^ n * (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) *
          (1 - q j) ^ (K * r) * (∏ e' ∈ edges, (1 - c e' * p j))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun j => (1 - ((K : ℝ) + 1) * p j) ^ n) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (K : ℝ) + 1)).mul hp_zero)).pow n
      have h2 : Tendsto (fun j => (linearPairsStepProb edges c (p j) ∅) ^ (K + 1)) atTop (𝓝 1) := by
        simpa using hbg0_tend.pow (K + 1)
      have h3 : Tendsto (fun j => (1 - q j) ^ (K * r)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_zero).pow (K * r)
      have h4 : Tendsto (fun j => ∏ e' ∈ edges, (1 - c e' * p j)) atTop (𝓝 1) := by
        simpa using tendsto_finsetProd edges fun e' _ =>
          ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := c e')).mul hp_zero))
      simpa using ((h1.mul h2).mul h3).mul h4
    have hlead_sm : ∀ᶠ j in atTop,
        (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) *
          (1 - q j) ^ (K * r) * (∏ e' ∈ edges, (1 - c e' * p j))) *
          ((M_single : ℝ) + C_pair + 1) + (pairE.card : ℝ) * C_bg * p j < δ' / 2 := by
      have h1 : Tendsto (fun j =>
          (1 - (1 - ((K : ℝ) + 1) * p j) ^ n * (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) *
            (1 - q j) ^ (K * r) * (∏ e' ∈ edges, (1 - c e' * p j))) *
            ((M_single : ℝ) + C_pair + 1)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hfac_low_tend).mul
          (tendsto_const_nhds (x := (M_single : ℝ) + C_pair + 1))
      have h2 : Tendsto (fun j => (pairE.card : ℝ) * C_bg * p j) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (pairE.card : ℝ) * C_bg)).mul hp_zero
      exact (tendsto_order.mp (by simpa using h1.add h2)).2 (δ' / 2) (by positivity)
    filter_upwards [hp_pos, hq_nn, hsm, hrem_sm, hlead_sm] with j hpj hqj0 ⟨hpj1, hpjK, hcpj, hqj1⟩ hre hle
    intro v hv
    have hsplit_sum : combinedJointMass C P K (p j) v (q j) (linearPairsStepProb edges c (p j)) yLin ℓ / p j =
        (∑ Zζ ∈ S_lead, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c (p j)) Zζ.2 *
          noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p j +
        (∑ Zζ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c (p j)) Zζ.2 *
          noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p j := by
      unfold combinedJointMass
      rw [hT_eq, ← add_div]
      congr 1
      exact (Finset.sum_sdiff hS_lead_sub).symm.trans (add_comm _ _)
    have hrem_abs :
        |(∑ Zζ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c (p j)) Zζ.2 *
          noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p j| < δ' / 2 := by
      have hnn : 0 ≤ (∑ Zζ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c (p j)) Zζ.2 *
          noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p j :=
        div_nonneg (Finset.sum_nonneg fun Zζ _ =>
          mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hpj) hpjK hv.1 hv.2 Zζ.1)
            (Finset.prod_nonneg fun _ _ => linearPairsStepProb_nonneg (le_of_lt hpj) hc_nn hcpj _))
            (noisyReadoutProb_nonneg hqj0 hqj1 _ _)) (le_of_lt hpj)
      rw [abs_of_nonneg hnn]
      exact lt_of_le_of_lt (hrem_le hpj hpj1 hpjK hv.1 hv.2 hqj0 hqj1 hcpj) hre
    -- Common scalar bounds for leading terms
    set lowFac := (1 - ((K : ℝ) + 1) * p j) ^ n * (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) *
      (1 - q j) ^ (K * r) * (∏ e' ∈ edges, (1 - c e' * p j))
    have hbg0_nn : 0 ≤ linearPairsStepProb edges c (p j) ∅ :=
      linearPairsStepProb_nonneg (le_of_lt hpj) hc_nn hcpj ∅
    have hbg0_le1 : linearPairsStepProb edges c (p j) ∅ ≤ 1 := hstep_le1 (le_of_lt hpj) hcpj ∅
    have ha0 : 0 ≤ 1 - ((K : ℝ) + 1) * p j := by linarith only [hpjK]
    have hpv_nn : 0 ≤ p j * v := mul_nonneg (le_of_lt hpj) hv.1
    have ha0v : 0 ≤ 1 - ((K : ℝ) + 1) * p j + p j * v := by linarith only [ha0, hpv_nn]
    have ha1v : 1 - ((K : ℝ) + 1) * p j + p j * v ≤ 1 := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
      have hpv1 : p j * v ≤ p j := mul_le_of_le_one_right (le_of_lt hpj) hv.2
      have hKp : p j ≤ ((K : ℝ) + 1) * p j := by nlinarith only [hpj, hK1]
      linarith only [hpv1, hKp]
    have hprod_e_nn : 0 ≤ ∏ e' ∈ edges, (1 - c e' * p j) :=
      Finset.prod_nonneg fun e' he' => sub_nonneg.mpr (hcpj e' he')
    have hprod_e_le1 : ∏ e' ∈ edges, (1 - c e' * p j) ≤ 1 :=
      Finset.prod_le_one (fun e' he' => sub_nonneg.mpr (hcpj e' he'))
        (fun e' he' => by linarith only [mul_nonneg (hc_nn e' he') (le_of_lt hpj)])
    have hlow_le1 : lowFac ≤ 1 := by
      dsimp only [lowFac]
      have h1 : (1 - ((K : ℝ) + 1) * p j) ^ n ≤ 1 := pow_le_one₀ ha0 (by
        have : 0 ≤ ((K : ℝ) + 1) * p j := by positivity
        linarith only [this])
      have h2 : (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) ≤ 1 := pow_le_one₀ hbg0_nn hbg0_le1
      have h3 : (1 - q j) ^ (K * r) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hqj1) (by linarith only [hqj0])
      have h12 : (1 - ((K : ℝ) + 1) * p j) ^ n * (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) ≤ 1 :=
        le_trans (mul_le_of_le_one_right (pow_nonneg ha0 _) h2) h1
      have h123 : (1 - ((K : ℝ) + 1) * p j) ^ n * (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) *
          (1 - q j) ^ (K * r) ≤ 1 :=
        le_trans (mul_le_of_le_one_right (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hbg0_nn _)) h3) h12
      exact le_trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hbg0_nn _))
        (pow_nonneg (sub_nonneg.mpr hqj1) _)) hprod_e_le1) h123
    -- Bound the `S_lead` error in all three cases of `ℓ`
    have hlead_abs :
        |(∑ Zζ ∈ S_lead, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c (p j)) Zζ.2 *
          noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p j -
          (if ℓ = ℓ_single then (M_single : ℝ) * (1 - v)
           else if ℓ = ℓ_pair then C_pair else 0)| < δ' / 2 := by
      dsimp only [S_lead]
      by_cases h1 : ℓ = ℓ_single
      · simp only [if_pos h1]
        rw [Finset.sum_image hinj_u]
        have hterm : ∀ u ∈ singleU,
            multiWordProb (p j) (cssDeadTimeRet K v) (Z_of_u u) *
              bgSeqProb (linearPairsStepProb edges c (p j)) ζ0 *
              noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj (Z_of_u u) ζ0)) yLin =
            p j * (1 - v) * ((1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - 1) *
              (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) * (1 - q j) ^ (K * r)) := by
          intro u hu
          have hp := hsingle_props u hu
          have hbg0 : bgSeqProb (linearPairsStepProb edges c (p j)) ζ0 =
              (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) := by
            unfold bgSeqProb; simp [ζ0]
          have hro : noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj (Z_of_u u) ζ0)) yLin =
              (1 - q j) ^ (K * r) := by
            unfold noisyReadoutProb
            rw [if_pos (by rw [cumSyndromeRecord_last, hp.2.2.1]; simp [yLin]), hp.2.2.2.2.1,
              pow_zero, one_mul, Nat.sub_zero]
          rw [hp.2.2.2.2.2 (p j) v, hbg0, hro]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        set fac := (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - 1) *
          (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) * (1 - q j) ^ (K * r)
        have hfac_lo : lowFac ≤ fac := by
          dsimp only [lowFac, fac]
          have h1' : (1 - ((K : ℝ) + 1) * p j) ^ n ≤ (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - 1) :=
            le_trans (pow_le_pow_of_le_one ha0 (by
              have : 0 ≤ ((K : ℝ) + 1) * p j := by positivity
              linarith only [this]) (Nat.sub_le n 1))
              (pow_le_pow_left₀ ha0 (by linarith only [hpv_nn]) _)
          have h2' : (1 - ((K : ℝ) + 1) * p j) ^ n * (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) *
              (1 - q j) ^ (K * r) ≤ fac := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1' (pow_nonneg hbg0_nn _))
              (pow_nonneg (sub_nonneg.mpr hqj1) _)
          exact le_trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hbg0_nn _))
            (pow_nonneg (sub_nonneg.mpr hqj1) _)) hprod_e_le1) h2'
        have hfac_hi : fac ≤ 1 := by
          dsimp only [fac]
          have h1' : (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - 1) ≤ 1 := pow_le_one₀ ha0v ha1v
          have h2' : (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) ≤ 1 := pow_le_one₀ hbg0_nn hbg0_le1
          have h3' : (1 - q j) ^ (K * r) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hqj1) (by linarith only [hqj0])
          exact le_trans (mul_le_of_le_one_right (mul_nonneg (pow_nonneg ha0v _) (pow_nonneg hbg0_nn _)) h3')
            (le_trans (mul_le_of_le_one_right (pow_nonneg ha0v _) h2') h1')
        have hdiv_eq : ((singleU.card : ℝ) * (p j * (1 - v) * fac)) / p j - (M_single : ℝ) * (1 - v) =
            (fac - 1) * ((M_single : ℝ) * (1 - v)) := by
          have hc_eq : (singleU.card : ℝ) = (M_single : ℝ) := rfl
          rw [hc_eq]; field_simp [ne_of_gt hpj]
        rw [hdiv_eq, abs_mul, abs_of_nonpos (by linarith only [hfac_hi]),
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hv.2))]
        have hM_le : (M_single : ℝ) * (1 - v) ≤ (M_single : ℝ) + C_pair + 1 := by
          have h1mv : (M_single : ℝ) * (1 - v) ≤ (M_single : ℝ) :=
            mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [hv.1])
          have hC_nn : 0 ≤ C_pair := Finset.sum_nonneg fun e he => hc_nn e (Finset.mem_filter.mp he).1
          linarith only [h1mv, hC_nn]
        have hmul_le := mul_le_mul (by linarith only [hfac_lo] : 1 - fac ≤ 1 - lowFac) hM_le
          (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hv.2)) (by linarith only [hlow_le1])
        have hpair_nn : 0 ≤ (pairE.card : ℝ) * C_bg * p j :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hC_bg_pos)) (le_of_lt hpj)
        linarith only [hmul_le, hpair_nn, hle]
      · by_cases h2 : ℓ = ℓ_pair
        · simp only [if_neg h1, if_pos h2]
          rw [Finset.sum_image hinj_e, Finset.sum_div]
          have hC_eq : C_pair = ∑ e ∈ pairE, c e := rfl
          rw [hC_eq, ← Finset.sum_sub_distrib]
          calc |∑ e ∈ pairE, ((multiWordProb (p j) (cssDeadTimeRet K v) Z0 *
                  bgSeqProb (linearPairsStepProb edges c (p j)) (ζ_of_e e) *
                  noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Z0 (ζ_of_e e))) yLin) / p j - c e)|
              ≤ ∑ e ∈ pairE, |(multiWordProb (p j) (cssDeadTimeRet K v) Z0 *
                  bgSeqProb (linearPairsStepProb edges c (p j)) (ζ_of_e e) *
                  noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Z0 (ζ_of_e e))) yLin) / p j - c e| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ e ∈ pairE, ((1 - lowFac) * c e + C_bg * p j) := by
                refine Finset.sum_le_sum fun e he => ?_
                have hp := hpair_props e he
                have he_edges : e ∈ edges := (Finset.mem_filter.mp he).1
                have hro : noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Z0 (ζ_of_e e))) yLin =
                    (1 - q j) ^ (K * r) := by
                  unfold noisyReadoutProb
                  rw [if_pos (by rw [cumSyndromeRecord_last, hp.2.2.1]; simp [yLin]), hp.2.2.2.2.1,
                    pow_zero, one_mul, Nat.sub_zero]
                rw [hp.2.2.2.2.2.1 (p j) v, hp.2.2.2.2.2.2 (p j), hro]
                set base := (1 - ((K : ℝ) + 1) * p j + p j * v) ^ n *
                  (linearPairsStepProb edges c (p j) ∅) ^ K * (1 - q j) ^ (K * r)
                set pe := ∏ e' ∈ edges.erase e, (1 - c e' * p j)
                set rem_e := linearPairsStepProb edges c (p j) e - c e * p j * pe
                have happrox := hstep_edge_approx (le_of_lt hpj) hpj1 hcpj he_edges
                have hbase_nn : 0 ≤ base :=
                  mul_nonneg (mul_nonneg (pow_nonneg ha0v _) (pow_nonneg hbg0_nn _))
                    (pow_nonneg (sub_nonneg.mpr hqj1) _)
                have hbase_le1 : base ≤ 1 := by
                  dsimp only [base]
                  have hb1 : (1 - ((K : ℝ) + 1) * p j + p j * v) ^ n ≤ 1 := pow_le_one₀ ha0v ha1v
                  have hb2 : (linearPairsStepProb edges c (p j) ∅) ^ K ≤ 1 := pow_le_one₀ hbg0_nn hbg0_le1
                  have hb3 : (1 - q j) ^ (K * r) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hqj1) (by linarith only [hqj0])
                  exact le_trans (mul_le_of_le_one_right (mul_nonneg (pow_nonneg ha0v _) (pow_nonneg hbg0_nn _)) hb3)
                    (le_trans (mul_le_of_le_one_right (pow_nonneg ha0v _) hb2) hb1)
                have hpe_nn : 0 ≤ pe :=
                  Finset.prod_nonneg fun e' he' => sub_nonneg.mpr (hcpj e' (Finset.mem_erase.mp he').2)
                have hpe_le1 : pe ≤ 1 :=
                  Finset.prod_le_one (fun e' he' => sub_nonneg.mpr (hcpj e' (Finset.mem_erase.mp he').2))
                    (fun e' he' => by linarith only [mul_nonneg (hc_nn e' (Finset.mem_erase.mp he').2) (le_of_lt hpj)])
                have hlow_bp : lowFac ≤ base * pe := by
                  dsimp only [lowFac, base, pe]
                  have h1' : (1 - ((K : ℝ) + 1) * p j) ^ n ≤ (1 - ((K : ℝ) + 1) * p j + p j * v) ^ n :=
                    pow_le_pow_left₀ ha0 (by linarith only [hpv_nn]) n
                  have h2' : (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) ≤
                      (linearPairsStepProb edges c (p j) ∅) ^ K :=
                    pow_le_pow_of_le_one hbg0_nn hbg0_le1 (Nat.le_succ K)
                  have h3' : ∏ e' ∈ edges, (1 - c e' * p j) ≤ ∏ e' ∈ edges.erase e, (1 - c e' * p j) := by
                    rw [← Finset.mul_prod_erase edges _ he_edges]
                    exact mul_le_of_le_one_left hpe_nn (by linarith only [mul_nonneg (hc_nn e he_edges) (le_of_lt hpj)])
                  have ha_mul : (1 - ((K : ℝ) + 1) * p j) ^ n * (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) ≤
                      (1 - ((K : ℝ) + 1) * p j + p j * v) ^ n * (linearPairsStepProb edges c (p j) ∅) ^ K :=
                    mul_le_mul h1' h2' (pow_nonneg hbg0_nn _) (pow_nonneg ha0v _)
                  exact mul_le_mul (mul_le_mul_of_nonneg_right ha_mul (pow_nonneg (sub_nonneg.mpr hqj1) _))
                    h3' hprod_e_nn hbase_nn
                have hbp_le1 : base * pe ≤ 1 := le_trans (mul_le_of_le_one_right hbase_nn hpe_le1) hbase_le1
                have hrew : ((1 - ((K : ℝ) + 1) * p j + p j * v) ^ n *
                    ((linearPairsStepProb edges c (p j) ∅) ^ K * linearPairsStepProb edges c (p j) e) *
                    (1 - q j) ^ (K * r)) / p j - c e =
                    (base * pe - 1) * c e + base * (rem_e / p j) := by
                  have hlin : linearPairsStepProb edges c (p j) e = c e * p j * pe + rem_e := by
                    dsimp only [rem_e]; ring
                  rw [hlin]; dsimp only [base]; field_simp [ne_of_gt hpj]; ring
                rw [hrew]
                have h1abs : |(base * pe - 1) * c e| ≤ (1 - lowFac) * c e := by
                  rw [abs_mul, abs_of_nonpos (by linarith only [hbp_le1]), abs_of_nonneg (hc_nn e he_edges)]
                  exact mul_le_mul_of_nonneg_right (by linarith only [hlow_bp]) (hc_nn e he_edges)
                have h2abs : |base * (rem_e / p j)| ≤ C_bg * p j := by
                  have hrem_nn : 0 ≤ rem_e := happrox.1
                  have hdiv_le : rem_e / p j ≤ C_bg * p j := by
                    rw [div_le_iff₀ hpj]
                    calc rem_e ≤ C_bg * p j ^ 2 := happrox.2
                      _ = C_bg * p j * p j := by ring
                  rw [abs_of_nonneg (mul_nonneg hbase_nn (div_nonneg hrem_nn (le_of_lt hpj)))]
                  exact le_trans (mul_le_of_le_one_left (div_nonneg hrem_nn (le_of_lt hpj)) hbase_le1) hdiv_le
                linarith only [abs_add_le ((base * pe - 1) * c e) (base * (rem_e / p j)), h1abs, h2abs]
            _ = (1 - lowFac) * C_pair + (pairE.card : ℝ) * C_bg * p j := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_assoc]
            _ < δ' / 2 := by
                have hC_le : C_pair ≤ (M_single : ℝ) + C_pair + 1 := by
                  have : (0 : ℝ) ≤ (M_single : ℝ) := Nat.cast_nonneg _; linarith only [this]
                have := mul_le_mul_of_nonneg_left hC_le (by linarith only [hlow_le1] : 0 ≤ 1 - lowFac)
                linarith only [this, hle]
        · simp only [if_neg h1, if_neg h2, Finset.sum_empty, zero_div, sub_zero, abs_zero]
          positivity
    rw [hsplit_sum]
    have hrew : (∑ Zζ ∈ S_lead, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c (p j)) Zζ.2 *
          noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p j +
        (∑ Zζ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c (p j)) Zζ.2 *
          noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p j -
        (if ℓ = ℓ_single then (M_single : ℝ) * (1 - v)
         else if ℓ = ℓ_pair then C_pair else 0) =
        ((∑ Zζ ∈ S_lead, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c (p j)) Zζ.2 *
          noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p j -
        (if ℓ = ℓ_single then (M_single : ℝ) * (1 - v)
         else if ℓ = ℓ_pair then C_pair else 0)) +
        (∑ Zζ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c (p j)) Zζ.2 *
          noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p j := by ring
    rw [hrew]
    linarith only [abs_add_le
      ((∑ Zζ ∈ S_lead, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 *
        bgSeqProb (linearPairsStepProb edges c (p j)) Zζ.2 *
        noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p j -
      (if ℓ = ℓ_single then (M_single : ℝ) * (1 - v)
       else if ℓ = ℓ_pair then C_pair else 0))
      ((∑ Zζ ∈ S_rem, multiWordProb (p j) (cssDeadTimeRet K v) Zζ.1 *
        bgSeqProb (linearPairsStepProb edges c (p j)) Zζ.2 *
        noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yLin) / p j),
      hlead_abs, hrem_abs]
  exact ⟨hker_u3, hker_e0, hℓ_ne, hlim_all⟩

set_option maxHeartbeats 1200000 in
/-- **Proposition S4(iii) — General order-`Θ(p)` global obstruction under distance-reducing linear
pairs (`d_eff = 2`)**:
suppose `C` is any admissible `d_X = 3` (`C.halfDist = 1`) CSS code with a linear-rate pair family
`edges` (`|e| = 2`, rate `c e * p`) containing a distance-reducing pair `e₀ ∈ edges` inside a
weight-3 logical `L' = e₀ ⊔ {u₃} ∈ ker H_Z \ stabX`. Set `s_* = H_Z {u₃}`,
`M_single = #{u : H_Z {u} = s_*} ≥ 1`, and `C_pair = ∑_{e ∈ edges, H_Z e = s_*} c e`.
Whenever
`M_single * (1 - v_B) < C_pair < M_single`,
then on both boundary-increment records, Law A (`v_A = p`)
strictly prefers the single-qubit coset (class `0`) while Law B (`v_B`) strictly prefers the
pair-fault coset (class `ℓ(L')`) at **order `Θ(p)`**, yielding a strictly positive `liminf` global
relative minimax excess risk as `(p, q) → (0⁺, 0⁺)` even though `d_eff = 2`! -/
theorem linearPairs_two_record_bound {K : ℕ} (hK : 2 ≤ K)
    (hm1 : C.halfDist = 1)
    {edges : Finset (Finset (Fin n))} (hpair : ∀ e ∈ edges, e.card = 2)
    {c : Finset (Fin n) → ℝ} (hc_nn : ∀ e ∈ edges, 0 ≤ c e)
    {u₃ : Fin n} {e₀ : Finset (Fin n)} (_he₀ : e₀ ∈ edges)
    (hL'_ker : C.inKer (symmDiff e₀ {u₃})) (hL'_not : symmDiff e₀ {u₃} ∉ C.stabX)
    -- Every pair `e ∈ edges` matching `H_Z {u₃}` lies in the SAME logical coset `ℓ(L')`
    (hpair_coset : ∀ e ∈ edges, C.syndrome e = C.syndrome {u₃} →
      symmDiff e e₀ ∈ C.stabX)
    {vB : ℝ} (hvB0 : 0 < vB) (hvB1 : vB < 1) :
    let sStar : Fin r → Bool := C.syndrome {u₃}
    let M_single : ℕ := (Finset.univ.filter fun u : Fin n => C.syndrome {u} = sStar).card
    let C_pair : ℝ := ∑ e ∈ edges.filter (fun e => C.syndrome e = sStar), c e
    let B_lin : ℝ := ((K : ℝ) + 1) * ((n : ℝ) + ∑ e ∈ edges, c e)
    (M_single : ℝ) * (1 - vB) < C_pair → C_pair < (M_single : ℝ) →
    let a : ℝ := (M_single : ℝ) - C_pair
    let b : ℝ := C_pair - (M_single : ℝ) * (1 - vB)
    0 < a ∧ 0 < b ∧ 0 < B_lin ∧ 0 < a * b / ((a + b) * B_lin) ∧
    ∀ {p q : ℕ → ℝ},
      (∀ᶠ j in atTop, 0 < p j) → Tendsto p atTop (𝓝 0) →
      (∀ᶠ j in atTop, 0 ≤ q j) → Tendsto q atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ j in atTop,
        0 < bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) ∧
        0 < bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) ∧
        ∀ δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass,
          2 * (a * b / ((a + b) * B_lin)) - ε ≤
            max ((risk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) δ -
                  bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)))) /
                  bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))))
                ((risk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) δ -
                  bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))) /
                  bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))) := by
  classical
  intro sStar M_single C_pair B_lin hC_lo hC_hi
  dsimp only
  set a : ℝ := (M_single : ℝ) - C_pair
  set b : ℝ := C_pair - (M_single : ℝ) * (1 - vB)
  have ha_pos : 0 < a := sub_pos.mpr hC_hi
  have hb_pos : 0 < b := sub_pos.mpr hC_lo
  have hM_pos : 1 ≤ M_single := Finset.card_pos.mpr ⟨u₃, by simp [sStar]⟩
  have hn_pos : 1 ≤ n := by
    have : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr ⟨u₃⟩
    simpa using this
  have hB_pos : 0 < B_lin := by
    dsimp only [B_lin]
    have hsum_nn : 0 ≤ ∑ e ∈ edges, c e := Finset.sum_nonneg hc_nn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    positivity
  have hrel_pos : 0 < a * b / ((a + b) * B_lin) := by positivity
  refine ⟨ha_pos, hb_pos, hB_pos, hrel_pos, ?_⟩
  intro p q hp_pos hp_zero hq_nn hq_zero ε hε
  -- Define the terminal-only single-increment witness record `y_lin = (0, …, 0, sStar)`
  let yLin : Fin (K + 1) → Fin r → Bool := fun t => if t = Fin.last K then sStar else fun _ => false
  obtain ⟨hu, he, hℓ_ne, hlim_all⟩ :=
    linearPairs_end_masses C P hK hm1 hpair hc_nn _he₀ hL'_ker hL'_not hpair_coset
      hp_pos hp_zero hq_nn hq_zero
  let ℓ_single := C.classOf _ hu
  let ℓ_pair := C.classOf _ he
  change ℓ_pair ≠ ℓ_single at hℓ_ne
  -- 1. Uniform order-`p` Bayes-risk upper bound `R_h* ≤ B_lin * p` via the trivial all-zero decoder
  --    (which succeeds whenever NO renewal qubit faults AND NO background pair fires in any round!)
  have hbayes_ub : ∀ {p' v' q' : ℝ}, 0 ≤ p' → ((K : ℝ) + 1) * p' ≤ 1 → 0 ≤ v' → v' ≤ 1 →
      0 ≤ q' → q' ≤ 1 → (∀ e ∈ edges, c e * p' ≤ 1) →
      bayesRisk (combinedJointMass C P K p' v' q' (linearPairsStepProb edges c p')) ≤ B_lin * p' := by
    intro p' v' q' hp'0 hp'K hv'0 hv'1 hq'0 hq'1 hcp1
    -- Deterministic decoder outputting the class of `∅` on `y (last K) = 0` (and `zeroClass` elsewhere)
    let f0 : (Fin (K + 1) → Fin r → Bool) → C.LogicalClass := fun y =>
      if h : C.inKer (symmDiff ∅ (noisyRefCorr C P K y)) then C.classOf _ h else C.zeroClass
    refine le_trans (bayesRisk_le_risk _ (deterministicDecoder f0)) ?_
    have hstep_nn := linearPairsStepProb_nonneg hp'0 hc_nn hcp1
    have hstep_sum := sum_linearPairsStepProb_eq_one edges c p'
    -- Sum out `y`: risk of `f0` is at most `1 - P(Z = 0, ζ = 0)`!
    let Z0 : Fin n → Fin (K + 1) → Bool := fun _ _ => false
    let ζ0 : Fin (K + 1) → Finset (Fin n) := fun _ => ∅
    have htot0 : terminalErr (totalTraj Z0 ζ0) = ∅ := by
      ext x; simp [terminalErr, totalSymmDiff, roundSupp, totalTraj, Z0, ζ0]
    have hrisk_le : risk (combinedJointMass C P K p' v' q' (linearPairsStepProb edges c p'))
          (deterministicDecoder f0) ≤
        1 - multiWordProb p' (cssDeadTimeRet K v') Z0 * bgSeqProb (linearPairsStepProb edges c p') ζ0 := by
      -- Total mass over all `(Z, ζ)` is `1`; on `(Z0, ζ0)` the decoder `f0` ALWAYS succeeds!
      have htot_one :
          ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
            multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
              bgSeqProb (linearPairsStepProb edges c p') Zζ.2 = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, sum_bgSeqProb_eq_one hstep_sum, mul_one]
        unfold multiWordProb
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun _ _ => sum_wordProb p' (cssDeadTimeRet K v')
      have hsplit := Finset.add_sum_erase
        (s := (Finset.univ : Finset ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)))))
        (f := fun Zζ => multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c p') Zζ.2) (a := (Z0, ζ0)) (Finset.mem_univ _)
      have hle_erase : risk (combinedJointMass C P K p' v' q' (linearPairsStepProb edges c p'))
            (deterministicDecoder f0) ≤
          ∑ Zζ ∈ Finset.univ.erase (Z0, ζ0),
            multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
              bgSeqProb (linearPairsStepProb edges c p') Zζ.2 := by
        unfold risk combinedJointMass deterministicDecoder
        have hsum_er :
            (∑ Zζ ∈ Finset.univ.erase (Z0, ζ0),
              multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
                bgSeqProb (linearPairsStepProb edges c p') Zζ.2) =
            ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
              if Zζ ≠ (Z0, ζ0) then
                multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
                  bgSeqProb (linearPairsStepProb edges c p') Zζ.2 else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext Zζ; simp [Finset.mem_erase]
        rw [hsum_er]
        have hinner : ∀ y : Fin (K + 1) → Fin r → Bool,
            ∑ ℓ : C.LogicalClass,
              (∑ Zζ ∈ Finset.univ.filter (fun Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) =>
                  C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = y (Fin.last K) ∧
                  cssTrajClass C (noisyRefCorr C P K y) (totalTraj Zζ.1 Zζ.2) = some ℓ),
                multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
                  bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
                  noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y) *
              (1 - if ℓ = f0 y then (1 : ℝ) else 0) ≤
            ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
              if Zζ ≠ (Z0, ζ0) then
                multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
                  bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
                  noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y
              else 0 := by
          intro y
          simp_rw [Finset.sum_filter, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun Zζ _ => ?_
          have hw_nn : 0 ≤ multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
              bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
              noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y :=
            mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hp'0 hp'K hv'0 hv'1 Zζ.1)
              (Finset.prod_nonneg fun _ _ => hstep_nn _)) (noisyReadoutProb_nonneg hq'0 hq'1 _ _)
          by_cases hsyn : C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = y (Fin.last K)
          · cases hcls : cssTrajClass C (noisyRefCorr C P K y) (totalTraj Zζ.1 Zζ.2) with
            | none =>
              rw [Finset.sum_eq_zero fun ℓ _ => by simp]
              split_ifs <;> linarith only [hw_nn]
            | some ℓ₀ =>
              rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne => by simp [Ne.symm hne])
                (fun h => absurd (Finset.mem_univ ℓ₀) h)]
              rw [if_pos ⟨hsyn, rfl⟩]
              by_cases hne0 : Zζ ≠ (Z0, ζ0)
              · rw [if_pos hne0]; split_ifs <;> linarith only [hw_nn]
              · rw [if_neg hne0]
                have heq0 : Zζ = (Z0, ζ0) := not_not.mp hne0
                subst heq0
                have hker0 : C.inKer (symmDiff ∅ (noisyRefCorr C P K y)) := by
                  rw [← htot0]; exact noisyRefCorr_syndrome_compat C P hsyn
                have hcls0 : cssTrajClass C (noisyRefCorr C P K y) (totalTraj Z0 ζ0) = some (f0 y) := by
                  unfold cssTrajClass; dsimp only [f0]; rw [htot0, dif_pos hker0, dif_pos hker0]
                have hℓf : ℓ₀ = f0 y := Option.some.inj (hcls.symm.trans hcls0)
                simp [hℓf]
          · rw [Finset.sum_eq_zero fun ℓ _ => by simp [hsyn]]
            split_ifs <;> linarith only [hw_nn]
        calc _ ≤ ∑ y : Fin (K + 1) → Fin r → Bool,
                ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
                  if Zζ ≠ (Z0, ζ0) then
                    multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
                      bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
                      noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y
                  else 0 := Finset.sum_le_sum fun y _ => hinner y
          _ = ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
                ∑ y : Fin (K + 1) → Fin r → Bool,
                  if Zζ ≠ (Z0, ζ0) then
                    multiWordProb p' (cssDeadTimeRet K v') Zζ.1 *
                      bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
                      noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y
                  else 0 := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun Zζ _ => ?_
              by_cases hne0 : Zζ ≠ (Z0, ζ0)
              · simp only [if_pos hne0, ← Finset.mul_sum, sum_noisyReadoutProb_eq_one, mul_one]
              · simp only [if_neg hne0, Finset.sum_const_zero]
      dsimp only at hsplit
      linarith only [hle_erase, hsplit, htot_one]
    -- Bernoulli lower bound on `P(Z0) * P(ζ0)`:
    have hbern_prod : ∀ {ι : Type} (s : Finset ι) (x : ι → ℝ),
        (∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) → 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
      intro ι s x hx
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        rw [Finset.sum_insert his, Finset.prod_insert his]
        have hi := hx i (Finset.mem_insert_self i s)
        have ih' := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
        have hsum_nn : 0 ≤ ∑ j ∈ s, x j := Finset.sum_nonneg fun j hj => (hx j (Finset.mem_insert_of_mem hj)).1
        nlinarith [mul_nonneg hi.1 hsum_nn]
    have hZ0_lb : 1 - (n : ℝ) * (((K : ℝ) + 1) * p') ≤ multiWordProb p' (cssDeadTimeRet K v') Z0 := by
      unfold multiWordProb
      have hw0 : ∀ i : Fin n, wordProb p' (cssDeadTimeRet K v') (Z0 i) = 1 - ((K : ℝ) + 1) * p' + p' * v' := by
        intro i
        have h := wordProb_deadTime_succ hK p' v' (cssDeadTimeRet_zero K v') (cssDeadTimeRet_K hK v') (Z0 i)
        have hws : wordSupport (Z0 i) = ∅ := by ext t; simp [wordSupport, Z0]
        rw [hws, if_pos rfl] at h; exact h
      simp_rw [hw0]
      have hge : ∏ _i : Fin n, (1 - ((K : ℝ) + 1) * p') ≤ ∏ _i : Fin n, (1 - ((K : ℝ) + 1) * p' + p' * v') :=
        Finset.prod_le_prod (fun _ _ => by linarith) (fun _ _ => by nlinarith)
      have hb := hbern_prod (Finset.univ : Finset (Fin n)) (fun _ => ((K : ℝ) + 1) * p')
        (fun _ _ => ⟨by positivity, hp'K⟩)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
      linarith
    have hζ0_step : 1 - (∑ e ∈ edges, c e) * p' ≤ linearPairsStepProb edges c p' ∅ := by
      unfold linearPairsStepProb
      have hmem : (∅ : Finset (Finset (Fin n))) ∈ edges.powerset.filter (fun F => totalSymmDiff F id = ∅) := by
        simp [totalSymmDiff_empty]
      have hle := Finset.single_le_sum
        (f := fun F => (∏ e ∈ F, c e * p') * (∏ e ∈ edges \ F, (1 - c e * p')))
        (fun F hF => by
          have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
          exact mul_nonneg (Finset.prod_nonneg fun e he => mul_nonneg (hc_nn e (hFsub he)) hp'0)
            (Finset.prod_nonneg fun e he => sub_nonneg.mpr (hcp1 e (Finset.mem_sdiff.mp he).1))) hmem
      simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty] at hle
      have hb := hbern_prod edges (fun e => c e * p') (fun e he => ⟨mul_nonneg (hc_nn e he) hp'0, hcp1 e he⟩)
      rw [← Finset.sum_mul] at hb
      linarith
    have hζ0_lb : 1 - ((K : ℝ) + 1) * ((∑ e ∈ edges, c e) * p') ≤
        bgSeqProb (linearPairsStepProb edges c p') ζ0 := by
      unfold bgSeqProb
      by_cases hsum1 : (∑ e ∈ edges, c e) * p' ≤ 1
      · have h1 : ∏ _t : Fin (K + 1), (1 - (∑ e ∈ edges, c e) * p') ≤
            ∏ t : Fin (K + 1), linearPairsStepProb edges c p' (ζ0 t) :=
          Finset.prod_le_prod (fun _ _ => by linarith only [hsum1]) (fun _ _ => hζ0_step)
        have hb := hbern_prod (Finset.univ : Finset (Fin (K + 1))) (fun _ => (∑ e ∈ edges, c e) * p')
          (fun _ _ => ⟨mul_nonneg (Finset.sum_nonneg hc_nn) hp'0, hsum1⟩)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one] at hb
        linarith only [h1, hb]
      · have hnn : 0 ≤ ∏ t : Fin (K + 1), linearPairsStepProb edges c p' (ζ0 t) :=
          Finset.prod_nonneg fun _ _ => hstep_nn _
        have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
        have hneg : 1 - ((K : ℝ) + 1) * ((∑ e ∈ edges, c e) * p') ≤ 0 := by nlinarith only [hsum1, hK1]
        linarith only [hnn, hneg]
    -- Combine `1 - x ≤ P(Z0)` and `1 - y ≤ P(ζ0)` into `1 - (x + y) ≤ P(Z0) * P(ζ0)`!
    have hZ0_nn : 0 ≤ multiWordProb p' (cssDeadTimeRet K v') Z0 :=
      multiWordProb_cssDeadTime_nonneg hK hp'0 hp'K hv'0 hv'1 Z0
    have hζ0_nn : 0 ≤ bgSeqProb (linearPairsStepProb edges c p') ζ0 :=
      Finset.prod_nonneg fun _ _ => hstep_nn _
    set x := (n : ℝ) * (((K : ℝ) + 1) * p')
    set y := ((K : ℝ) + 1) * ((∑ e ∈ edges, c e) * p')
    have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have hy_nn : 0 ≤ y := mul_nonneg (by positivity) (mul_nonneg (Finset.sum_nonneg hc_nn) hp'0)
    have hprod_lb : 1 - (x + y) ≤ multiWordProb p' (cssDeadTimeRet K v') Z0 *
        bgSeqProb (linearPairsStepProb edges c p') ζ0 := by
      by_cases hx1 : x ≤ 1
      · by_cases hy1 : y ≤ 1
        · have h1 := mul_le_mul hZ0_lb hζ0_lb (sub_nonneg.mpr hy1) hZ0_nn
          nlinarith only [h1, mul_nonneg hx_nn hy_nn]
        · have : 1 - (x + y) ≤ 0 := by linarith only [hx_nn, hy1]
          linarith only [this, mul_nonneg hZ0_nn hζ0_nn]
      · have : 1 - (x + y) ≤ 0 := by linarith only [hy_nn, hx1]
        linarith only [this, mul_nonneg hZ0_nn hζ0_nn]
    have hxy_eq : x + y = B_lin * p' := by dsimp only [x, y, B_lin]; ring
    linarith only [hrisk_le, hprod_lb, hxy_eq]
  -- 3. Combine uniform limits + `hbayes_ub` + `minimax_single_record_two_law`!
  have hcont : ContinuousAt (fun x : ℝ × ℝ => x.1 * x.2 / ((x.1 + x.2) * B_lin)) (a, b) := by
    refine ContinuousAt.div (continuousAt_fst.mul continuousAt_snd)
      ((continuousAt_fst.add continuousAt_snd).mul continuousAt_const) ?_
    exact ne_of_gt (mul_pos (add_pos ha_pos hb_pos) hB_pos)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hcont (ε / 2) (by positivity)
  have hM1mvB_pos : 0 < (M_single : ℝ) * (1 - vB) :=
    mul_pos (by exact_mod_cast hM_pos) (sub_pos.mpr hvB1)
  let η : ℝ := min (δ0 / 4) (min (a / 4) (min (b / 4) ((M_single : ℝ) * (1 - vB) / 4)))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hall_ev : ∀ᶠ j in atTop, ∀ ℓ : C.LogicalClass, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |combinedJointMass C P K (p j) v (q j) (linearPairsStepProb edges c (p j)) yLin ℓ / p j -
        (if ℓ = ℓ_single then (M_single : ℝ) * (1 - v)
         else if ℓ = ℓ_pair then C_pair else 0)| < η / 2 := by
    rw [Filter.eventually_all]
    intro ℓ; exact hlim_all ℓ (η / 2) (by positivity)
  have hA_M : ∀ᶠ j in atTop, (M_single : ℝ) * p j < η / 4 := by
    have ht : Tendsto (fun j => (M_single : ℝ) * p j) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (M_single : ℝ))).mul hp_zero
    exact (tendsto_order.mp ht).2 (η / 4) (by positivity)
  have hsm_all : ∀ᶠ j in atTop, ((K : ℝ) + 1) * p j ≤ 1 ∧ p j < 1 ∧
      (∀ e ∈ edges, c e * p j < 1) ∧ q j < 1 := by
    have h1 : ∀ᶠ j in atTop, p j < 1 / ((K : ℝ) + 1) := (tendsto_order.mp hp_zero).2 _ (by positivity)
    have h2 : ∀ᶠ j in atTop, p j < 1 / (1 + ∑ e ∈ edges, c e) :=
      (tendsto_order.mp hp_zero).2 _ (by have := Finset.sum_nonneg hc_nn; positivity)
    have h3 : ∀ᶠ j in atTop, q j < 1 := (tendsto_order.mp hq_zero).2 1 (by norm_num)
    filter_upwards [hp_pos, h1, h2, h3] with j hpj hj1 hj2 hj3
    have hK1 : (1 : ℝ) < (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 < K + 1)
    have h1' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hj1
    have h2' := (lt_div_iff₀ (by have := Finset.sum_nonneg hc_nn; positivity :
      (0 : ℝ) < 1 + ∑ e ∈ edges, c e)).mp hj2
    refine ⟨by linarith only [h1'], by nlinarith only [hpj, h1', hK1], ?_, hj3⟩
    intro e he
    have hce : c e ≤ ∑ e' ∈ edges, c e' := Finset.single_le_sum hc_nn he
    have : c e * p j ≤ (1 + ∑ e' ∈ edges, c e') * p j :=
      mul_le_mul_of_nonneg_right (by linarith only [hce]) (le_of_lt hpj)
    linarith only [this, h2']
  have hC_pos : 0 < C_pair := by
    have : 0 ≤ (M_single : ℝ) * (1 - vB) := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hvB1])
    linarith only [this, hC_lo]
  filter_upwards [hp_pos, hq_nn, hsm_all, hall_ev, hA_M]
    with j hpj hqj0 ⟨hpjK, hpj1, hcpj, hqj1⟩ hlim hAM
  have hcpj_le : ∀ e ∈ edges, c e * p j ≤ 1 := fun e he => le_of_lt (hcpj e he)
  have hη_le_a4 : η ≤ a / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_le_b4 : η ≤ b / 4 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη_le_M4 : η ≤ (M_single : ℝ) * (1 - vB) / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hη_le_d4 : η ≤ δ0 / 4 := min_le_left _ _
  -- Positive Bayes risk on BOTH laws directly from `hlim` on `yLin`!
  have hRA_pos : 0 < bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) := by
    have h0 := hlim ℓ_single (p j) ⟨le_of_lt hpj, le_of_lt hpj1⟩
    simp only [↓reduceIte] at h0
    have h1 := hlim ℓ_pair (p j) ⟨le_of_lt hpj, le_of_lt hpj1⟩
    simp only [if_neg hℓ_ne, ↓reduceIte] at h1
    have hw0_pos : 0 < combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)) yLin ℓ_single := by
      have hlo := (abs_lt.mp h0).1
      have hgt : 0 < (M_single : ℝ) * (1 - p j) - η / 2 := by
        have : (M_single : ℝ) * (1 - p j) = (M_single : ℝ) - (M_single : ℝ) * p j := by ring
        linarith only [this, hAM, hη_le_a4, ha_pos, hC_pos]
      exact (div_pos_iff_of_pos_right hpj).mp (by linarith only [hlo, hgt])
    have hw1_pos : 0 < combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)) yLin ℓ_pair := by
      have hlo := (abs_lt.mp h1).1
      have hgt : 0 < C_pair - η / 2 := by
        have hM_nn : 0 ≤ (M_single : ℝ) * (1 - vB) := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hvB1])
        linarith only [hη_le_b4, hb_pos, hM_nn]
      exact (div_pos_iff_of_pos_right hpj).mp (by linarith only [hlo, hgt])
    exact bayesRisk_pos_of_two_pos_classes
      (combinedJointMass_nonneg C P hK (le_of_lt hpj) hpjK (le_of_lt hpj) (le_of_lt hpj1)
        hqj0 (le_of_lt hqj1) (linearPairsStepProb_nonneg (le_of_lt hpj) hc_nn hcpj_le))
      hℓ_ne.symm hw0_pos hw1_pos
  have hRB_pos : 0 < bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) := by
    have h0 := hlim ℓ_single vB ⟨le_of_lt hvB0, le_of_lt hvB1⟩
    simp only [↓reduceIte] at h0
    have h1 := hlim ℓ_pair vB ⟨le_of_lt hvB0, le_of_lt hvB1⟩
    simp only [if_neg hℓ_ne, ↓reduceIte] at h1
    have hw0_pos : 0 < combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)) yLin ℓ_single := by
      have hlo := (abs_lt.mp h0).1
      have hgt : 0 < (M_single : ℝ) * (1 - vB) - η / 2 := by linarith only [hM1mvB_pos, hη_le_M4]
      exact (div_pos_iff_of_pos_right hpj).mp (by linarith only [hlo, hgt])
    exact bayesRisk_pos_of_two_pos_classes
      (combinedJointMass_nonneg C P hK (le_of_lt hpj) hpjK (le_of_lt hvB0) (le_of_lt hvB1)
        hqj0 (le_of_lt hqj1) (linearPairsStepProb_nonneg (le_of_lt hpj) hc_nn hcpj_le))
      hℓ_ne.symm hw0_pos (by
        have hlo := (abs_lt.mp h1).1
        have hM_nn : 0 ≤ (M_single : ℝ) * (1 - vB) := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hvB1])
        have hgt : 0 < C_pair - η / 2 := by linarith only [hη_le_b4, hb_pos, hM_nn]
        exact (div_pos_iff_of_pos_right hpj).mp (by linarith only [hlo, hgt]))
  -- Gaps on `yLin`
  let a' : ℝ := a - 2 * η
  let b' : ℝ := b - 2 * η
  have ha'_pos : 0 < a' := by dsimp only [a']; linarith only [ha_pos, hη_le_a4]
  have hb'_pos : 0 < b' := by dsimp only [b']; linarith only [hb_pos, hη_le_b4]
  have hA_gap : ∀ ℓ : C.LogicalClass, ℓ ≠ ℓ_single →
      a' * p j ≤
        maxClassMass (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) yLin -
        combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)) yLin ℓ := by
    intro ℓ hℓs
    have h0 := hlim ℓ_single (p j) ⟨le_of_lt hpj, le_of_lt hpj1⟩
    simp only [↓reduceIte] at h0
    have hℓ := hlim ℓ (p j) ⟨le_of_lt hpj, le_of_lt hpj1⟩
    have hle_max := le_maxClassMass
      (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) yLin ℓ_single
    have hsub_ge : a' ≤
        combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)) yLin ℓ_single / p j -
        combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)) yLin ℓ / p j := by
      have hM1 : (M_single : ℝ) * (1 - p j) = (M_single : ℝ) - (M_single : ℝ) * p j := by ring
      by_cases hℓp : ℓ = ℓ_pair
      · simp only [if_neg hℓs, if_pos hℓp] at hℓ
        have h01 := (abs_lt.mp h0).1; have hℓ2 := (abs_lt.mp hℓ).2
        dsimp only [a', a]; linarith only [h01, hℓ2, hM1, hAM, hη_pos]
      · simp only [if_neg hℓs, if_neg hℓp] at hℓ
        have h01 := (abs_lt.mp h0).1; have hℓ2 := (abs_lt.mp hℓ).2
        dsimp only [a', a]; linarith only [h01, hℓ2, hM1, hAM, hC_pos, hη_pos]
    rw [← sub_div, le_div_iff₀ hpj] at hsub_ge
    linarith only [hle_max, hsub_ge]
  have hB_gap :
      b' * p j ≤
        maxClassMass (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) yLin -
        combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)) yLin ℓ_single := by
    have h0 := hlim ℓ_single vB ⟨le_of_lt hvB0, le_of_lt hvB1⟩
    simp only [↓reduceIte] at h0
    have h1 := hlim ℓ_pair vB ⟨le_of_lt hvB0, le_of_lt hvB1⟩
    simp only [if_neg hℓ_ne, ↓reduceIte] at h1
    have hle_max := le_maxClassMass
      (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) yLin ℓ_pair
    have hsub_ge : b' ≤
        combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)) yLin ℓ_pair / p j -
        combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)) yLin ℓ_single / p j := by
      have h02 := (abs_lt.mp h0).2; have h11 := (abs_lt.mp h1).1
      dsimp only [b', b]; linarith only [h02, h11, hη_pos]
    rw [← sub_div, le_div_iff₀ hpj] at hsub_ge
    linarith only [hle_max, hsub_ge]
  have hRA_ub := hbayes_ub (le_of_lt hpj) hpjK (le_of_lt hpj) (le_of_lt hpj1) hqj0 (le_of_lt hqj1) hcpj_le
  have hRB_ub := hbayes_ub (le_of_lt hpj) hpjK (le_of_lt hvB0) (le_of_lt hvB1) hqj0 (le_of_lt hqj1) hcpj_le
  refine ⟨hRA_pos, hRB_pos, ?_⟩
  intro δ
  have hxy : (fun _ : Fin (K+1) => sStar) ≠ yLin := by
    intro heq
    have h0 := congrFun heq 0
    have hne : (0 : Fin (K+1)) ≠ Fin.last K := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [yLin, if_neg hne] at h0
    exact C.no_weight_one_ker ((C.inKer_iff_syndrome_zero _).mpr h0) (Finset.card_singleton u₃)
  have habs := Methods.Reversal.twice
    (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)))
    (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))
    (fun _ => sStar) yLin hxy
    (funext fun ℓ => Methods.Reversal.class_masses C P hK _ _ _ _ sStar ℓ)
    (funext fun ℓ => Methods.Reversal.class_masses C P hK _ _ _ _ sStar ℓ)
    ℓ_single (mul_pos ha'_pos hpj) (mul_pos hb'_pos hpj) hA_gap hB_gap δ
  have hden_pos : 0 < B_lin * p j := mul_pos hB_pos hpj
  have hrat_eq : 2 * (a' * b' / ((a' + b') * B_lin)) =
      (2 * ((a' * p j) * (b' * p j) / (a' * p j + b' * p j))) / (B_lin * p j) := by
    field_simp [ne_of_gt hpj, ne_of_gt hB_pos, ne_of_gt (add_pos ha'_pos hb'_pos)]
  have hmax_div :
      max (risk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) δ -
            bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))))
          (risk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) δ -
            bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))) /
        (B_lin * p j) ≤
      max ((risk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) δ -
            bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)))) /
            bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))))
          ((risk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) δ -
            bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))) /
            bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))) := by
    rw [div_le_iff₀ hden_pos, max_le_iff]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hden_pos))
      rw [div_mul_eq_mul_div, le_div_iff₀ hRA_pos]
      exact mul_le_mul_of_nonneg_left hRA_ub (sub_nonneg.mpr (bayesRisk_le_risk _ δ))
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hden_pos))
      rw [div_mul_eq_mul_div, le_div_iff₀ hRB_pos]
      exact mul_le_mul_of_nonneg_left hRB_ub (sub_nonneg.mpr (bayesRisk_le_risk _ δ))
  have hdiv_ge := le_trans (hrat_eq ▸ div_le_div_of_nonneg_right habs (le_of_lt hden_pos)) hmax_div
  have hdist : dist (a', b') (a, b) < δ0 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |a' - a| = 2 * η := by
      dsimp only [a']; rw [show a - 2 * η - a = -(2 * η) by ring, abs_neg, abs_of_pos (by positivity)]
    have h2 : |b' - b| = 2 * η := by
      dsimp only [b']; rw [show b - 2 * η - b = -(2 * η) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [h1, h2, max_self]; linarith only [hη_le_d4, hδ0_pos]
  have hclose := Real.dist_eq _ _ ▸ hδ0 hdist
  linarith only [(abs_lt.mp hclose).1, hdiv_ge]

/-- The original one-record lower bound, as stated in Proposition S1(iii). -/
theorem prop_S4_distance_reducing_order_p_counterexample {K : ℕ} (hK : 2 ≤ K)
    (hm1 : C.halfDist = 1)
    {edges : Finset (Finset (Fin n))} (hpair : ∀ e ∈ edges, e.card = 2)
    {c : Finset (Fin n) → ℝ} (hc_nn : ∀ e ∈ edges, 0 ≤ c e)
    {u₃ : Fin n} {e₀ : Finset (Fin n)} (_he₀ : e₀ ∈ edges)
    (hL'_ker : C.inKer (symmDiff e₀ {u₃})) (hL'_not : symmDiff e₀ {u₃} ∉ C.stabX)
    -- Every pair `e ∈ edges` matching `H_Z {u₃}` lies in the SAME logical coset `ℓ(L')`
    (hpair_coset : ∀ e ∈ edges, C.syndrome e = C.syndrome {u₃} →
      symmDiff e e₀ ∈ C.stabX)
    {vB : ℝ} (hvB0 : 0 < vB) (hvB1 : vB < 1) :
    let sStar : Fin r → Bool := C.syndrome {u₃}
    let M_single : ℕ := (Finset.univ.filter fun u : Fin n => C.syndrome {u} = sStar).card
    let C_pair : ℝ := ∑ e ∈ edges.filter (fun e => C.syndrome e = sStar), c e
    let B_lin : ℝ := ((K : ℝ) + 1) * ((n : ℝ) + ∑ e ∈ edges, c e)
    (M_single : ℝ) * (1 - vB) < C_pair → C_pair < (M_single : ℝ) →
    let a : ℝ := (M_single : ℝ) - C_pair
    let b : ℝ := C_pair - (M_single : ℝ) * (1 - vB)
    0 < a ∧ 0 < b ∧ 0 < B_lin ∧ 0 < a * b / ((a + b) * B_lin) ∧
    ∀ {p q : ℕ → ℝ},
      (∀ᶠ j in atTop, 0 < p j) → Tendsto p atTop (𝓝 0) →
      (∀ᶠ j in atTop, 0 ≤ q j) → Tendsto q atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ j in atTop,
        0 < bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) ∧
        0 < bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) ∧
        ∀ δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass,
          a * b / ((a + b) * B_lin) - ε ≤
            max ((risk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) δ -
                  bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)))) /
                  bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))))
                ((risk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) δ -
                  bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))) /
                  bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))) := by
  classical
  intro s M D B hlo hhi
  obtain ⟨ha,hb,hB,hr,hl⟩ := linearPairs_two_record_bound C P hK hm1 hpair hc_nn
    _he₀ hL'_ker hL'_not hpair_coset hvB0 hvB1 hlo hhi
  refine ⟨ha,hb,hB,hr,?_⟩
  intro p q hpos hp hnn hq ε he
  filter_upwards [hl hpos hp hnn hq ε he] with j hj
  refine ⟨hj.1,hj.2.1,fun δ => ?_⟩
  exact le_trans (by linarith only [hr]) (hj.2.2 δ)

/-! ### 2. Proposition S4(i) — Distance-preserving linear pairs (`d_eff = 3`): full combined survival -/

/-- Generalized cost-1 minimum-weight terminal correction for `d_eff = 3` codes: returns any
elementary cost-`≤ 1` event (`∅`, `{u}`, or `e ∈ edges`) matching terminal syndrome `s`. -/
noncomputable def genCost1Corr (edges : Finset (Finset (Fin n))) (s : Fin r → Bool) : Finset (Fin n) := by
  classical
  exact if h : ∃ e : Finset (Fin n), (e = ∅ ∨ e.card = 1 ∨ e ∈ edges) ∧ C.syndrome e = s
    then h.choose else ∅

/-- Generalized cost-1 terminal decoder induced by `genCost1Corr`. -/
noncomputable def genCost1DecoderFun (K : ℕ) (edges : Finset (Finset (Fin n)))
    (y : Fin (K + 1) → Fin r → Bool) : C.LogicalClass := by
  classical
  exact if h : C.inKer (symmDiff (genCost1Corr C edges (y (Fin.last K))) (noisyRefCorr C P K y))
    then C.classOf _ h else C.zeroClass

private lemma genCost1DecoderFun_correct {K : ℕ} {edges : Finset (Finset (Fin n))}
    (hdeff : hasEffectiveDist3 C edges) {Z : Fin n → Fin (K + 1) → Bool}
    {y : Fin (K + 1) → Fin r → Bool}
    (hsyn : C.syndrome (terminalErr Z) = y (Fin.last K))
    (hcost1 : terminalErr Z = ∅ ∨ (terminalErr Z).card = 1 ∨ terminalErr Z ∈ edges) :
    cssTrajClass C (noisyRefCorr C P K y) Z = some (genCost1DecoderFun C P K edges y) := by
  classical
  have hex : ∃ e : Finset (Fin n), (e = ∅ ∨ e.card = 1 ∨ e ∈ edges) ∧ C.syndrome e = y (Fin.last K) :=
    ⟨terminalErr Z, hcost1, hsyn⟩
  have hhat : (genCost1Corr C edges (y (Fin.last K)) = ∅ ∨
      (genCost1Corr C edges (y (Fin.last K))).card = 1 ∨
      genCost1Corr C edges (y (Fin.last K)) ∈ edges) ∧
      C.syndrome (genCost1Corr C edges (y (Fin.last K))) = y (Fin.last K) := by
    unfold genCost1Corr; rw [dif_pos hex]; exact hex.choose_spec
  have hkerZ := noisyRefCorr_syndrome_compat C P hsyn
  have hkerHat := noisyRefCorr_syndrome_compat C P hhat.2
  have hdiff_ker : C.inKer (symmDiff (terminalErr Z) (genCost1Corr C edges (y (Fin.last K)))) :=
    (C.syndrome_eq_iff_symmDiff_inKer _ _).mp (hsyn.trans hhat.2.symm)
  have hdiff_stab : symmDiff (terminalErr Z) (genCost1Corr C edges (y (Fin.last K))) ∈ C.stabX := by
    by_contra hnot
    exact hdeff _ hdiff_ker hnot _ _ hcost1 hhat.1 rfl
  unfold cssTrajClass genCost1DecoderFun
  rw [dif_pos hkerZ, dif_pos hkerHat]
  congr 1
  rw [C.classOf_eq_iff, symmDiff_cancel_right_both]
  exact hdiff_stab

/-- Helper: general upper bound `linearPairsStepProb edges c p s ≤ C_bg * p^k` whenever every
generating subset `F ⊆ edges` has `k ≤ F.card`. -/
private lemma linearPairsStepProb_le_pow {edges : Finset (Finset (Fin n))} {c : Finset (Fin n) → ℝ}
    (hc_nn : ∀ e ∈ edges, 0 ≤ c e) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hcp1 : ∀ e ∈ edges, c e * p ≤ 1) (s : Finset (Fin n)) (k : ℕ)
    (hk : ∀ F ∈ edges.powerset, totalSymmDiff F id = s → k ≤ F.card) :
    linearPairsStepProb edges c p s ≤ (∑ F ∈ edges.powerset, ∏ e ∈ F, c e) * p ^ k := by
  unfold linearPairsStepProb
  calc ∑ F ∈ edges.powerset.filter (fun F => totalSymmDiff F id = s),
        (∏ e ∈ F, c e * p) * (∏ e ∈ edges \ F, (1 - c e * p))
      ≤ ∑ F ∈ edges.powerset.filter (fun F => totalSymmDiff F id = s),
          (∏ e ∈ F, c e) * p ^ k := by
        refine Finset.sum_le_sum fun F hF => ?_
        have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
        have hFk := hk F (Finset.mem_filter.mp hF).1 (Finset.mem_filter.mp hF).2
        have hprod1 : (∏ e ∈ F, c e * p) = (∏ e ∈ F, c e) * p ^ F.card := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
        have hprod2 : ∏ e ∈ edges \ F, (1 - c e * p) ≤ 1 :=
          Finset.prod_le_one (fun e he => sub_nonneg.mpr (hcp1 e (Finset.mem_sdiff.mp he).1))
            (fun e he => by linarith only [mul_nonneg (hc_nn e (Finset.mem_sdiff.mp he).1) hp0])
        have hcnn : 0 ≤ ∏ e ∈ F, c e := Finset.prod_nonneg fun e he => hc_nn e (hFsub he)
        rw [hprod1]
        exact le_trans (mul_le_of_le_one_right (mul_nonneg hcnn (pow_nonneg hp0 _)) hprod2)
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1 hFk) hcnn)
    _ ≤ ∑ F ∈ edges.powerset, (∏ e ∈ F, c e) * p ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun F hF _ =>
          mul_nonneg (Finset.prod_nonneg fun e he => hc_nn e (Finset.mem_powerset.mp hF he)) (pow_nonneg hp0 _)
    _ = (∑ F ∈ edges.powerset, ∏ e ∈ F, c e) * p ^ k := by rw [← Finset.sum_mul]

private lemma linearPairsStepProb_le_one {edges : Finset (Finset (Fin n))} {c : Finset (Fin n) → ℝ}
    (hc_nn : ∀ e ∈ edges, 0 ≤ c e) {p : ℝ} (hp0 : 0 ≤ p) (hcp1 : ∀ e ∈ edges, c e * p ≤ 1)
    (s : Finset (Fin n)) : linearPairsStepProb edges c p s ≤ 1 := by
  rw [← sum_linearPairsStepProb_eq_one edges c p]
  exact Finset.single_le_sum (fun s' _ => linearPairsStepProb_nonneg hp0 hc_nn hcp1 s') (Finset.mem_univ s)

/-- Helper: `bgSeqProb (linearPairsStepProb edges c p) ζ ≤ C_bg^{K+1} * p^(bgCnt + extra)`,
where `extra = 1` if some `t` has `ζ t ≠ ∅` and `ζ t ∉ edges`. -/
private lemma linearPairs_bgSeqProb_le {K : ℕ} {edges : Finset (Finset (Fin n))}
    {c : Finset (Fin n) → ℝ} (hc_nn : ∀ e ∈ edges, 0 ≤ c e) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hcp1 : ∀ e ∈ edges, c e * p ≤ 1)
    (ζ : Fin (K + 1) → Finset (Fin n)) :
    let C_bg : ℝ := ∑ F ∈ edges.powerset, ∏ e ∈ F, c e
    let deg : Fin (K + 1) → ℕ := fun t => if ζ t = ∅ then 0 else if ζ t ∈ edges then 1 else 2
    bgSeqProb (linearPairsStepProb edges c p) ζ ≤ C_bg ^ (K + 1) * p ^ (∑ t : Fin (K + 1), deg t) := by
  dsimp only
  set C_bg : ℝ := ∑ F ∈ edges.powerset, ∏ e ∈ F, c e
  have hC1 : 1 ≤ C_bg := by
    have hpt : (∏ e ∈ (∅ : Finset (Finset (Fin n))), c e) = 1 := by simp
    rw [← hpt]
    exact Finset.single_le_sum (f := fun F => ∏ e ∈ F, c e)
      (fun F hF => Finset.prod_nonneg fun e he => hc_nn e (Finset.mem_powerset.mp hF he))
      (Finset.empty_mem_powerset edges)
  have hpt : ∀ t : Fin (K + 1), linearPairsStepProb edges c p (ζ t) ≤
      C_bg * p ^ (if ζ t = ∅ then 0 else if ζ t ∈ edges then 1 else 2) := by
    intro t
    by_cases h0 : ζ t = ∅
    · simp only [if_pos h0, pow_zero, mul_one]
      exact le_trans (linearPairsStepProb_le_one hc_nn hp0 hcp1 _) hC1
    · by_cases he : ζ t ∈ edges
      · simp only [if_neg h0, if_pos he]
        exact linearPairsStepProb_le_pow hc_nn hp0 hp1 hcp1 (ζ t) 1 fun F _ hF => by
          by_contra hc0; have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hF0, totalSymmDiff_empty] at hF; exact h0 hF.symm
      · simp only [if_neg h0, if_neg he]
        exact linearPairsStepProb_le_pow hc_nn hp0 hp1 hcp1 (ζ t) 2 fun F hF hFs => by
          by_contra hlt
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : F.card ≤ 1) with h0' | h1'
          · have hF0 : F = ∅ := Finset.card_eq_zero.mp h0'
            rw [hF0, totalSymmDiff_empty] at hFs; exact h0 hFs.symm
          · rcases Finset.card_eq_one.mp h1' with ⟨e', rfl⟩
            rw [totalSymmDiff_singleton] at hFs
            exact he (hFs ▸ Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hF))
  unfold bgSeqProb
  calc ∏ t : Fin (K + 1), linearPairsStepProb edges c p (ζ t)
      ≤ ∏ t : Fin (K + 1), (C_bg * p ^ (if ζ t = ∅ then 0 else if ζ t ∈ edges then 1 else 2)) :=
        Finset.prod_le_prod (fun t _ => linearPairsStepProb_nonneg hp0 hc_nn hcp1 _) (fun t _ => hpt t)
    _ = C_bg ^ (K + 1) * p ^ (∑ t : Fin (K + 1), if ζ t = ∅ then 0 else if ζ t ∈ edges then 1 else 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum]

/-- Same terminal decision argument for either exponent. With no allowed
pairs it corrects the zero-cost event, which suffices for a linear bound. -/
private theorem linearPairs_terminal_bound {K : ℕ} (hK : 2 ≤ K)
    {edges allowed : Finset (Finset (Fin n))} (hdeff : hasEffectiveDist3 C allowed)
    {k : ℕ} (hk : k = 1 ∨ (k = 2 ∧ allowed = edges))
    {c : Finset (Fin n) → ℝ} (hc_nn : ∀ e ∈ edges, 0 ≤ c e)
    {p v q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpK : ((K : ℝ) + 1) * p ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hcp1 : ∀ e ∈ edges, c e * p ≤ 1) :
    let C_bg : ℝ := ∑ F ∈ edges.powerset, ∏ e ∈ F, c e
    let B_eff : ℝ := (Fintype.card ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) : ℝ) *
      C_bg ^ (K + 1)
    bayesRisk (combinedJointMass C P K p v q (linearPairsStepProb edges c p)) ≤ B_eff * p ^ k := by
  dsimp only
  set C_bg : ℝ := ∑ F ∈ edges.powerset, ∏ e ∈ F, c e
  have hC1 : 1 ≤ C_bg := by
    have hpt : (∏ e ∈ (∅ : Finset (Finset (Fin n))), c e) = 1 := by simp
    rw [← hpt]
    exact Finset.single_le_sum (f := fun F => ∏ e ∈ F, c e)
      (fun F hF => Finset.prod_nonneg fun e he => hc_nn e (Finset.mem_powerset.mp hF he))
      (Finset.empty_mem_powerset edges)
  have hC_pos : 0 < C_bg := lt_of_lt_of_le zero_lt_one hC1
  let δGen := deterministicDecoder (genCost1DecoderFun C P K allowed)
  refine le_trans (bayesRisk_le_risk _ δGen) ?_
  have hstep_nn := linearPairsStepProb_nonneg hp0 hc_nn hcp1
  let bad : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) → Prop := fun Zζ =>
    ¬(terminalErr (totalTraj Zζ.1 Zζ.2) = ∅ ∨ (terminalErr (totalTraj Zζ.1 Zζ.2)).card = 1 ∨
      terminalErr (totalTraj Zζ.1 Zζ.2) ∈ allowed)
  -- Sum out `y` via `Finset.sum_filter`
  have hrisk_le : risk (combinedJointMass C P K p v q (linearPairsStepProb edges c p)) δGen ≤
      ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
        if bad Zζ then multiWordProb p (cssDeadTimeRet K v) Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c p) Zζ.2 else 0 := by
    unfold risk combinedJointMass δGen deterministicDecoder
    have hinner : ∀ y : Fin (K + 1) → Fin r → Bool,
        ∑ ℓ : C.LogicalClass,
          (∑ Zζ ∈ Finset.univ.filter (fun Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) =>
              C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = y (Fin.last K) ∧
              cssTrajClass C (noisyRefCorr C P K y) (totalTraj Zζ.1 Zζ.2) = some ℓ),
            multiWordProb p (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (linearPairsStepProb edges c p) Zζ.2 *
              noisyReadoutProb q (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y) *
          (1 - if ℓ = genCost1DecoderFun C P K allowed y then (1 : ℝ) else 0) ≤
        ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
          if bad Zζ then multiWordProb p (cssDeadTimeRet K v) Zζ.1 *
            bgSeqProb (linearPairsStepProb edges c p) Zζ.2 *
            noisyReadoutProb q (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y else 0 := by
      intro y
      simp_rw [Finset.sum_filter, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun Zζ _ => ?_
      have hw_nn : 0 ≤ multiWordProb p (cssDeadTimeRet K v) Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c p) Zζ.2 *
          noisyReadoutProb q (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y :=
        mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hp0 hpK hv0 hv1 Zζ.1)
          (Finset.prod_nonneg fun _ _ => hstep_nn _)) (noisyReadoutProb_nonneg hq0 hq1 _ _)
      by_cases hsyn : C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = y (Fin.last K)
      · cases hcls : cssTrajClass C (noisyRefCorr C P K y) (totalTraj Zζ.1 Zζ.2) with
        | none =>
          rw [Finset.sum_eq_zero fun ℓ _ => by simp]; split_ifs <;> linarith only [hw_nn]
        | some ℓ₀ =>
          rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ ℓ₀) h)]
          rw [if_pos ⟨hsyn, rfl⟩]
          by_cases hb : bad Zζ
          · rw [if_pos hb]; split_ifs <;> linarith only [hw_nn]
          · rw [if_neg hb]
            have hc1 : terminalErr (totalTraj Zζ.1 Zζ.2) = ∅ ∨
                (terminalErr (totalTraj Zζ.1 Zζ.2)).card = 1 ∨
                terminalErr (totalTraj Zζ.1 Zζ.2) ∈ allowed := by
              dsimp only [bad] at hb; push Not at hb; exact hb
            have heq := Option.some.inj (hcls.symm.trans (genCost1DecoderFun_correct C P hdeff hsyn hc1))
            simp [heq]
      · rw [Finset.sum_eq_zero fun ℓ _ => by simp [hsyn]]; split_ifs <;> linarith only [hw_nn]
    calc _ ≤ ∑ y : Fin (K + 1) → Fin r → Bool,
            ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
              if bad Zζ then multiWordProb p (cssDeadTimeRet K v) Zζ.1 *
                bgSeqProb (linearPairsStepProb edges c p) Zζ.2 *
                noisyReadoutProb q (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y else 0 :=
          Finset.sum_le_sum fun y _ => hinner y
      _ = ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
            ∑ y : Fin (K + 1) → Fin r → Bool,
              if bad Zζ then multiWordProb p (cssDeadTimeRet K v) Zζ.1 *
                bgSeqProb (linearPairsStepProb edges c p) Zζ.2 *
                noisyReadoutProb q (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun Zζ _ => ?_
          by_cases hb : bad Zζ
          · simp only [if_pos hb, ← Finset.mul_sum, sum_noisyReadoutProb_eq_one, mul_one]
          · simp only [if_neg hb, Finset.sum_const_zero]
  -- Every `Zζ` with `bad Zζ` and `isCSSDeadTimeTraj Zζ.1` has `trajWeight Zζ.1 + ∑ deg ≥ k`.
  refine le_trans hrisk_le ?_
  calc ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
        (if bad Zζ then multiWordProb p (cssDeadTimeRet K v) Zζ.1 *
          bgSeqProb (linearPairsStepProb edges c p) Zζ.2 else 0)
      ≤ ∑ _Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)), C_bg ^ (K + 1) * p ^ k := by
        refine Finset.sum_le_sum fun Zζ _ => ?_
        by_cases hb : bad Zζ
        · rw [if_pos hb]
          by_cases hadm : isCSSDeadTimeTraj Zζ.1
          · set degSum := ∑ t : Fin (K + 1), if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2
            have hge : k ≤ trajWeight Zζ.1 + degSum := by
              by_contra hlt
              by_cases hz : trajWeight Zζ.1 + degSum = 0
              · have hd0 : degSum = 0 := by omega
                have hζ0 : ∀ t, Zζ.2 t = ∅ := by
                  intro t; by_contra hne
                  have h1 : (if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2) ≤ degSum :=
                    Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                  rw [if_neg hne] at h1; split_ifs at h1 <;> omega
                have hcard := card_terminalErr_totalTraj_le hK hadm Zζ.2
                have hbg0 : bgWeight Zζ.2 = 0 := Finset.sum_eq_zero fun t _ => by simp [hζ0 t]
                have hemp : terminalErr (totalTraj Zζ.1 Zζ.2) = ∅ := Finset.card_eq_zero.mp (by omega)
                exact hb (Or.inl hemp)
              obtain ⟨rfl,hallowed⟩ := hk.resolve_left (by omega)
              subst allowed
              rcases (by omega : (trajWeight Zζ.1 = 1 ∧ degSum = 0) ∨
                (trajWeight Zζ.1 = 0 ∧ degSum = 1)) with ⟨hw1, hd0⟩ | ⟨hw0, hd1⟩
              · -- `trajWeight = 1, ζ = 0` ⇒ `|terminalErr| ≤ 1`, contradicts `bad Zζ`!
                have hζ0 : ∀ t, Zζ.2 t = ∅ := by
                  intro t; by_contra hne
                  have h1 : (if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2) ≤ degSum :=
                    Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                  rw [if_neg hne] at h1; split_ifs at h1 <;> omega
                have hcard := card_terminalErr_totalTraj_le hK hadm Zζ.2
                have hbg0 : bgWeight Zζ.2 = 0 := Finset.sum_eq_zero fun t _ => by simp [hζ0 t]
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (terminalErr (totalTraj Zζ.1 Zζ.2)).card ≤ 1)
                  with h0 | h1
                · exact hb (Or.inl (Finset.card_eq_zero.mp h0))
                · exact hb (Or.inr (Or.inl h1))
              · -- `trajWeight = 0, degSum = 1` ⇒ unique `t₀` with `ζ t₀ ∈ edges` ⇒ `terminalErr = ζ t₀ ∈ edges`!
                have hZr0 : ∀ t, roundSupp Zζ.1 t = ∅ := by
                  intro t
                  have hle : (roundSupp Zζ.1 t).card ≤ trajWeight Zζ.1 := by
                    unfold trajWeight
                    by_cases ht0 : t = 0
                    · subst ht0; exact le_trans (Finset.card_le_card Finset.subset_union_left) (Nat.le_add_right _ _)
                    · by_cases htL : t = Fin.last K
                      · subst htL; exact le_trans (Finset.card_le_card Finset.subset_union_right) (Nat.le_add_right _ _)
                      · exact le_trans (Finset.single_le_sum (f := fun τ => (roundSupp Zζ.1 τ).card)
                          (fun _ _ => Nat.zero_le _) (by simp [interiorRounds, ht0, htL])) (Nat.le_add_left _ _)
                  exact Finset.card_eq_zero.mp (by omega)
                have hex : ∃ t₀ : Fin (K + 1), Zζ.2 t₀ ∈ edges ∧ ∀ t ≠ t₀, Zζ.2 t = ∅ := by
                  have hne_ex : ∃ t₀ : Fin (K + 1), Zζ.2 t₀ ≠ ∅ := by
                    by_contra hall; push Not at hall
                    have : degSum = 0 := Finset.sum_eq_zero fun t _ => by simp [hall t]
                    omega
                  rcases hne_ex with ⟨t₀, ht₀⟩
                  have h1 : (if Zζ.2 t₀ = ∅ then 0 else if Zζ.2 t₀ ∈ edges then 1 else 2) ≤ degSum :=
                    Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t₀)
                  have ht₀_in : Zζ.2 t₀ ∈ edges := by
                    by_contra hnin; simp [ht₀, hnin] at h1; omega
                  refine ⟨t₀, ht₀_in, fun t hne => ?_⟩
                  by_contra htne
                  have h2 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin (K + 1))))
                    (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                    (Finset.mem_univ t₀)
                  have h3 : (if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2) ≤
                      ∑ τ ∈ Finset.univ.erase t₀, if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2 :=
                    Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩)
                  have h4 : 1 ≤ if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2 := by
                    split_ifs <;> omega
                  have h5 : (if Zζ.2 t₀ = ∅ then 0 else if Zζ.2 t₀ ∈ edges then 1 else 2) = 1 := by
                    simp [ht₀, ht₀_in]
                  dsimp only [degSum] at hd1; dsimp only at h2; omega
                rcases hex with ⟨t₀, ht₀_in, ht₀_uniq⟩
                have hte : terminalErr (totalTraj Zζ.1 Zζ.2) = Zζ.2 t₀ := by
                  ext i; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ,
                    true_and, roundSupp_totalTraj, hZr0, symmDiff_empty_left]
                  have hf : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ Zζ.2 t) =
                      if i ∈ Zζ.2 t₀ then {t₀} else ∅ := by
                    ext t; by_cases ht : t = t₀
                    · subst ht; by_cases hi : i ∈ Zζ.2 t <;> simp [hi]
                    · by_cases hi : i ∈ Zζ.2 t₀ <;> simp [ht, ht₀_uniq t ht, hi]
                  rw [hf]; by_cases hi : i ∈ Zζ.2 t₀ <;> simp [hi]
                exact hb (Or.inr (Or.inr (hte ▸ ht₀_in)))
            have hmw := multiWordProb_cssDeadTime_le_pow hK hp0 hpK hv0 hv1 Zζ.1
            have hbg := linearPairs_bgSeqProb_le hc_nn hp0 hp1 hcp1 Zζ.2
            have hbg_nn : 0 ≤ bgSeqProb (linearPairsStepProb edges c p) Zζ.2 :=
              Finset.prod_nonneg fun _ _ => hstep_nn _
            have h1 := mul_le_mul hmw hbg hbg_nn (pow_nonneg hp0 _)
            have h2 : p ^ trajWeight Zζ.1 * (C_bg ^ (K + 1) * p ^ degSum) =
                C_bg ^ (K + 1) * p ^ (trajWeight Zζ.1 + degSum) := by rw [pow_add]; ring
            rw [h2] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1 hge)
              (pow_nonneg (le_of_lt hC_pos) _))
          · rw [multiWordProb_cssDeadTime_eq_zero_of_not_adm hK p v hadm, zero_mul]; positivity
        · rw [if_neg hb]; positivity
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Uniform linear Bayes bound. The legitimate decoder ignores all pairs. -/
theorem linearPairs_bayesRisk_linear {K : ℕ} (hK : 2 ≤ K)
    {edges : Finset (Finset (Fin n))}
    {c : Finset (Fin n) → ℝ} (hc_nn : ∀ e ∈ edges, 0 ≤ c e)
    {p v q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpK : ((K : ℝ) + 1) * p ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hcp1 : ∀ e ∈ edges, c e * p ≤ 1) :
    let C_bg : ℝ := ∑ F ∈ edges.powerset, ∏ e ∈ F, c e
    let B_eff : ℝ := (Fintype.card ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) : ℝ) *
      C_bg ^ (K + 1)
    bayesRisk (combinedJointMass C P K p v q (linearPairsStepProb edges c p)) ≤ B_eff * p := by
  have he : hasEffectiveDist3 C ∅ := by
    intro x hx hn u v hu hv eq
    have hu' : u.card ≤ 1 := by simp at hu; rcases hu with rfl | h <;> simp [*]
    have hv' : v.card ≤ 1 := by simp at hv; rcases hv with rfl | h <;> simp [*]
    apply hn
    apply C.mem_stabX_of_inKer_of_card_lt hx
    rw [eq]
    have := C.halfDist_pos
    exact (card_symmDiff_le_add u v).trans_lt (by omega)
  simpa only [pow_one] using linearPairs_terminal_bound C P hK he (Or.inl rfl)
    hc_nn hp0 hp1 hpK hv0 hv1 hq0 hq1 hcp1

/-- Quadratic Bayes bound for a distance-preserving set of allowed pairs. -/
theorem prop_S4_d_eff3_bayesRisk_le {K : ℕ} (hK : 2 ≤ K)
    {edges : Finset (Finset (Fin n))} (hdeff : hasEffectiveDist3 C edges)
    {c : Finset (Fin n) → ℝ} (hc_nn : ∀ e ∈ edges, 0 ≤ c e)
    {p v q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpK : ((K : ℝ) + 1) * p ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hcp1 : ∀ e ∈ edges, c e * p ≤ 1) :
    let C_bg : ℝ := ∑ F ∈ edges.powerset, ∏ e ∈ F, c e
    let B_eff : ℝ := (Fintype.card ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) : ℝ) *
      C_bg ^ (K + 1)
    bayesRisk (combinedJointMass C P K p v q (linearPairsStepProb edges c p)) ≤ B_eff * p ^ 2 := by
  exact linearPairs_terminal_bound C P hK hdeff (Or.inr ⟨rfl,rfl⟩)
    hc_nn hp0 hp1 hpK hv0 hv1 hq0 hq1 hcp1

set_option maxHeartbeats 1200000 in
/-- Proposition S1(i). Finite estimate for nonempty net background histories.
No small-rate limit, recurrence comparison or subcriticality is assumed.
A round whose pair faults XOR to zero belongs to the empty step. -/
theorem linearPairs_net_remainder {K : ℕ} (hK : 2 ≤ K)
    (hm1 : C.halfDist = 1) (hEven : ∀ s ∈ C.stabX, s.card % 2 = 0)
    {edges : Finset (Finset (Fin n))} (hpair : ∀ e ∈ edges, e.card = 2)
    (hdeff : hasEffectiveDist3 C edges)
    {c : Finset (Fin n) → ℝ} (hc_nn : ∀ e ∈ edges, 0 ≤ c e)
    {p' v' q' : ℝ} (hp'0 : 0 < p') (hp'1 : p' ≤ 1) (hp'K : ((K : ℝ) + 1) * p' ≤ 1)
    (hv'0 : 0 ≤ v') (hv'1 : v' ≤ 1) (hq'0 : 0 ≤ q') (hq'1 : q' ≤ 1) (hcp1 : ∀ e ∈ edges, c e * p' ≤ 1)
    (ℓ : C.LogicalClass) :
    let yStar := noisyWitnessRecord C P K
    let C_bg : ℝ := ∑ F ∈ edges.powerset, ∏ e ∈ F, c e
    0 ≤ combinedJointMass C P K p' v' q' (linearPairsStepProb edges c p') yStar ℓ -
            (linearPairsStepProb edges c p' ∅) ^ (K + 1) * noisyJointMass C P K p' v' q' yStar ℓ ∧
      (combinedJointMass C P K p' v' q' (linearPairsStepProb edges c p') yStar ℓ -
            (linearPairsStepProb edges c p' ∅) ^ (K + 1) * noisyJointMass C P K p' v' q' yStar ℓ) / p' ^ 2 ≤
        (Fintype.card ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) : ℝ) *
          C_bg ^ (K + 1) * (p' + q') := by
  classical
  dsimp only
  set C_bg : ℝ := ∑ F ∈ edges.powerset, ∏ e ∈ F, c e
  have hC1 : 1 ≤ C_bg := by
    have hpt : (∏ e ∈ (∅ : Finset (Finset (Fin n))), c e) = 1 := by simp
    rw [← hpt]
    exact Finset.single_le_sum (f := fun F => ∏ e ∈ F, c e)
      (fun F hF => Finset.prod_nonneg fun e he => hc_nn e (Finset.mem_powerset.mp hF he))
      (Finset.empty_mem_powerset edges)
  have hC_pos : 0 < C_bg := lt_of_lt_of_le zero_lt_one hC1
  let yStar := noisyWitnessRecord C P K
  let ζ0 : Fin (K + 1) → Finset (Fin n) := fun _ => ∅
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  -- Extract singleton qubits `u1, u2, uR` for `P.S₁, P.S₂, P.R` (since `C.halfDist = 1`)
  obtain ⟨u1, hu1⟩ := Finset.card_eq_one.mp (by rw [P.card_S₁, hm1])
  obtain ⟨u2, hu2⟩ := Finset.card_eq_one.mp P.card_S₂
  obtain ⟨uR, huR⟩ := Finset.card_eq_one.mp (by rw [P.card_R, hm1])
  have hS1_ne0 : C.syndrome P.S₁ ≠ fun _ => false := fun hz =>
    C.no_weight_one_ker ((C.inKer_iff_syndrome_zero _).mpr hz) (by rw [P.card_S₁, hm1])
  have hR_ne0 : C.syndrome P.R ≠ fun _ => false := fun hz =>
    C.no_weight_one_ker ((C.inKer_iff_syndrome_zero _).mpr hz) (by rw [P.card_R, hm1])
  have hS1_ne_R : C.syndrome P.S₁ ≠ C.syndrome P.R := by
    intro h
    have hker : C.inKer (symmDiff P.S₁ P.R) := (C.syndrome_eq_iff_symmDiff_inKer _ _).mp h
    have hS2_eq : symmDiff C.minLogical (symmDiff P.S₁ P.R) = P.S₂ := by
      have hdj : Disjoint (P.S₁ ∪ P.R) P.S₂ := Finset.disjoint_union_left.mpr ⟨P.disj_12, P.disj_2R.symm⟩
      have hU : C.minLogical = (P.S₁ ∪ P.R) ∪ P.S₂ := by
        rw [← P.union_eq]; ext x; simp only [Finset.mem_union]; tauto
      rw [hU, ← symmDiff_eq_union_of_disjoint hdj, ← symmDiff_eq_union_of_disjoint P.disj_1R]
      rw [symmDiff_comm (symmDiff P.S₁ P.R) P.S₂, symmDiff_symmDiff_cancel_right]
    have hker2 : C.inKer P.S₂ := hS2_eq ▸ C.inKer_symmDiff C.minLogical_inKer hker
    exact C.no_weight_one_ker hker2 P.card_S₂
  have hstep_nn := linearPairsStepProb_nonneg (le_of_lt hp'0) hc_nn hcp1
  have htot0 : ∀ Z : Fin n → Fin (K + 1) → Bool, totalTraj Z ζ0 = Z := fun Z => by funext i t; simp [totalTraj, ζ0]
  have hbg0 : bgSeqProb (linearPairsStepProb edges c p') ζ0 = (linearPairsStepProb edges c p' ∅) ^ (K + 1) := by
    unfold bgSeqProb; simp [ζ0]
  -- Express the difference as a sum over `(Z, ζ)` with `ζ ≠ ζ0`!
  have hdiff_eq : combinedJointMass C P K p' v' q' (linearPairsStepProb edges c p') yStar ℓ -
        (linearPairsStepProb edges c p' ∅) ^ (K + 1) * noisyJointMass C P K p' v' q' yStar ℓ =
      ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
        if Zζ.2 ≠ ζ0 ∧ C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = C.syndrome P.R ∧
           cssTrajClass C (noisyRefCorr C P K yStar) (totalTraj Zζ.1 Zζ.2) = some ℓ then
          multiWordProb p' (cssDeadTimeRet K v') Zζ.1 * bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
            noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar
        else 0 := by
    unfold combinedJointMass noisyJointMass
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
    have hslice_eq :
        (∑ Z : Fin n → Fin (K + 1) → Bool,
          (linearPairsStepProb edges c p' ∅) ^ (K + 1) *
            if C.syndrome (terminalErr Z) = yStar (Fin.last K) ∧
               cssTrajClass C (noisyRefCorr C P K yStar) Z = some ℓ then
              multiWordProb p' (cssDeadTimeRet K v') Z * noisyReadoutProb q' (cumSyndromeRecord C Z) yStar
            else 0) =
        ∑ Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
          if Zζ.2 = ζ0 ∧ C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = yStar (Fin.last K) ∧
             cssTrajClass C (noisyRefCorr C P K yStar) (totalTraj Zζ.1 Zζ.2) = some ℓ then
            multiWordProb p' (cssDeadTimeRet K v') Zζ.1 * bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
              noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar
          else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [Finset.sum_eq_single ζ0 (fun ζ _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ ζ0) h)]
      rw [htot0 Z, hbg0]; split_ifs <;> simp_all; ring
    rw [hslice_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Zζ _ => ?_
    have hlast : yStar (Fin.last K) = C.syndrome P.R := noisyWitnessRecord_last C P K
    rw [hlast]
    by_cases hζ : Zζ.2 = ζ0 <;> simp [hζ]
  rw [hdiff_eq]
  constructor
  · refine Finset.sum_nonneg fun Zζ _ => ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp'0) hp'K hv'0 hv'1 Zζ.1)
        (Finset.prod_nonneg fun _ _ => hstep_nn _)) (noisyReadoutProb_nonneg hq'0 hq'1 _ _)
    · exact le_rfl
  · rw [Finset.sum_div]
    calc _ ≤ ∑ _Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)), C_bg ^ (K + 1) * (p' + q') := by
          refine Finset.sum_le_sum fun Zζ _ => ?_
          split_ifs with hcond
          · rcases hcond with ⟨hζ_ne, hsyn, _⟩
            by_cases hadm : isCSSDeadTimeTraj Zζ.1
            · set degSum := ∑ t : Fin (K + 1), if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2
              have hdeg_pos : 1 ≤ degSum := by
                have hex : ∃ t, Zζ.2 t ≠ ∅ := by by_contra h; push Not at h; exact hζ_ne (funext h)
                rcases hex with ⟨t, ht⟩
                have h1 : (if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2) ≤ degSum :=
                  Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                rw [if_neg ht] at h1; split_ifs at h1 <;> omega
              have hmw := multiWordProb_cssDeadTime_le_pow hK (le_of_lt hp'0) hp'K hv'0 hv'1 Zζ.1
              have hmw_nn := multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp'0) hp'K hv'0 hv'1 Zζ.1
              have hbg := linearPairs_bgSeqProb_le hc_nn (le_of_lt hp'0) hp'1 hcp1 Zζ.2
              have hbg_nn : 0 ≤ bgSeqProb (linearPairsStepProb edges c p') Zζ.2 :=
                Finset.prod_nonneg fun _ _ => hstep_nn _
              have hro_nn := noisyReadoutProb_nonneg hq'0 hq'1 (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar
              have hro1 := noisyReadoutProb_le_one hq'0 hq'1 (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar
              have hprod : multiWordProb p' (cssDeadTimeRet K v') Zζ.1 * bgSeqProb (linearPairsStepProb edges c p') Zζ.2 ≤
                  C_bg ^ (K + 1) * p' ^ (trajWeight Zζ.1 + degSum) := by
                have h1 := mul_le_mul hmw hbg hbg_nn (pow_nonneg (le_of_lt hp'0) _)
                have h2 : p' ^ trajWeight Zζ.1 * (C_bg ^ (K + 1) * p' ^ degSum) =
                    C_bg ^ (K + 1) * p' ^ (trajWeight Zζ.1 + degSum) := by rw [pow_add]; ring
                rwa [h2] at h1
              by_cases hge3 : 3 ≤ trajWeight Zζ.1 + degSum
              · have hnum : multiWordProb p' (cssDeadTimeRet K v') Zζ.1 * bgSeqProb (linearPairsStepProb edges c p') Zζ.2 *
                    noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar ≤ C_bg ^ (K + 1) * p' ^ 3 :=
                  le_trans (mul_le_of_le_one_right (mul_nonneg hmw_nn hbg_nn) hro1)
                    (le_trans hprod (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (le_of_lt hp'0) hp'1 hge3)
                      (pow_nonneg (le_of_lt hC_pos) _)))
                have hdiv : C_bg ^ (K + 1) * p' ^ 3 / p' ^ 2 = C_bg ^ (K + 1) * p' := by
                  rw [div_eq_iff (pow_ne_zero 2 (ne_of_gt hp'0))]; ring
                calc _ ≤ C_bg ^ (K + 1) * p' ^ 3 / p' ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg p')
                  _ = C_bg ^ (K + 1) * p' := hdiv
                  _ ≤ C_bg ^ (K + 1) * (p' + q') :=
                      mul_le_mul_of_nonneg_left (by linarith only [hq'0]) (pow_nonneg (le_of_lt hC_pos) _)
              · -- Otherwise `trajWeight + degSum ∈ {1, 2}`: show `trajWeight + degSum = 2` AND `interFlipCount ≥ 1`!
                have hnot1 : trajWeight Zζ.1 + degSum ≠ 1 := by
                  intro h1
                  have hw0 : trajWeight Zζ.1 = 0 := by omega
                  have hd1 : degSum = 1 := by omega
                  have hZr0 : ∀ t, roundSupp Zζ.1 t = ∅ := by
                    intro t
                    have hle : (roundSupp Zζ.1 t).card ≤ trajWeight Zζ.1 := by
                      unfold trajWeight
                      by_cases ht0 : t = 0
                      · subst ht0; exact le_trans (Finset.card_le_card Finset.subset_union_left) (Nat.le_add_right _ _)
                      · by_cases htL : t = Fin.last K
                        · subst htL; exact le_trans (Finset.card_le_card Finset.subset_union_right) (Nat.le_add_right _ _)
                        · exact le_trans (Finset.single_le_sum (f := fun τ => (roundSupp Zζ.1 τ).card)
                            (fun _ _ => Nat.zero_le _) (by simp [interiorRounds, ht0, htL])) (Nat.le_add_left _ _)
                    exact Finset.card_eq_zero.mp (by omega)
                  have hex : ∃ t₀ : Fin (K + 1), Zζ.2 t₀ ∈ edges ∧ ∀ t ≠ t₀, Zζ.2 t = ∅ := by
                    have hne_ex : ∃ t₀ : Fin (K + 1), Zζ.2 t₀ ≠ ∅ := by
                      by_contra hall; push Not at hall; exact hζ_ne (funext hall)
                    rcases hne_ex with ⟨t₀, ht₀⟩
                    have h1' : (if Zζ.2 t₀ = ∅ then 0 else if Zζ.2 t₀ ∈ edges then 1 else 2) ≤ degSum :=
                      Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t₀)
                    have ht₀_in : Zζ.2 t₀ ∈ edges := by by_contra hnin; simp [ht₀, hnin] at h1'; omega
                    refine ⟨t₀, ht₀_in, fun t hne => ?_⟩
                    by_contra htne
                    have h2 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin (K + 1))))
                      (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2) (Finset.mem_univ t₀)
                    have h3 : (if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2) ≤
                        ∑ τ ∈ Finset.univ.erase t₀, if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2 :=
                      Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩)
                    have h4 : 1 ≤ if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2 := by split_ifs <;> omega
                    have h5 : (if Zζ.2 t₀ = ∅ then 0 else if Zζ.2 t₀ ∈ edges then 1 else 2) = 1 := by simp [ht₀, ht₀_in]
                    dsimp only [degSum] at hd1; dsimp only at h2; omega
                  rcases hex with ⟨t₀, ht₀_in, ht₀_uniq⟩
                  have hte : terminalErr (totalTraj Zζ.1 Zζ.2) = Zζ.2 t₀ := by
                    ext i; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ,
                      true_and, roundSupp_totalTraj, hZr0, symmDiff_empty_left]
                    have hf : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ Zζ.2 t) =
                        if i ∈ Zζ.2 t₀ then {t₀} else ∅ := by
                      ext t; by_cases ht : t = t₀
                      · subst ht; by_cases hi : i ∈ Zζ.2 t <;> simp [hi]
                      · by_cases hi : i ∈ Zζ.2 t₀ <;> simp [ht, ht₀_uniq t ht, hi]
                    rw [hf]; by_cases hi : i ∈ Zζ.2 t₀ <;> simp [hi]
                  rw [hte, huR] at hsyn
                  exact prop_S4_pair_syndrome_ne_single C hEven hpair hdeff ht₀_in uR hsyn
                have heq2 : trajWeight Zζ.1 + degSum = 2 := by omega
                -- Show `interFlipCount ≥ 1` (by ruling out `interFlipCount = 0` in all 3 subcases of `trajWeight + degSum = 2`!)
                have hfl1 : 1 ≤ interFlipCount (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar := by
                  by_contra h0
                  have hfl0 : ∀ t : Fin K, cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2) t.castSucc = yStar t.castSucc :=
                    (interFlipCount_eq_zero_iff _ _).mp (by omega)
                  have h0_syn : C.syndrome (roundSupp (totalTraj Zζ.1 Zζ.2) 0) = C.syndrome P.S₁ := by
                    have h := hfl0 ⟨0, by omega⟩
                    have hc0 : cumErr (totalTraj Zζ.1 Zζ.2) (0 : Fin (K + 1)) = roundSupp (totalTraj Zζ.1 Zζ.2) 0 := by
                      unfold cumErr
                      have hf : (Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ (0 : Fin (K + 1))) = insert 0 ∅ := by
                        ext τ; simp
                      rw [hf, totalSymmDiff_insert (Finset.notMem_empty 0), totalSymmDiff_empty, symmDiff_empty_right]
                    have hcast : (⟨0, by omega⟩ : Fin K).castSucc = (0 : Fin (K + 1)) := rfl
                    rw [hcast] at h
                    simpa [cumSyndromeRecord, hc0, yStar, noisyWitnessRecord, h0ne] using h
                  rcases (by omega : (trajWeight Zζ.1 = 0 ∧ degSum = 2) ∨ (trajWeight Zζ.1 = 1 ∧ degSum = 1))
                    with ⟨hw0, hd2⟩ | ⟨hw1, hd1⟩
                  · -- `Z = 0, degSum = 2`: check `Zζ.2 0`
                    have hZr0 : ∀ t, roundSupp Zζ.1 t = ∅ := by
                      intro t
                      have hle : (roundSupp Zζ.1 t).card ≤ trajWeight Zζ.1 := by
                        unfold trajWeight
                        by_cases ht0 : t = 0
                        · subst ht0; exact le_trans (Finset.card_le_card Finset.subset_union_left) (Nat.le_add_right _ _)
                        · by_cases htL : t = Fin.last K
                          · subst htL; exact le_trans (Finset.card_le_card Finset.subset_union_right) (Nat.le_add_right _ _)
                          · exact le_trans (Finset.single_le_sum (f := fun τ => (roundSupp Zζ.1 τ).card)
                              (fun _ _ => Nat.zero_le _) (by simp [interiorRounds, ht0, htL])) (Nat.le_add_left _ _)
                      exact Finset.card_eq_zero.mp (by omega)
                    rw [roundSupp_totalTraj, hZr0 0, symmDiff_empty_left] at h0_syn
                    by_cases hζ00 : Zζ.2 0 = ∅
                    · rw [hζ00] at h0_syn
                      exact hS1_ne0 (h0_syn.symm.trans ((C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty))
                    · by_cases hζ0e : Zζ.2 0 ∈ edges
                      · rw [hu1] at h0_syn
                        exact prop_S4_pair_syndrome_ne_single C hEven hpair hdeff hζ0e u1 h0_syn
                      · -- `Zζ.2 0 ≠ ∅` and `∉ edges`, so `deg 0 = 2`, hence `Zζ.2 t = ∅` for ALL `t ≠ 0`, so `terminalErr = Zζ.2 0`!
                        have hall0 : ∀ t ≠ (0 : Fin (K + 1)), Zζ.2 t = ∅ := by
                          intro t hne; by_contra htne
                          have h2 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin (K + 1))))
                            (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2) (Finset.mem_univ 0)
                          have h3 : (if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2) ≤
                              ∑ τ ∈ Finset.univ.erase 0, if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2 :=
                            Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                              (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩)
                          have h4 : 1 ≤ if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2 := by split_ifs <;> omega
                          have h5 : (if Zζ.2 0 = ∅ then 0 else if Zζ.2 0 ∈ edges then 1 else 2) = 2 := by simp [hζ00, hζ0e]
                          dsimp only [degSum] at hd2; dsimp only at h2; omega
                        have hte : terminalErr (totalTraj Zζ.1 Zζ.2) = Zζ.2 0 := by
                          ext i; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ,
                            true_and, roundSupp_totalTraj, hZr0, symmDiff_empty_left]
                          have hf : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ Zζ.2 t) =
                              if i ∈ Zζ.2 0 then {0} else ∅ := by
                            ext t; by_cases ht : t = 0
                            · subst ht; by_cases hi : i ∈ Zζ.2 0 <;> simp [hi]
                            · by_cases hi : i ∈ Zζ.2 0 <;> simp [ht, hall0 t ht, hi]
                          rw [hf]; by_cases hi : i ∈ Zζ.2 0 <;> simp [hi]
                        rw [hte] at hsyn; exact hS1_ne_R (h0_syn.symm.trans hsyn)
                  · -- `trajWeight Z = 1, degSum = 1`: unique `t₀` with `Zζ.2 t₀ ∈ edges`!
                    have hex_t : ∃ t₀ : Fin (K + 1), Zζ.2 t₀ ∈ edges ∧ ∀ t ≠ t₀, Zζ.2 t = ∅ := by
                      have hne_ex : ∃ t₀ : Fin (K + 1), Zζ.2 t₀ ≠ ∅ := by
                        by_contra hall; push Not at hall; exact hζ_ne (funext hall)
                      rcases hne_ex with ⟨t₀, ht₀⟩
                      have h1' : (if Zζ.2 t₀ = ∅ then 0 else if Zζ.2 t₀ ∈ edges then 1 else 2) ≤ degSum :=
                        Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t₀)
                      have ht₀_in : Zζ.2 t₀ ∈ edges := by by_contra hnin; simp [ht₀, hnin] at h1'; omega
                      refine ⟨t₀, ht₀_in, fun t hne => ?_⟩
                      by_contra htne
                      have h2 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin (K + 1))))
                        (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2) (Finset.mem_univ t₀)
                      have h3 : (if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2) ≤
                          ∑ τ ∈ Finset.univ.erase t₀, if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2 :=
                        Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                          (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩)
                      have h4 : 1 ≤ if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2 := by split_ifs <;> omega
                      have h5 : (if Zζ.2 t₀ = ∅ then 0 else if Zζ.2 t₀ ∈ edges then 1 else 2) = 1 := by simp [ht₀, ht₀_in]
                      dsimp only at h2; dsimp only [degSum] at hd1; omega
                    rcases hex_t with ⟨t₀, ht₀_in, ht₀_uniq⟩
                    -- Note `terminalErr (totalTraj Z ζ) = symmDiff (terminalErr Z) (Zζ.2 t₀)`!
                    have hte_eq : terminalErr (totalTraj Zζ.1 Zζ.2) = symmDiff (terminalErr Zζ.1) (Zζ.2 t₀) := by
                      ext i; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ,
                        true_and, Finset.mem_symmDiff]
                      have hcard_tot : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ roundSupp (totalTraj Zζ.1 Zζ.2) t).card =
                          ∑ t : Fin (K + 1), if i ∈ roundSupp (totalTraj Zζ.1 Zζ.2) t then 1 else 0 := Finset.card_filter _ _
                      have hcard_Z : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ roundSupp Zζ.1 t).card =
                          ∑ t : Fin (K + 1), if i ∈ roundSupp Zζ.1 t then 1 else 0 := Finset.card_filter _ _
                      rw [hcard_tot, hcard_Z]
                      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀),
                          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀)]
                      have hrest : (∑ t ∈ Finset.univ.erase t₀, if i ∈ roundSupp (totalTraj Zζ.1 Zζ.2) t then 1 else 0) =
                          ∑ t ∈ Finset.univ.erase t₀, if i ∈ roundSupp Zζ.1 t then 1 else 0 :=
                        Finset.sum_congr rfl fun t ht => by
                          rw [roundSupp_totalTraj, ht₀_uniq t (Finset.mem_erase.mp ht).1, symmDiff_empty_right]
                      rw [hrest, roundSupp_totalTraj]
                      by_cases h1 : i ∈ roundSupp Zζ.1 t₀ <;> by_cases h2 : i ∈ Zζ.2 t₀ <;>
                        simp [Finset.mem_symmDiff, h1, h2] <;> omega
                    -- Also `(terminalErr Zζ.1).card ≤ 1` since `trajWeight Zζ.1 = 1`!
                    have hteZ_le1 : (terminalErr Zζ.1).card ≤ 1 := by
                      have := card_terminalErr_le_trajWeight hK hadm; omega
                    -- If `terminalErr Zζ.1 = ∅`, then `terminalErr = Zζ.2 t₀ ∈ edges` ⇒ contradicts `prop_S4_pair_syndrome_ne_single`!
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hteZ_le1 with hte0 | hte1
                    · have hZemp : terminalErr Zζ.1 = ∅ := Finset.card_eq_zero.mp hte0
                      rw [hte_eq, hZemp, symmDiff_empty_left, huR] at hsyn
                      exact prop_S4_pair_syndrome_ne_single C hEven hpair hdeff ht₀_in uR hsyn
                    · -- `(terminalErr Zζ.1).card = 1`, say `{u}`, so `Z` has ONE qubit `u` faulting at a SINGLE round `t_u`!
                      rcases Finset.card_eq_one.mp hte1 with ⟨u, hu_te⟩
                      have hsingle_Z : ∃ t_u : Fin (K + 1), roundSupp Zζ.1 t_u = {u} ∧ ∀ t ≠ t_u, roundSupp Zζ.1 t = ∅ := by
                        obtain ⟨hdisj_AB, hdisj_int, _, _⟩ := multiWordProb_cssDeadTime_exact hK 0 0 hadm
                        have hu_ex : ∃ t_u, u ∈ roundSupp Zζ.1 t_u := by
                          have hu_m : u ∈ terminalErr Zζ.1 := by rw [hu_te]; simp
                          simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hu_m
                          have hne : (Finset.univ.filter fun t : Fin (K + 1) => u ∈ roundSupp Zζ.1 t).Nonempty := by
                            by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hem] at hu_m
                          rcases hne with ⟨t_u, ht_u⟩; exact ⟨t_u, (Finset.mem_filter.mp ht_u).2⟩
                        rcases hu_ex with ⟨t_u, htu⟩
                        have hcard_tu : (roundSupp Zζ.1 t_u).card = 1 := by
                          have h1 : 1 ≤ (roundSupp Zζ.1 t_u).card := Finset.card_pos.mpr ⟨u, htu⟩
                          have h2 : (roundSupp Zζ.1 t_u).card ≤ trajWeight Zζ.1 := by
                            unfold trajWeight
                            by_cases ht0 : t_u = 0
                            · subst ht0; exact le_trans (Finset.card_le_card Finset.subset_union_left) (Nat.le_add_right _ _)
                            · by_cases htL : t_u = Fin.last K
                              · subst htL; exact le_trans (Finset.card_le_card Finset.subset_union_right) (Nat.le_add_right _ _)
                              · exact le_trans (Finset.single_le_sum (f := fun τ => (roundSupp Zζ.1 τ).card)
                                  (fun _ _ => Nat.zero_le _) (by simp [interiorRounds, ht0, htL])) (Nat.le_add_left _ _)
                          omega
                        have htu_eq : roundSupp Zζ.1 t_u = {u} :=
                          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr htu) (by simp [hcard_tu])).symm
                        refine ⟨t_u, htu_eq, fun t hne => ?_⟩
                        by_contra htne
                        have hpos : 1 ≤ (roundSupp Zζ.1 t).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr htne)
                        have hcu : ({u} : Finset (Fin n)).card = 1 := Finset.card_singleton u
                        -- Wait: could `t_u = 0, t = last K` and `roundSupp Z t = {u}`? Then `terminalErr Z = ∅`, contradicting `hu_te`!
                        by_cases hbd : (t_u = 0 ∧ t = Fin.last K) ∨ (t_u = Fin.last K ∧ t = 0)
                        · have hcard_u : (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)).card ≤ 1 := by
                            unfold trajWeight at hw1; omega
                          rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · have hsub : roundSupp Zζ.1 (Fin.last K) ⊆ {u} := by
                              intro x hx
                              have h1 : (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)) = {u} :=
                                (Finset.eq_of_subset_of_card_le (by rw [htu_eq]; exact Finset.subset_union_left) (by omega)).symm
                              rw [← h1]; exact Finset.mem_union_right _ hx
                            have hL_eq : roundSupp Zζ.1 (Fin.last K) = {u} :=
                              Finset.eq_of_subset_of_card_le hsub (by omega)
                            have hint0 : ∀ τ ∈ interiorRounds K, roundSupp Zζ.1 τ = ∅ := by
                              intro τ hτ; unfold trajWeight at hw1
                              have h1 : (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)).card = 1 := by rw [htu_eq, hL_eq]; simp
                              have h2 : (roundSupp Zζ.1 τ).card ≤ ∑ s ∈ interiorRounds K, (roundSupp Zζ.1 s).card :=
                                Finset.single_le_sum (f := fun s => (roundSupp Zζ.1 s).card) (fun _ _ => Nat.zero_le _) hτ
                              exact Finset.card_eq_zero.mp (by omega)
                            have hu_not : u ∉ terminalErr Zζ.1 := by
                              simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
                              have hf : (Finset.univ.filter fun τ : Fin (K + 1) => u ∈ roundSupp Zζ.1 τ) = {0, Fin.last K} := by
                                ext τ; by_cases hτ0 : τ = 0
                                · subst hτ0; simp [htu_eq]
                                · by_cases hτL : τ = Fin.last K
                                  · subst hτL; simp [hL_eq]
                                  · simp [hτ0, hτL, hint0 τ (by simp [interiorRounds, hτ0, hτL])]
                              rw [hf, Finset.card_pair h0ne]; simp
                            exact hu_not (by rw [hu_te]; simp)
                          · have hsub : roundSupp Zζ.1 0 ⊆ {u} := by
                              intro x hx
                              have h1 : (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)) = {u} :=
                                (Finset.eq_of_subset_of_card_le (by rw [htu_eq]; exact Finset.subset_union_right) (by omega)).symm
                              rw [← h1]; exact Finset.mem_union_left _ hx
                            have h0_eq : roundSupp Zζ.1 0 = {u} := Finset.eq_of_subset_of_card_le hsub (by omega)
                            have hint0 : ∀ τ ∈ interiorRounds K, roundSupp Zζ.1 τ = ∅ := by
                              intro τ hτ; unfold trajWeight at hw1
                              have h1 : (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)).card = 1 := by rw [h0_eq, htu_eq]; simp
                              have h2 : (roundSupp Zζ.1 τ).card ≤ ∑ s ∈ interiorRounds K, (roundSupp Zζ.1 s).card :=
                                Finset.single_le_sum (f := fun s => (roundSupp Zζ.1 s).card) (fun _ _ => Nat.zero_le _) hτ
                              exact Finset.card_eq_zero.mp (by omega)
                            have hu_not : u ∉ terminalErr Zζ.1 := by
                              simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
                              have hf : (Finset.univ.filter fun τ : Fin (K + 1) => u ∈ roundSupp Zζ.1 τ) = {0, Fin.last K} := by
                                ext τ; by_cases hτ0 : τ = 0
                                · subst hτ0; simp [h0_eq]
                                · by_cases hτL : τ = Fin.last K
                                  · subst hτL; simp [htu_eq]
                                  · simp [hτ0, hτL, hint0 τ (by simp [interiorRounds, hτ0, hτL])]
                              rw [hf, Finset.card_pair h0ne]; simp
                            exact hu_not (by rw [hu_te]; simp)
                        · -- Otherwise at least one of `t_u, t` is in `interiorRounds K`, so their weights ADD in `trajWeight Zζ.1 ≥ 2`!
                          unfold trajWeight at hw1
                          by_cases htu_int : t_u ∈ interiorRounds K
                          · by_cases ht_int : t ∈ interiorRounds K
                            · have h2 := Finset.add_sum_erase (s := interiorRounds K)
                                (f := fun s => (roundSupp Zζ.1 s).card) htu_int
                              dsimp only at h2
                              have h3 : (roundSupp Zζ.1 t).card ≤ ∑ s ∈ (interiorRounds K).erase t_u, (roundSupp Zζ.1 s).card :=
                                Finset.single_le_sum (f := fun s => (roundSupp Zζ.1 s).card) (fun _ _ => Nat.zero_le _)
                                  (Finset.mem_erase.mpr ⟨hne, ht_int⟩)
                              omega
                            · have htu_le : 1 ≤ ∑ s ∈ interiorRounds K, (roundSupp Zζ.1 s).card :=
                                le_trans (by omega : 1 ≤ (roundSupp Zζ.1 t_u).card)
                                  (Finset.single_le_sum (f := fun s => (roundSupp Zζ.1 s).card)
                                    (fun _ _ => Nat.zero_le _) htu_int)
                              have ht_bd : t = 0 ∨ t = Fin.last K := by simp [interiorRounds] at ht_int; tauto
                              have hbd_pos : 1 ≤ (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)).card := by
                                rcases ht_bd with rfl | rfl
                                · exact le_trans hpos (Finset.card_le_card Finset.subset_union_left)
                                · exact le_trans hpos (Finset.card_le_card Finset.subset_union_right)
                              omega
                          · have htu_bd : t_u = 0 ∨ t_u = Fin.last K := by simp [interiorRounds] at htu_int; tauto
                            have ht_int : t ∈ interiorRounds K := by
                              simp only [interiorRounds, Finset.mem_filter, Finset.mem_univ, true_and]
                              rcases htu_bd with rfl | rfl <;> constructor <;> intro h <;> simp_all
                            have ht_le : 1 ≤ ∑ s ∈ interiorRounds K, (roundSupp Zζ.1 s).card :=
                              le_trans hpos (Finset.single_le_sum (f := fun s => (roundSupp Zζ.1 s).card)
                                (fun _ _ => Nat.zero_le _) ht_int)
                            have hbd_pos : 1 ≤ (roundSupp Zζ.1 0 ∪ roundSupp Zζ.1 (Fin.last K)).card := by
                              rcases htu_bd with rfl | rfl
                              · exact le_trans (by omega) (Finset.card_le_card Finset.subset_union_left)
                              · exact le_trans (by omega) (Finset.card_le_card Finset.subset_union_right)
                            omega
                      rcases hsingle_Z with ⟨t_u, htu_eq, htu_uniq⟩
                      -- Now split on `(t_u = 0, t₀ = 0)` — EVERY case gives a 2-line contradiction!
                      by_cases htu0 : t_u = 0
                      · by_cases ht00 : t₀ = 0
                        · -- Both at `0`: `cumErr 0 = terminalErr`, so `C.syndrome P.S₁ = C.syndrome P.R`, contradiction!
                          subst htu0; subst ht00
                          rw [roundSupp_totalTraj, htu_eq] at h0_syn
                          rw [hte_eq, hu_te] at hsyn
                          exact hS1_ne_R (h0_syn.symm.trans hsyn)
                        · -- `t_u = 0`, `t₀ ≠ 0`: `roundSupp Z 0 = {u}` ⇒ `C.syndrome {u} = C.syndrome P.S₁`!
                          -- And `C.syndrome (symmDiff {u} (Zζ.2 t₀)) = C.syndrome P.R` ⇒ `C.syndrome (Zζ.2 t₀) = C.syndrome P.S₂`!
                          subst htu0
                          rw [roundSupp_totalTraj, htu_eq, ht₀_uniq 0 (Ne.symm ht00), symmDiff_empty_right] at h0_syn
                          rw [hte_eq, hu_te] at hsyn
                          have hsyn_e : C.syndrome (Zζ.2 t₀) = C.syndrome P.S₂ := by
                            have h12R : C.syndrome (symmDiff P.S₁ P.R) = C.syndrome P.S₂ := by
                              rw [C.syndrome_eq_iff_symmDiff_inKer]
                              have hdj : Disjoint (P.S₁ ∪ P.R) P.S₂ := Finset.disjoint_union_left.mpr ⟨P.disj_12, P.disj_2R.symm⟩
                              have heq : symmDiff (symmDiff P.S₁ P.R) P.S₂ = C.minLogical := by
                                rw [symmDiff_eq_union_of_disjoint P.disj_1R, symmDiff_eq_union_of_disjoint hdj, ← P.union_eq]
                                ext x; simp only [Finset.mem_union]; tauto
                              rw [heq]; exact C.minLogical_inKer
                            rw [C.syndrome_symmDiff, h0_syn] at hsyn
                            funext j
                            have hj := congrFun hsyn j
                            have h12j := congrFun h12R j
                            rw [C.syndrome_symmDiff] at h12j
                            cases a : C.syndrome P.S₁ j <;> cases b : C.syndrome (Zζ.2 t₀) j <;>
                              cases c' : C.syndrome P.R j <;> simp_all
                          rw [hu2] at hsyn_e
                          exact prop_S4_pair_syndrome_ne_single C hEven hpair hdeff ht₀_in u2 hsyn_e
                      · by_cases ht00 : t₀ = 0
                        · -- `t_u ≠ 0, t₀ = 0`: `cumErr 0 = Zζ.2 0 ∈ edges` ⇒ contradicts `prop_S4_pair_syndrome_ne_single`!
                          subst ht00
                          rw [roundSupp_totalTraj, htu_uniq 0 (Ne.symm htu0), symmDiff_empty_left, hu1] at h0_syn
                          exact prop_S4_pair_syndrome_ne_single C hEven hpair hdeff ht₀_in u1 h0_syn
                        · -- `t_u ≠ 0, t₀ ≠ 0`: `cumErr 0 = ∅` ⇒ `0 = C.syndrome P.S₁`, contradiction!
                          rw [roundSupp_totalTraj, htu_uniq 0 (Ne.symm htu0), ht₀_uniq 0 (Ne.symm ht00),
                            symmDiff_empty_left] at h0_syn
                          exact hS1_ne0 (h0_syn.symm.trans ((C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty))
                -- Now `trajWeight + degSum = 2` and `interFlipCount ≥ 1` ⇒ `≤ C_bg^{K+1} * q'`!
                have hro_q : noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar ≤ q' := by
                  unfold noisyReadoutProb; split_ifs
                  · have h1 := pow_le_pow_of_le_one hq'0 hq'1 hfl1; rw [pow_one] at h1
                    exact le_trans (mul_le_of_le_one_right (pow_nonneg hq'0 _)
                      (pow_le_one₀ (sub_nonneg.mpr hq'1) (by linarith only [hq'0]))) h1
                  · exact hq'0
                rw [heq2] at hprod
                have hnum := mul_le_mul hprod hro_q hro_nn
                  (mul_nonneg (pow_nonneg (le_of_lt hC_pos) _) (sq_nonneg p'))
                have hdiv : C_bg ^ (K + 1) * p' ^ 2 * q' / p' ^ 2 = C_bg ^ (K + 1) * q' := by
                  field_simp [ne_of_gt hp'0]
                calc _ ≤ C_bg ^ (K + 1) * p' ^ 2 * q' / p' ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg p')
                  _ = C_bg ^ (K + 1) * q' := hdiv
                  _ ≤ C_bg ^ (K + 1) * (p' + q') :=
                      mul_le_mul_of_nonneg_left (by linarith only [hp'0]) (pow_nonneg (le_of_lt hC_pos) _)
            · rw [multiWordProb_cssDeadTime_eq_zero_of_not_adm hK p' v' hadm, zero_mul, zero_mul, zero_div]
              positivity
          · rw [zero_div]; positivity
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

set_option maxHeartbeats 1200000 in
/-- **Proposition S4(i) — Distance-preserving linear pairs (`d_eff = 3`): full combined survival**:
on any admissible `d_X = 3` (`C.halfDist = 1`) even-stabilizer CSS code with `hasEffectiveDist3 C edges`,
for EVERY pair-rate assignment `c e ≥ 0` (arbitrarily large!), EVERY subcritical `κ ∈ [0, κ_c)`, and
EVERY `v_B ∈ (0, 1)` with `noisyLimitingMargin C P K κ v_B > 0`, the relative minimax excess risk
remains strictly bounded away from zero along `(p_j, q_j) → (0⁺, 0⁺)` with `q_j^{K μ_min} / p_j → κ`. -/
theorem prop_S4_distance_preserving_pairs {K : ℕ} (hK : 2 ≤ K)
    (hm1 : C.halfDist = 1) (hEven : ∀ s ∈ C.stabX, s.card % 2 = 0)
    {edges : Finset (Finset (Fin n))} (hpair : ∀ e ∈ edges, e.card = 2)
    (hdeff : hasEffectiveDist3 C edges)
    {c : Finset (Fin n) → ℝ} (hc_nn : ∀ e ∈ edges, 0 ≤ c e)
    {p q : ℕ → ℝ} {κ vB : ℝ} (hκ0 : 0 ≤ κ) (hκ_lt : κ < kappaCrit C P K)
    (hvB0 : 0 < vB) (hvB1 : vB < 1) (hb_pos : 0 < noisyLimitingMargin C P K κ vB)
    (hp_pos : ∀ᶠ j in atTop, 0 < p j) (hp_zero : Tendsto p atTop (𝓝 0))
    (hq_nn : ∀ᶠ j in atTop, 0 ≤ q j) (hq_zero : Tendsto q atTop (𝓝 0))
    (hkap : Tendsto (fun j => q j ^ (K * muMin C P) / p j) atTop (𝓝 κ)) :
    let a : ℝ := (cssMult C P C.zeroClass : ℝ) - κ * Q_ro C P K 0
    let b : ℝ := noisyLimitingMargin C P K κ vB
    let C_bg : ℝ := ∑ F ∈ edges.powerset, ∏ e ∈ F, c e
    let B_eff : ℝ := (Fintype.card ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) : ℝ) *
      C_bg ^ (K + 1)
    0 < a ∧ 0 < b ∧ 0 < B_eff ∧ 0 < a * b / ((a + b) * B_eff) ∧
    ∀ ε > 0, ∀ᶠ j in atTop,
      0 < bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) ∧
      0 < bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) ∧
      ∀ δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass,
        a * b / ((a + b) * B_eff) - ε ≤
          max ((risk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) δ -
                bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)))) /
                bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))))
              ((risk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) δ -
                bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))) /
                bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))) := by
  classical
  dsimp only
  set a : ℝ := (cssMult C P C.zeroClass : ℝ) - κ * Q_ro C P K 0
  set b : ℝ := noisyLimitingMargin C P K κ vB
  set C_bg : ℝ := ∑ F ∈ edges.powerset, ∏ e ∈ F, c e
  set B_eff : ℝ := (Fintype.card ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) : ℝ) *
    C_bg ^ (K + 1)
  have hQ0_pos := Q_ro_zero_pos C P hK
  have ha_pos : 0 < a := by
    have h := (lt_div_iff₀ hQ0_pos).mp hκ_lt
    dsimp only [a]; linarith only [h]
  have hC1 : 1 ≤ C_bg := by
    have hpt : (∏ e ∈ (∅ : Finset (Finset (Fin n))), c e) = 1 := by simp
    rw [← hpt]
    exact Finset.single_le_sum (f := fun F => ∏ e ∈ F, c e)
      (fun F hF => Finset.prod_nonneg fun e he => hc_nn e (Finset.mem_powerset.mp hF he))
      (Finset.empty_mem_powerset edges)
  have hC_pos : 0 < C_bg := lt_of_lt_of_le zero_lt_one hC1
  have hB_pos : 0 < B_eff := by
    have hcard : (0 : ℝ) < (Fintype.card ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(fun _ _ => false, fun _ => ∅)⟩
    dsimp only [B_eff]; positivity
  have hrel_pos : 0 < a * b / ((a + b) * B_eff) := by positivity
  refine ⟨ha_pos, hb_pos, hB_pos, hrel_pos, ?_⟩
  intro ε hε
  let yStar := noisyWitnessRecord C P K
  have hpair_rem_le := fun {p' v' q' : ℝ} =>
    linearPairs_net_remainder C P hK hm1 hEven hpair hdeff hc_nn
      (p' := p') (v' := v') (q' := q')
  -- Combine `hpair_rem_le` + `noisy_witness_leading_limit` + `prop_S4_d_eff3_bayesRisk_le`!
  have hbg0_tend : Tendsto (fun j => linearPairsStepProb edges c (p j) ∅) atTop (𝓝 1) := by
    have hlo : Tendsto (fun j => 1 - (∑ e ∈ edges, c e) * p j) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := ∑ e ∈ edges, c e)).mul hp_zero)
    have hcp_sm : ∀ᶠ j in atTop, ∀ e ∈ edges, c e * p j ≤ 1 := by
      have hsum_nn : 0 ≤ ∑ e ∈ edges, c e := Finset.sum_nonneg hc_nn
      have hp_bd : ∀ᶠ j in atTop, p j < 1 / (1 + ∑ e ∈ edges, c e) :=
        (tendsto_order.mp hp_zero).2 _ (by positivity)
      filter_upwards [hp_pos, hp_bd] with j hpj hbd
      intro e he
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + ∑ e' ∈ edges, c e')).mp hbd
      have hce := Finset.single_le_sum hc_nn he
      have h2 := mul_le_mul_of_nonneg_right (by linarith only [hce] : c e ≤ 1 + ∑ e' ∈ edges, c e') (le_of_lt hpj)
      linarith only [h1, h2]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [hp_pos, hcp_sm] with j hpj hcpj
      unfold linearPairsStepProb
      have hmem : (∅ : Finset (Finset (Fin n))) ∈ edges.powerset.filter (fun F => totalSymmDiff F id = ∅) := by
        simp [totalSymmDiff_empty]
      have hle := Finset.single_le_sum
        (f := fun F => (∏ e ∈ F, c e * p j) * (∏ e ∈ edges \ F, (1 - c e * p j)))
        (fun F hF => by
          have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
          exact mul_nonneg (Finset.prod_nonneg fun e he => mul_nonneg (hc_nn e (hFsub he)) (le_of_lt hpj))
            (Finset.prod_nonneg fun e he => sub_nonneg.mpr (hcpj e (Finset.mem_sdiff.mp he).1))) hmem
      simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty] at hle
      have hbern : ∀ s : Finset (Finset (Fin n)), (∀ e ∈ s, 0 ≤ c e * p j ∧ c e * p j ≤ 1) →
          1 - ∑ e ∈ s, c e * p j ≤ ∏ e ∈ s, (1 - c e * p j) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert e s hes ih =>
          intro hs; rw [Finset.sum_insert hes, Finset.prod_insert hes]
          have he := hs e (Finset.mem_insert_self e s)
          have ih' := ih fun e' he' => hs e' (Finset.mem_insert_of_mem he')
          have hsn : 0 ≤ ∑ e' ∈ s, c e' * p j := Finset.sum_nonneg fun e' he' => (hs e' (Finset.mem_insert_of_mem he')).1
          nlinarith only [he.1, he.2, ih', hsn]
      have hb := hbern edges (fun e he => ⟨mul_nonneg (hc_nn e he) (le_of_lt hpj), hcpj e he⟩)
      rw [← Finset.sum_mul] at hb; linarith only [hle, hb]
    · filter_upwards [hp_pos, hcp_sm] with j hpj hcpj
      exact linearPairsStepProb_le_one hc_nn (le_of_lt hpj) hcpj ∅
  -- Uniform witness limit for `combinedJointMass / p²`
  have hcont : ContinuousAt (fun x : ℝ × ℝ => x.1 * x.2 / ((x.1 + x.2) * B_eff)) (a, b) := by
    refine ContinuousAt.div (continuousAt_fst.mul continuousAt_snd)
      ((continuousAt_fst.add continuousAt_snd).mul continuousAt_const) ?_
    exact ne_of_gt (mul_pos (add_pos ha_pos hb_pos) hB_pos)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hcont ε hε
  let η : ℝ := min (δ0 / 4) (min (a / 4) (b / 4))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hM_bound : ∃ M_w : ℝ, 0 < M_w ∧ ∀ ℓ : C.LogicalClass, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      (if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1)
       else if ℓ = C.barLClass then (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist + κ * Q_ro C P K v
       else 0) ≤ M_w := by
    refine ⟨(cssMult C P C.zeroClass : ℝ) + (cssMult C P C.barLClass : ℝ) + κ * Q_ro C P K 0 + 1, by positivity, ?_⟩
    intro ℓ v hv
    split_ifs
    · have h1 : (1 - v) ^ (C.halfDist + 1) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hv.2) (by linarith only [hv.1])
      have h2 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (cssMult C P C.zeroClass)) h1
      have h3 : 0 ≤ (cssMult C P C.barLClass : ℝ) + κ * Q_ro C P K 0 := by positivity
      linarith only [h2, h3]
    · have h1 : v * (1 - v) ^ C.halfDist ≤ 1 :=
        le_trans (mul_le_of_le_one_right hv.1 (pow_le_one₀ (sub_nonneg.mpr hv.2) (by linarith only [hv.1]))) hv.2
      have h2 : (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist ≤ (cssMult C P C.barLClass : ℝ) := by
        rw [mul_assoc]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) h1
      have hQ_le : Q_ro C P K v ≤ Q_ro C P K 0 := by
        rw [Q_ro_zero_eq_card, Q_ro]
        calc ∑ Z ∈ weightMMinChains C P K, (1 - v) ^ bdCount Z
            ≤ ∑ _Z ∈ weightMMinChains C P K, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => pow_le_one₀ (sub_nonneg.mpr hv.2) (by linarith only [hv.1])
          _ = _ := by simp
      have h3 := mul_le_mul_of_nonneg_left hQ_le hκ0
      have h4 : 0 ≤ (cssMult C P C.zeroClass : ℝ) := Nat.cast_nonneg _
      linarith only [h2, h3, h4]
    · positivity
  obtain ⟨M_w, hMw_pos, hMw⟩ := hM_bound
  have hnoisy_ev : ∀ᶠ j in atTop, ∀ ℓ : C.LogicalClass, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |rescaledNoisyWitness C P K (p j) v (q j) ℓ -
        (if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1)
         else if ℓ = C.barLClass then (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist + κ * Q_ro C P K v
         else 0)| < η / 6 := by
    rw [Filter.eventually_all]
    intro ℓ
    exact noisy_witness_leading_limit C P hK hp_pos hp_zero hq_nn hq_zero hkap ℓ (η / 6) (by positivity)
  have hbg0_err : ∀ᶠ j in atTop,
      (1 - (linearPairsStepProb edges c (p j) ∅) ^ (K + 1)) * (M_w + η / 6) < η / 6 ∧
      0 < linearPairsStepProb edges c (p j) ∅ := by
    have ht : Tendsto (fun j => (1 - (linearPairsStepProb edges c (p j) ∅) ^ (K + 1)) * (M_w + η / 6)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hbg0_tend.pow (K + 1))).mul
        (tendsto_const_nhds (x := M_w + η / 6))
    exact ((tendsto_order.mp ht).2 (η / 6) (by positivity)).and ((tendsto_order.mp hbg0_tend).1 0 (by norm_num))
  have hrem_err : ∀ᶠ j in atTop, B_eff * (p j + q j) < η / 6 := by
    have ht : Tendsto (fun j => B_eff * (p j + q j)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B_eff)).mul (hp_zero.add hq_zero)
    exact (tendsto_order.mp ht).2 (η / 6) (by positivity)
  have hA_cont : ∀ᶠ j in atTop,
      |(cssMult C P C.zeroClass : ℝ) * (1 - p j) ^ (C.halfDist + 1) - (cssMult C P C.zeroClass : ℝ)| < η / 4 ∧
      |((cssMult C P C.barLClass : ℝ) * p j * (1 - p j) ^ C.halfDist + κ * Q_ro C P K (p j)) -
        κ * Q_ro C P K 0| < η / 4 := by
    have h1 : Tendsto (fun j => |(cssMult C P C.zeroClass : ℝ) * (1 - p j) ^ (C.halfDist + 1) -
        (cssMult C P C.zeroClass : ℝ)|) atTop (𝓝 0) := by
      have ht : Tendsto (fun j => (cssMult C P C.zeroClass : ℝ) * (1 - p j) ^ (C.halfDist + 1))
          atTop (𝓝 (cssMult C P C.zeroClass : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (cssMult C P C.zeroClass : ℝ))).mul
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hp_zero).pow (C.halfDist + 1))
      simpa using (ht.sub (tendsto_const_nhds (x := (cssMult C P C.zeroClass : ℝ)))).abs
    have hQ_c : Continuous (Q_ro C P K) := by unfold Q_ro; exact continuous_finsetSum _ fun _ _ => by fun_prop
    have h2 : Tendsto (fun j => |((cssMult C P C.barLClass : ℝ) * p j * (1 - p j) ^ C.halfDist +
        κ * Q_ro C P K (p j)) - κ * Q_ro C P K 0|) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun j => (cssMult C P C.barLClass : ℝ) * p j * (1 - p j) ^ C.halfDist) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (cssMult C P C.barLClass : ℝ))).mul hp_zero).mul
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hp_zero).pow C.halfDist)
      have ht2 : Tendsto (fun j => κ * Q_ro C P K (p j)) atTop (𝓝 (κ * Q_ro C P K 0)) :=
        (tendsto_const_nhds (x := κ)).mul ((hQ_c.tendsto 0).comp hp_zero)
      simpa using ((ht1.add ht2).sub (tendsto_const_nhds (x := κ * Q_ro C P K 0))).abs
    exact ((tendsto_order.mp h1).2 (η / 4) (by positivity)).and ((tendsto_order.mp h2).2 (η / 4) (by positivity))
  have hsm : ∀ᶠ j in atTop, p j < 1 ∧ ((K : ℝ) + 1) * p j ≤ 1 ∧ q j < 1 ∧ (∀ e ∈ edges, c e * p j ≤ 1) := by
    have h1 : ∀ᶠ j in atTop, p j < 1 / ((K : ℝ) + 1) := (tendsto_order.mp hp_zero).2 _ (by positivity)
    have h2 : ∀ᶠ j in atTop, p j < 1 / (1 + ∑ e ∈ edges, c e) :=
      (tendsto_order.mp hp_zero).2 _ (by have := Finset.sum_nonneg hc_nn; positivity)
    have h3 : ∀ᶠ j in atTop, q j < 1 := (tendsto_order.mp hq_zero).2 1 (by norm_num)
    filter_upwards [hp_pos, h1, h2, h3] with j hpj hj1 hj2 hj3
    have hK1 : (1 : ℝ) < (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 < K + 1)
    have h1' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hj1
    have h2' := (lt_div_iff₀ (by have := Finset.sum_nonneg hc_nn; positivity :
      (0 : ℝ) < 1 + ∑ e ∈ edges, c e)).mp hj2
    refine ⟨by nlinarith only [hpj, h1', hK1], by linarith only [h1'], hj3, fun e he => ?_⟩
    have hce := Finset.single_le_sum hc_nn he
    have := mul_le_mul_of_nonneg_right (by linarith only [hce] : c e ≤ 1 + ∑ e' ∈ edges, c e') (le_of_lt hpj)
    linarith only [this, h2']
  filter_upwards [hp_pos, hq_nn, hsm, hnoisy_ev, hbg0_err, hrem_err, hA_cont]
    with j hpj hqj0 ⟨hpj1, hpjK, hqj1, hcpj⟩ hlim ⟨hbg_e, hbg0_pos⟩ hre ⟨hA0, hAL⟩
  have hcomb_lim : ∀ ℓ : C.LogicalClass, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |combinedJointMass C P K (p j) v (q j) (linearPairsStepProb edges c (p j)) yStar ℓ / p j ^ 2 -
        (if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1)
         else if ℓ = C.barLClass then (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist + κ * Q_ro C P K v
         else 0)| < η / 2 := by
    intro ℓ v hv
    set L := if ℓ = C.zeroClass then (cssMult C P C.zeroClass : ℝ) * (1 - v) ^ (C.halfDist + 1)
      else if ℓ = C.barLClass then (cssMult C P C.barLClass : ℝ) * v * (1 - v) ^ C.halfDist + κ * Q_ro C P K v
      else 0
    have hl := hlim ℓ v hv
    have hr := hpair_rem_le hpj (le_of_lt hpj1) hpjK hv.1 hv.2 hqj0 (le_of_lt hqj1) hcpj ℓ
    have hres_eq : rescaledNoisyWitness C P K (p j) v (q j) ℓ =
        noisyJointMass C P K (p j) v (q j) yStar ℓ / p j ^ 2 := by
      unfold rescaledNoisyWitness; rw [hm1]
    rw [hres_eq] at hl
    set W_c := combinedJointMass C P K (p j) v (q j) (linearPairsStepProb edges c (p j)) yStar ℓ / p j ^ 2
    set W_n := noisyJointMass C P K (p j) v (q j) yStar ℓ / p j ^ 2
    set f0 := (linearPairsStepProb edges c (p j) ∅) ^ (K + 1)
    have hf0_le1 : f0 ≤ 1 := pow_le_one₀ (le_of_lt hbg0_pos) (linearPairsStepProb_le_one hc_nn (le_of_lt hpj) hcpj ∅)
    have hWn_nn : 0 ≤ W_n := div_nonneg (noisyJointMass_nonneg C P hK (le_of_lt hpj) hpjK hv.1 hv.2 hqj0 (le_of_lt hqj1) _ _) (sq_nonneg _)
    have hWn_le : W_n ≤ M_w + η / 6 := by linarith only [(abs_lt.mp hl).2, hMw ℓ v hv]
    have hdiff_nn : 0 ≤ W_c - f0 * W_n := by
      dsimp only [W_c, W_n, f0]; rw [← mul_div_assoc, ← sub_div]; exact div_nonneg hr.1 (sq_nonneg _)
    have hdiff_le : W_c - f0 * W_n < η / 6 := by
      have h1 : W_c - f0 * W_n ≤ B_eff * (p j + q j) := by
        dsimp only [W_c, W_n, f0, B_eff]; rw [← mul_div_assoc, ← sub_div]; exact hr.2
      linarith only [h1, hre]
    have hmul_err : |(f0 - 1) * W_n| < η / 6 := by
      rw [abs_mul, abs_of_nonpos (by linarith only [hf0_le1]), abs_of_nonneg hWn_nn]
      have h1 := mul_le_mul_of_nonneg_left hWn_le (by linarith only [hf0_le1] : 0 ≤ 1 - f0)
      linarith only [h1, hbg_e]
    have hrew : W_c - L = (W_c - f0 * W_n) + (f0 - 1) * W_n + (W_n - L) := by ring
    rw [hrew]
    have h1 := abs_add_le ((W_c - f0 * W_n) + (f0 - 1) * W_n) (W_n - L)
    have h2 := abs_add_le (W_c - f0 * W_n) ((f0 - 1) * W_n)
    rw [abs_of_nonneg hdiff_nn] at h2
    linarith only [h1, h2, hdiff_le, hmul_err, hl]
  -- Positivity of Bayes risk on BOTH laws via the `ζ = 0` slice!
  have hpos_both : ∀ v : ℝ, 0 < v → v < 1 →
      0 < bayesRisk (combinedJointMass C P K (p j) v (q j) (linearPairsStepProb edges c (p j))) := by
    intro v hv0 hv1
    have hnoisy_pos_of_mult : ∀ ℓ : C.LogicalClass, 0 < cssMult C P ℓ →
        0 < noisyJointMass C P K (p j) v (q j) yStar ℓ := by
      intro ℓ hmult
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
          C.syndrome (terminalErr Z) = yStar (Fin.last K) ∧
          cssTrajClass C (noisyRefCorr C P K yStar) Z = some ℓ) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlast := congrFun hcum (Fin.last K); rw [cumSyndromeRecord_last] at hlast
        exact ⟨hlast, by simpa [yStar, noisyRefCorr_witness] using hZ1_cls⟩
      obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK (p j) v hZ1_adm
      have h1mv_pos : 0 < 1 - v := sub_pos.mpr hv1
      have hbase_pos : 0 < 1 - ((K : ℝ) + 1) * p j + p j * v := by nlinarith only [hpj, hpjK, hv0]
      have hmp_pos : 0 < multiWordProb (p j) (cssDeadTimeRet K v) Z1 := by rw [hex]; positivity
      have hro_pos : 0 < noisyReadoutProb (q j) (cumSyndromeRecord C Z1) yStar := by
        have hfl : interFlipCount (cumSyndromeRecord C Z1) yStar = 0 :=
          (interFlipCount_eq_zero_iff _ _).mpr fun t => by rw [hcum]
        unfold noisyReadoutProb
        rw [if_pos (by rw [hcum]), hfl, pow_zero, one_mul]
        exact pow_pos (sub_pos.mpr hqj1) _
      unfold noisyJointMass
      exact lt_of_lt_of_le (mul_pos hmp_pos hro_pos) (Finset.single_le_sum (fun Z _ =>
        mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hpj) hpjK (le_of_lt hv0) (le_of_lt hv1) Z)
          (noisyReadoutProb_nonneg hqj0 (le_of_lt hqj1) _ _)) hZ1_mem)
    have h0_pos := hnoisy_pos_of_mult C.zeroClass (cssMult_zero_pos C P)
    have hL_pos := hnoisy_pos_of_mult C.barLClass (cssMult_barL_pos C P)
    have hr0 := (hpair_rem_le hpj (le_of_lt hpj1) hpjK (le_of_lt hv0) (le_of_lt hv1) hqj0 (le_of_lt hqj1) hcpj C.zeroClass).1
    have hrL := (hpair_rem_le hpj (le_of_lt hpj1) hpjK (le_of_lt hv0) (le_of_lt hv1) hqj0 (le_of_lt hqj1) hcpj C.barLClass).1
    exact bayesRisk_pos_of_two_pos_classes
      (combinedJointMass_nonneg C P hK (le_of_lt hpj) hpjK (le_of_lt hv0) (le_of_lt hv1)
        hqj0 (le_of_lt hqj1) (linearPairsStepProb_nonneg (le_of_lt hpj) hc_nn hcpj))
      C.barLClass_ne_zeroClass.symm
      (by linarith only [mul_pos (pow_pos hbg0_pos (K + 1)) h0_pos, hr0])
      (by linarith only [mul_pos (pow_pos hbg0_pos (K + 1)) hL_pos, hrL])
  have hRA_pos := hpos_both (p j) hpj hpj1
  have hRB_pos := hpos_both vB hvB0 hvB1
  have hη_le_a4 : η ≤ a / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_le_b4 : η ≤ b / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hη_le_d4 : η ≤ δ0 / 4 := min_le_left _ _
  let a' : ℝ := a - 2 * η
  let b' : ℝ := b - 2 * η
  have ha'_pos : 0 < a' := by dsimp only [a']; linarith only [ha_pos, hη_le_a4]
  have hb'_pos : 0 < b' := by dsimp only [b']; linarith only [hb_pos, hη_le_b4]
  have hp2_pos : 0 < p j ^ 2 := sq_pos_of_pos hpj
  have hA_gap : ∀ ℓ : C.LogicalClass, ℓ ≠ C.zeroClass →
      a' * p j ^ 2 ≤
        maxClassMass (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) yStar -
        combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)) yStar ℓ := by
    intro ℓ hℓ0
    have h0 := hcomb_lim C.zeroClass (p j) ⟨le_of_lt hpj, le_of_lt hpj1⟩
    simp only [↓reduceIte] at h0
    have hℓ := hcomb_lim ℓ (p j) ⟨le_of_lt hpj, le_of_lt hpj1⟩
    have hle_max := le_maxClassMass
      (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) yStar C.zeroClass
    have hsub_ge : a' ≤
        combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)) yStar C.zeroClass / p j ^ 2 -
        combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)) yStar ℓ / p j ^ 2 := by
      by_cases hℓb : ℓ = C.barLClass
      · simp only [if_neg hℓ0, if_pos hℓb] at hℓ
        have h01 := (abs_lt.mp h0).1; have hℓ2 := (abs_lt.mp hℓ).2
        have hA1 := (abs_lt.mp hA0).1; have hAL2 := (abs_lt.mp hAL).2
        dsimp only [a', a]; linarith only [h01, hℓ2, hA1, hAL2, hη_pos]
      · simp only [if_neg hℓ0, if_neg hℓb] at hℓ
        have h01 := (abs_lt.mp h0).1; have hℓ2 := (abs_lt.mp hℓ).2
        have hA1 := (abs_lt.mp hA0).1
        have hQnn : 0 ≤ κ * Q_ro C P K 0 := mul_nonneg hκ0 (le_of_lt hQ0_pos)
        dsimp only [a', a]; linarith only [h01, hℓ2, hA1, hQnn, hη_pos]
    rw [← sub_div, le_div_iff₀ hp2_pos] at hsub_ge
    linarith only [hle_max, hsub_ge]
  have hB_gap :
      b' * p j ^ 2 ≤
        maxClassMass (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) yStar -
        combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)) yStar C.zeroClass := by
    have h0 := hcomb_lim C.zeroClass vB ⟨le_of_lt hvB0, le_of_lt hvB1⟩
    simp only [↓reduceIte] at h0
    have hL := hcomb_lim C.barLClass vB ⟨le_of_lt hvB0, le_of_lt hvB1⟩
    simp only [if_neg C.barLClass_ne_zeroClass, ↓reduceIte] at hL
    have hle_max := le_maxClassMass
      (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) yStar C.barLClass
    have hsub_ge : b' ≤
        combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)) yStar C.barLClass / p j ^ 2 -
        combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)) yStar C.zeroClass / p j ^ 2 := by
      have h02 := (abs_lt.mp h0).2; have hL1 := (abs_lt.mp hL).1
      dsimp only [b', b, noisyLimitingMargin]; linarith only [h02, hL1, hη_pos]
    rw [← sub_div, le_div_iff₀ hp2_pos] at hsub_ge
    linarith only [hle_max, hsub_ge]
  have hRA_ub := prop_S4_d_eff3_bayesRisk_le C P hK hdeff hc_nn (le_of_lt hpj) (le_of_lt hpj1) hpjK
    (le_of_lt hpj) (le_of_lt hpj1) hqj0 (le_of_lt hqj1) hcpj
  have hRB_ub := prop_S4_d_eff3_bayesRisk_le C P hK hdeff hc_nn (le_of_lt hpj) (le_of_lt hpj1) hpjK
    (le_of_lt hvB0) (le_of_lt hvB1) hqj0 (le_of_lt hqj1) hcpj
  refine ⟨hRA_pos, hRB_pos, ?_⟩
  intro δ
  have habs := minimax_single_record_two_law
    (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)))
    (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))
    yStar C.zeroClass (mul_pos ha'_pos hp2_pos) (mul_pos hb'_pos hp2_pos) hA_gap hB_gap δ
  have hden_pos : 0 < B_eff * p j ^ 2 := mul_pos hB_pos hp2_pos
  have hrat_eq : a' * b' / ((a' + b') * B_eff) =
      ((a' * p j ^ 2) * (b' * p j ^ 2) / (a' * p j ^ 2 + b' * p j ^ 2)) / (B_eff * p j ^ 2) := by
    field_simp [ne_of_gt hp2_pos, ne_of_gt hB_pos, ne_of_gt (add_pos ha'_pos hb'_pos)]
  have hmax_div :
      max (risk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) δ -
            bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))))
          (risk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) δ -
            bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))) /
        (B_eff * p j ^ 2) ≤
      max ((risk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) δ -
            bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)))) /
            bayesRisk (combinedJointMass C P K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))))
          ((risk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j))) δ -
            bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))) /
            bayesRisk (combinedJointMass C P K (p j) vB (q j) (linearPairsStepProb edges c (p j)))) := by
    rw [div_le_iff₀ hden_pos, max_le_iff]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hden_pos))
      rw [div_mul_eq_mul_div, le_div_iff₀ hRA_pos]
      exact mul_le_mul_of_nonneg_left hRA_ub (sub_nonneg.mpr (bayesRisk_le_risk _ δ))
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hden_pos))
      rw [div_mul_eq_mul_div, le_div_iff₀ hRB_pos]
      exact mul_le_mul_of_nonneg_left hRB_ub (sub_nonneg.mpr (bayesRisk_le_risk _ δ))
  have hdiv_ge := le_trans (hrat_eq ▸ div_le_div_of_nonneg_right habs (le_of_lt hden_pos)) hmax_div
  have hdist : dist (a', b') (a, b) < δ0 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |a' - a| = 2 * η := by
      dsimp only [a']; rw [show a - 2 * η - a = -(2 * η) by ring, abs_neg, abs_of_pos (by positivity)]
    have h2 : |b' - b| = 2 * η := by
      dsimp only [b']; rw [show b - 2 * η - b = -(2 * η) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [h1, h2, max_self]; linarith only [hη_le_d4, hδ0_pos]
  have hclose := Real.dist_eq _ _ ▸ hδ0 hdist
  linarith only [(abs_lt.mp hclose).1, hdiv_ge]

/-! ### 3. Proposition S4(ii) — Distance-reducing linear pairs (`d_eff = 2`): original `O(p²)` witness collapse -/

/-- A sole nonempty round produces only zero or the terminal syndrome.
If both differ from the required intermediate syndrome, every round
needs a readout discrepancy. -/
theorem single_round_flip_floor {K : ℕ} (Z : Fin n → Fin (K+1) → Bool)
    (t₀ : Fin (K+1)) (hs : ∀ t, t ≠ t₀ → roundSupp Z t = ∅)
    (ht : C.syndrome (terminalErr Z) = C.syndrome P.R)
    (hn : C.syndrome P.S₁ ≠ fun _ => false)
    (hr : C.syndrome P.S₁ ≠ C.syndrome P.R) :
    K ≤ interFlipCount (cumSyndromeRecord C Z) (noisyWitnessRecord C P K) := by
  calc
    K = ∑ _ : Fin K, 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      apply (flipCount_pos_iff _ _).mpr
      rw [noisyWitnessRecord,if_neg (Fin.castSucc_ne_last j),cumSyndromeRecord]
      by_cases h : t₀ ≤ j.castSucc
      · have he : cumErr Z j.castSucc = terminalErr Z := by
          ext i
          unfold cumErr terminalErr totalSymmDiff
          have eq : ((Finset.univ.filter fun t => t ≤ j.castSucc).filter
              (fun t => i ∈ roundSupp Z t)) = Finset.univ.filter fun t => i ∈ roundSupp Z t := by
            ext t
            by_cases e : t = t₀
            · simp [e,h]
            · simp [hs t e]
          simp only [Finset.mem_filter,eq]
        rw [he,ht]
        exact Ne.symm hr
      · have he : cumErr Z j.castSucc = ∅ := by
          ext i
          unfold cumErr totalSymmDiff
          have eq : ((Finset.univ.filter fun t => t ≤ j.castSucc).filter
              (fun t => i ∈ roundSupp Z t)) = ∅ := by
            ext t
            by_cases e : t = t₀
            · simp [e,h]
            · simp [hs t e]
          simp [eq]
        rw [he,(C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty]
        exact Ne.symm hn

set_option maxHeartbeats 900000 in
/-- Proposition S1(ii). The constants are uniform over all recurrence
sequences eventually bounded away from one, in particular v_A = p.
Expose both the risk scale and the witness mass before normalization. -/
theorem linearPairs_collapse_rate {K : ℕ} (hK : 2 ≤ K)
    (hm1 : C.halfDist = 1)
    {edges : Finset (Finset (Fin n))} (_hpair : ∀ e ∈ edges, e.card = 2)
    {c : Finset (Fin n) → ℝ} (hc_nn : ∀ e ∈ edges, 0 ≤ c e)
    {u₃ : Fin n} {e₀ : Finset (Fin n)} (he₀ : e₀ ∈ edges) (hce₀ : 0 < c e₀)
    (hL'_ker : C.inKer (symmDiff e₀ {u₃})) (hL'_not : symmDiff e₀ {u₃} ∉ C.stabX)
    {v : ℕ → ℝ} {V : ℝ} (hV : V < 1) (hv : ∀ᶠ j in atTop, v j ∈ Set.Icc (0:ℝ) V)
    {p q : ℕ → ℝ} (hp_pos : ∀ᶠ j in atTop, 0 < p j) (hp_zero : Tendsto p atTop (𝓝 0))
    (hq_nn : ∀ᶠ j in atTop, 0 ≤ q j) (hq_zero : Tendsto q atTop (𝓝 0)) :
    ∃ d B : ℝ, 0 < d ∧ ∀ᶠ j in atTop,
      let W := combinedJointMass C P K (p j) (v j) (q j) (linearPairsStepProb edges c (p j))
      d*p j ≤ bayesRisk W ∧ bayesRisk W ≤ B*p j ∧
      (∑ ℓ, W (noisyWitnessRecord C P K) ℓ) ≤ B*((p j)^2 + p j*(q j)^K) ∧
      ∀ δ, recordExcessRisk W δ (noisyWitnessRecord C P K) / bayesRisk W ≤
        B * (p j + (q j)^K) / d := by
  classical
  let yStar := noisyWitnessRecord C P K
  let sStar : Fin r → Bool := C.syndrome {u₃}
  let yLin : Fin (K + 1) → Fin r → Bool := fun t => if t = Fin.last K then sStar else fun _ => false
  have h0ne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have he₀_syn : C.syndrome e₀ = sStar := (C.syndrome_eq_iff_symmDiff_inKer _ _).mpr hL'_ker
  have hker_u3 : C.inKer (symmDiff {u₃} (noisyRefCorr C P K yLin)) :=
    noisyRefCorr_syndrome_compat C P (by simp [yLin, sStar])
  have hker_e0 : C.inKer (symmDiff e₀ (noisyRefCorr C P K yLin)) :=
    noisyRefCorr_syndrome_compat C P (by simp [yLin, he₀_syn])
  let ℓ_single : C.LogicalClass := C.classOf _ hker_u3
  let ℓ_pair : C.LogicalClass := C.classOf _ hker_e0
  have hℓ_ne : ℓ_pair ≠ ℓ_single := by
    intro heq
    have hst := (C.classOf_eq_iff hker_e0 hker_u3).mp heq
    rw [symmDiff_cancel_right_both] at hst; exact hL'_not hst
  -- 1. Lower bound `bayesRisk ≥ c_lb * p j` using the two canonical histories `(Z_u3, ζ0)` and `(Z0, ζ_e0)` on `yLin`!
  let Z_u3 : Fin n → Fin (K + 1) → Bool := fun i t => decide (i = u₃ ∧ t = Fin.last K)
  let Z0 : Fin n → Fin (K + 1) → Bool := fun _ _ => false
  let ζ0 : Fin (K + 1) → Finset (Fin n) := fun _ => ∅
  let ζ_e0 : Fin (K + 1) → Finset (Fin n) := fun t => if t = Fin.last K then e₀ else ∅
  have hZu3_adm : isCSSDeadTimeTraj Z_u3 := fun i => by
    by_cases hi : i = u₃
    · subst hi; refine Or.inr (Or.inl ?_)
      have hws : wordSupport (Z_u3 i) = {Fin.last K} := by ext t; simp [wordSupport, Z_u3]
      rw [hws, Finset.card_singleton]
    · exact Or.inl (by ext t; simp [wordSupport, Z_u3, hi])
  have hZ0_adm : isCSSDeadTimeTraj Z0 := fun _ => Or.inl (by ext t; simp [wordSupport, Z0])
  have hZu3_te : terminalErr (totalTraj Z_u3 ζ0) = {u₃} := by
    have htot : totalTraj Z_u3 ζ0 = Z_u3 := by funext i t; simp [totalTraj, ζ0]
    rw [htot]; ext i; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    have hf : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ roundSupp Z_u3 t) =
        if i = u₃ then {Fin.last K} else ∅ := by
      ext t; by_cases ht : t = Fin.last K <;> by_cases hi : i = u₃ <;> simp [roundSupp, Z_u3, ht, hi]
    rw [hf]; by_cases hi : i = u₃ <;> simp [hi]
  have hZe0_te : terminalErr (totalTraj Z0 ζ_e0) = e₀ := by
    ext i; simp only [terminalErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    have hr : ∀ t, roundSupp (totalTraj Z0 ζ_e0) t = if t = Fin.last K then e₀ else ∅ := by
      intro t; rw [roundSupp_totalTraj]
      have : roundSupp Z0 t = ∅ := by ext j; simp [roundSupp, Z0]
      rw [this, symmDiff_empty_left]
    have hf : (Finset.univ.filter fun t : Fin (K + 1) => i ∈ roundSupp (totalTraj Z0 ζ_e0) t) =
        if i ∈ e₀ then {Fin.last K} else ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hr t]; by_cases ht : t = Fin.last K <;> by_cases hi : i ∈ e₀ <;> simp [ht, hi]
    rw [hf]; by_cases hi : i ∈ e₀ <;> simp [hi]
  have hZu3_fl : interFlipCount (cumSyndromeRecord C (totalTraj Z_u3 ζ0)) yLin = 0 := by
    rw [interFlipCount_eq_zero_iff]; intro t
    have hne := Fin.castSucc_ne_last t
    have hcum : cumErr (totalTraj Z_u3 ζ0) t.castSucc = ∅ := by
      have htot : totalTraj Z_u3 ζ0 = Z_u3 := by funext i τ; simp [totalTraj, ζ0]
      rw [htot]; ext i; simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      have hf : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.castSucc).filter
          fun τ => i ∈ roundSupp Z_u3 τ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro τ hτ
        have hle := (Finset.mem_filter.mp hτ).2
        have hτL : τ ≠ Fin.last K := by
          intro hL; rw [hL] at hle; have := Fin.le_iff_val_le_val.mp hle
          simp only [Fin.val_last, Fin.val_castSucc] at this; omega
        simp [roundSupp, Z_u3, hτL]
      rw [hf]; simp
    simp only [cumSyndromeRecord, hcum, yLin, if_neg hne]
    exact (C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty
  have hZe0_fl : interFlipCount (cumSyndromeRecord C (totalTraj Z0 ζ_e0)) yLin = 0 := by
    rw [interFlipCount_eq_zero_iff]; intro t
    have hne := Fin.castSucc_ne_last t
    have hcum : cumErr (totalTraj Z0 ζ_e0) t.castSucc = ∅ := by
      ext i; simp only [cumErr, totalSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      have hf : ((Finset.univ.filter fun τ : Fin (K + 1) => τ ≤ t.castSucc).filter
          fun τ => i ∈ roundSupp (totalTraj Z0 ζ_e0) τ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro τ hτ
        have hle := (Finset.mem_filter.mp hτ).2
        have hτL : τ ≠ Fin.last K := by
          intro hL; rw [hL] at hle; have := Fin.le_iff_val_le_val.mp hle
          simp only [Fin.val_last, Fin.val_castSucc] at this; omega
        rw [roundSupp_totalTraj]
        have : roundSupp Z0 τ = ∅ := by ext j; simp [roundSupp, Z0]
        rw [this, symmDiff_empty_left]; simp [ζ_e0, hτL]
      rw [hf]; simp
    simp only [cumSyndromeRecord, hcum, yLin, if_neg hne]
    exact (C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty
  -- 2. Upper bound on total probability of `yStar`: `≤ C_wit * (p² + p q^K)`
  set C_bg : ℝ := ∑ F ∈ edges.powerset, ∏ e ∈ F, c e
  have hC1 : 1 ≤ C_bg := by
    have hpt : (∏ e ∈ (∅ : Finset (Finset (Fin n))), c e) = 1 := by simp
    rw [← hpt]
    exact Finset.single_le_sum (f := fun F => ∏ e ∈ F, c e)
      (fun F hF => Finset.prod_nonneg fun e he => hc_nn e (Finset.mem_powerset.mp hF he))
      (Finset.empty_mem_powerset edges)
  have hC_pos : 0 < C_bg := lt_of_lt_of_le zero_lt_one hC1
  set C_wit : ℝ := (Fintype.card ((Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n))) : ℝ) *
    C_bg ^ (K + 1)
  have hS1_ne0 : C.syndrome P.S₁ ≠ fun _ => false := fun hz =>
    C.no_weight_one_ker ((C.inKer_iff_syndrome_zero _).mpr hz) (by rw [P.card_S₁, hm1])
  have hR_ne0 : C.syndrome P.R ≠ fun _ => false := fun hz =>
    C.no_weight_one_ker ((C.inKer_iff_syndrome_zero _).mpr hz) (by rw [P.card_R, hm1])
  have hS1_ne_R : C.syndrome P.S₁ ≠ C.syndrome P.R := by
    intro h
    have hker : C.inKer (symmDiff P.S₁ P.R) := (C.syndrome_eq_iff_symmDiff_inKer _ _).mp h
    have hS2_eq : symmDiff C.minLogical (symmDiff P.S₁ P.R) = P.S₂ := by
      have hdj : Disjoint (P.S₁ ∪ P.R) P.S₂ := Finset.disjoint_union_left.mpr ⟨P.disj_12, P.disj_2R.symm⟩
      have hU : C.minLogical = (P.S₁ ∪ P.R) ∪ P.S₂ := by
        rw [← P.union_eq]; ext x; simp only [Finset.mem_union]; tauto
      rw [hU, ← symmDiff_eq_union_of_disjoint hdj, ← symmDiff_eq_union_of_disjoint P.disj_1R]
      rw [symmDiff_comm (symmDiff P.S₁ P.R) P.S₂, symmDiff_symmDiff_cancel_right]
    exact C.no_weight_one_ker (hS2_eq ▸ C.inKer_symmDiff C.minLogical_inKer hker) P.card_S₂
  have hyStar_mass_le : ∀ {v p' q' : ℝ}, 0 ≤ v → v < 1 → 0 < p' → p' ≤ 1 → ((K : ℝ) + 1) * p' ≤ 1 →
      0 ≤ q' → q' ≤ 1 → (∀ e ∈ edges, c e * p' ≤ 1) →
      ∑ ℓ : C.LogicalClass, combinedJointMass C P K p' v q' (linearPairsStepProb edges c p') yStar ℓ ≤
        C_wit * (p' ^ 2 + p' * q'^K) := by
    intro v p' q' hv0 hv1 hp'0 hp'1 hp'K hq'0 hq'1 hcp1
    have hstep_nn := linearPairsStepProb_nonneg (le_of_lt hp'0) hc_nn hcp1
    unfold combinedJointMass
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)),
          C_bg ^ (K + 1) * (p' ^ 2 + p' * q'^K) := by
          refine Finset.sum_le_sum fun Zζ _ => ?_
          by_cases hsyn : C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = yStar (Fin.last K)
          · cases hcls : cssTrajClass C (noisyRefCorr C P K yStar) (totalTraj Zζ.1 Zζ.2) with
            | none =>
              rw [Finset.sum_eq_zero fun ℓ _ => by simp]; positivity
            | some ℓ₀ =>
              rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne => by simp [Ne.symm hne])
                (fun h => absurd (Finset.mem_univ ℓ₀) h)]
              rw [if_pos ⟨hsyn, rfl⟩]
              dsimp only [yStar] at hsyn; rw [noisyWitnessRecord_last] at hsyn
              by_cases hadm : isCSSDeadTimeTraj Zζ.1
              · set degSum := ∑ t : Fin (K + 1), if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2
                have hmw := multiWordProb_cssDeadTime_le_pow hK (le_of_lt hp'0) hp'K hv0 (le_of_lt hv1) Zζ.1
                have hmw_nn := multiWordProb_cssDeadTime_nonneg hK (le_of_lt hp'0) hp'K hv0 (le_of_lt hv1) Zζ.1
                have hbg := linearPairs_bgSeqProb_le hc_nn (le_of_lt hp'0) hp'1 hcp1 Zζ.2
                have hbg_nn : 0 ≤ bgSeqProb (linearPairsStepProb edges c p') Zζ.2 :=
                  Finset.prod_nonneg fun _ _ => hstep_nn _
                have hro_nn := noisyReadoutProb_nonneg hq'0 hq'1 (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar
                have hro1 := noisyReadoutProb_le_one hq'0 hq'1 (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar
                have hprod : multiWordProb p' (cssDeadTimeRet K v) Zζ.1 * bgSeqProb (linearPairsStepProb edges c p') Zζ.2 ≤
                    C_bg ^ (K + 1) * p' ^ (trajWeight Zζ.1 + degSum) := by
                  have h1 := mul_le_mul hmw hbg hbg_nn (pow_nonneg (le_of_lt hp'0) _)
                  have h2 : p' ^ trajWeight Zζ.1 * (C_bg ^ (K + 1) * p' ^ degSum) =
                      C_bg ^ (K + 1) * p' ^ (trajWeight Zζ.1 + degSum) := by rw [pow_add]; ring
                  rwa [h2] at h1
                have hpos1 : 1 ≤ trajWeight Zζ.1 + degSum := by
                  by_contra h0
                  have hw0 : trajWeight Zζ.1 = 0 := by omega
                  have hd0 : degSum = 0 := by omega
                  have hζ0 : ∀ t, Zζ.2 t = ∅ := by
                    intro t; by_contra hne
                    have h1 : (if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2) ≤ degSum :=
                      Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                    split_ifs at h1 <;> omega
                  have hcard := card_terminalErr_totalTraj_le hK hadm Zζ.2
                  have hbg0 : bgWeight Zζ.2 = 0 := Finset.sum_eq_zero fun t _ => by simp [hζ0 t]
                  have hemp : terminalErr (totalTraj Zζ.1 Zζ.2) = ∅ := Finset.card_eq_zero.mp (by omega)
                  rw [hemp] at hsyn
                  exact hR_ne0 (hsyn.symm.trans ((C.inKer_iff_syndrome_zero ∅).mp C.inKer_empty))
                by_cases hge2 : 2 ≤ trajWeight Zζ.1 + degSum
                · have hnum := le_trans (mul_le_of_le_one_right (mul_nonneg hmw_nn hbg_nn) hro1)
                    (le_trans hprod (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (le_of_lt hp'0) hp'1 hge2)
                      (pow_nonneg (le_of_lt hC_pos) _)))
                  exact le_trans hnum (mul_le_mul_of_nonneg_left (by have := mul_nonneg (le_of_lt hp'0) (pow_nonneg hq'0 K); linarith only [this])
                    (pow_nonneg (le_of_lt hC_pos) _))
                · have heq1 : trajWeight Zζ.1 + degSum = 1 := by omega
                  have hfl1 : K ≤ interFlipCount (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar := by
                    rcases (by omega : (trajWeight Zζ.1 = 1 ∧ degSum = 0) ∨ (trajWeight Zζ.1 = 0 ∧ degSum = 1))
                      with ⟨hw1, hd0⟩ | ⟨hw0, hd1⟩
                    · have hζ0' : ∀ t, Zζ.2 t = ∅ := by
                        intro t; by_contra hne
                        have h1 : (if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2) ≤ degSum :=
                          Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                        split_ifs at h1 <;> omega
                      have htot : totalTraj Zζ.1 Zζ.2 = Zζ.1 := by funext i t; simp [totalTraj, hζ0' t]
                      rw [htot] at hsyn ⊢
                      have hm := (weightM_traj_structure C P hK hadm (hw1.trans hm1.symm) hsyn).2.2.2.2
                      exact le_trans (by simpa using Nat.mul_le_mul_left K (muMin_ge_one C P)) hm
                    · have hZr0 : ∀ t, roundSupp Zζ.1 t = ∅ := by
                        intro t
                        have hle : (roundSupp Zζ.1 t).card ≤ trajWeight Zζ.1 := by
                          unfold trajWeight
                          by_cases ht0 : t = 0
                          · subst ht0; exact le_trans (Finset.card_le_card Finset.subset_union_left) (Nat.le_add_right _ _)
                          · by_cases htL : t = Fin.last K
                            · subst htL; exact le_trans (Finset.card_le_card Finset.subset_union_right) (Nat.le_add_right _ _)
                            · exact le_trans (Finset.single_le_sum (f := fun τ => (roundSupp Zζ.1 τ).card)
                                (fun _ _ => Nat.zero_le _) (by simp [interiorRounds, ht0, htL])) (Nat.le_add_left _ _)
                        exact Finset.card_eq_zero.mp (by omega)
                      have hex : ∃ t₀ : Fin (K + 1), Zζ.2 t₀ ≠ ∅ ∧ ∀ t ≠ t₀, Zζ.2 t = ∅ := by
                        have hne_ex : ∃ t₀, Zζ.2 t₀ ≠ ∅ := by
                          by_contra h; push Not at h
                          have : degSum = 0 := Finset.sum_eq_zero fun t _ => by simp [h t]
                          omega
                        rcases hne_ex with ⟨t₀, ht₀⟩
                        refine ⟨t₀, ht₀, fun t hne => ?_⟩
                        by_contra htne
                        have h2 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin (K + 1))))
                          (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2) (Finset.mem_univ t₀)
                        have h3 : (if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2) ≤
                            ∑ τ ∈ Finset.univ.erase t₀, if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2 :=
                          Finset.single_le_sum (f := fun τ => if Zζ.2 τ = ∅ then 0 else if Zζ.2 τ ∈ edges then 1 else 2)
                            (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩)
                        have h4 : 1 ≤ if Zζ.2 t = ∅ then 0 else if Zζ.2 t ∈ edges then 1 else 2 := by
                          rw [if_neg htne]; split_ifs <;> omega
                        have h5 : 1 ≤ if Zζ.2 t₀ = ∅ then 0 else if Zζ.2 t₀ ∈ edges then 1 else 2 := by
                          rw [if_neg ht₀]; split_ifs <;> omega
                        dsimp only at h2; dsimp only [degSum] at hd1; omega
                      rcases hex with ⟨t₀, _, ht₀_uniq⟩
                      refine single_round_flip_floor C P _ t₀ ?_ hsyn hS1_ne0 hS1_ne_R
                      intro t ht
                      rw [roundSupp_totalTraj,hZr0,ht₀_uniq t ht,symmDiff_empty_left]
                  have hro_q : noisyReadoutProb q' (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) yStar ≤ q'^K := by
                    unfold noisyReadoutProb; split_ifs
                    · have h1 := pow_le_pow_of_le_one hq'0 hq'1 hfl1
                      exact le_trans (mul_le_of_le_one_right (pow_nonneg hq'0 _)
                        (pow_le_one₀ (sub_nonneg.mpr hq'1) (by linarith only [hq'0]))) h1
                    · exact pow_nonneg hq'0 K
                  rw [heq1, pow_one] at hprod
                  have hnum := mul_le_mul hprod hro_q hro_nn
                    (mul_nonneg (pow_nonneg (le_of_lt hC_pos) _) (le_of_lt hp'0))
                  have hle_sum : C_bg ^ (K + 1) * p' * q'^K ≤ C_bg ^ (K + 1) * (p' ^ 2 + p' * q'^K) := by
                    have h1 : p' * q'^K ≤ p' ^ 2 + p' * q'^K := by nlinarith only [sq_nonneg p']
                    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt hC_pos) (K + 1))
                    linarith only [h2]
                  exact le_trans hnum hle_sum
              · rw [multiWordProb_cssDeadTime_eq_zero_of_not_adm hK p' v hadm, zero_mul, zero_mul]; positivity
          · rw [Finset.sum_eq_zero fun ℓ _ => by simp [hsyn]]; positivity
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  set c_lb : ℝ := (1 / 2) * min (1 - V) (c e₀)
  have hclb_pos : 0 < c_lb := by
    have : 0 < 1 - V := sub_pos.mpr hV
    dsimp only [c_lb]; positivity
  have hbg0_tend : Tendsto (fun j => linearPairsStepProb edges c (p j) ∅) atTop (𝓝 1) := by
    have hlo : Tendsto (fun j => 1 - (∑ e ∈ edges, c e) * p j) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := ∑ e ∈ edges, c e)).mul hp_zero)
    have hcp_sm : ∀ᶠ j in atTop, ∀ e ∈ edges, c e * p j ≤ 1 := by
      have hsum_nn : 0 ≤ ∑ e ∈ edges, c e := Finset.sum_nonneg hc_nn
      have hp_bd : ∀ᶠ j in atTop, p j < 1 / (1 + ∑ e ∈ edges, c e) :=
        (tendsto_order.mp hp_zero).2 _ (by positivity)
      filter_upwards [hp_pos, hp_bd] with j hpj hbd
      intro e he
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + ∑ e' ∈ edges, c e')).mp hbd
      have hce := Finset.single_le_sum hc_nn he
      have h2 := mul_le_mul_of_nonneg_right (by linarith only [hce] : c e ≤ 1 + ∑ e' ∈ edges, c e') (le_of_lt hpj)
      linarith only [h1, h2]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [hp_pos, hcp_sm] with j hpj hcpj
      unfold linearPairsStepProb
      have hmem : (∅ : Finset (Finset (Fin n))) ∈ edges.powerset.filter (fun F => totalSymmDiff F id = ∅) := by
        simp [totalSymmDiff_empty]
      have hle := Finset.single_le_sum
        (f := fun F => (∏ e ∈ F, c e * p j) * (∏ e ∈ edges \ F, (1 - c e * p j)))
        (fun F hF => by
          have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
          exact mul_nonneg (Finset.prod_nonneg fun e he => mul_nonneg (hc_nn e (hFsub he)) (le_of_lt hpj))
            (Finset.prod_nonneg fun e he => sub_nonneg.mpr (hcpj e (Finset.mem_sdiff.mp he).1))) hmem
      simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty] at hle
      have hbern : ∀ s : Finset (Finset (Fin n)), (∀ e ∈ s, 0 ≤ c e * p j ∧ c e * p j ≤ 1) →
          1 - ∑ e ∈ s, c e * p j ≤ ∏ e ∈ s, (1 - c e * p j) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert e s hes ih =>
          intro hs; rw [Finset.sum_insert hes, Finset.prod_insert hes]
          have he := hs e (Finset.mem_insert_self e s)
          have ih' := ih fun e' he' => hs e' (Finset.mem_insert_of_mem he')
          have hsn : 0 ≤ ∑ e' ∈ s, c e' * p j := Finset.sum_nonneg fun e' he' => (hs e' (Finset.mem_insert_of_mem he')).1
          nlinarith only [he.1, he.2, ih', hsn]
      have hb := hbern edges (fun e he => ⟨mul_nonneg (hc_nn e he) (le_of_lt hpj), hcpj e he⟩)
      rw [← Finset.sum_mul] at hb; linarith only [hle, hb]
    · filter_upwards [hp_pos, hcp_sm] with j hpj hcpj
      exact linearPairsStepProb_le_one hc_nn (le_of_lt hpj) hcpj ∅
  have hfac_gt : ∀ᶠ j in atTop,
      (1 / 2 : ℝ) < (1 - ((K : ℝ) + 1) * p j) ^ n * (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) *
        (1 - q j) ^ (K * r) * (∏ e' ∈ edges.erase e₀, (1 - c e' * p j)) := by
    have ht : Tendsto (fun j =>
        (1 - ((K : ℝ) + 1) * p j) ^ n * (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) *
          (1 - q j) ^ (K * r) * (∏ e' ∈ edges.erase e₀, (1 - c e' * p j))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun j => (1 - ((K : ℝ) + 1) * p j) ^ n) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (K : ℝ) + 1)).mul hp_zero)).pow n
      have h2 := hbg0_tend.pow (K + 1); simp only [one_pow] at h2
      have h3 : Tendsto (fun j => (1 - q j) ^ (K * r)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_zero).pow (K * r)
      have h4 : Tendsto (fun j => ∏ e' ∈ edges.erase e₀, (1 - c e' * p j)) atTop (𝓝 1) := by
        simpa using tendsto_finsetProd (edges.erase e₀) fun e' _ =>
          ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := c e')).mul hp_zero))
      simpa using ((h1.mul h2).mul h3).mul h4
    exact (tendsto_order.mp ht).1 (1 / 2) (by norm_num)
  have hsm : ∀ᶠ j in atTop, p j ≤ 1 ∧ ((K : ℝ) + 1) * p j ≤ 1 ∧ q j ≤ 1 ∧ (∀ e ∈ edges, c e * p j ≤ 1) := by
    have h1 : ∀ᶠ j in atTop, p j < 1 / ((K : ℝ) + 1) := (tendsto_order.mp hp_zero).2 _ (by positivity)
    have h2 : ∀ᶠ j in atTop, p j < 1 / (1 + ∑ e ∈ edges, c e) :=
      (tendsto_order.mp hp_zero).2 _ (by have := Finset.sum_nonneg hc_nn; positivity)
    have h3 : ∀ᶠ j in atTop, q j < 1 := (tendsto_order.mp hq_zero).2 1 (by norm_num)
    filter_upwards [hp_pos, h1, h2, h3] with j hpj hj1 hj2 hj3
    have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ K + 1)
    have h1' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mp hj1
    have h2' := (lt_div_iff₀ (by have := Finset.sum_nonneg hc_nn; positivity :
      (0 : ℝ) < 1 + ∑ e ∈ edges, c e)).mp hj2
    refine ⟨by nlinarith only [hpj, h1', hK1], by linarith only [h1'], le_of_lt hj3, fun e he => ?_⟩
    have hce := Finset.single_le_sum hc_nn he
    have := mul_le_mul_of_nonneg_right (by linarith only [hce] : c e ≤ 1 + ∑ e' ∈ edges, c e') (le_of_lt hpj)
    linarith only [this, h2']
  refine ⟨c_lb,C_wit,hclb_pos,?_⟩
  filter_upwards [hp_pos, hq_nn, hsm, hfac_gt, hv]
    with j hpj hqj0 ⟨hpj1, hpjK, hqj1, hcpj⟩ hfac hvj
  let v := v j
  have hv0 : 0 ≤ v := hvj.1
  have hv1 : v < 1 := hvj.2.trans_lt hV
  set W := combinedJointMass C P K (p j) v (q j) (linearPairsStepProb edges c (p j))
  have hW_nn := combinedJointMass_nonneg C P hK (le_of_lt hpj) hpjK hv0 (le_of_lt hv1) hqj0 hqj1
    (linearPairsStepProb_nonneg (le_of_lt hpj) hc_nn hcpj)
  have hstep_nn := linearPairsStepProb_nonneg (le_of_lt hpj) hc_nn hcpj
  have ha0 : 0 ≤ 1 - ((K : ℝ) + 1) * p j := by linarith only [hpjK]
  have hbg0_nn : 0 ≤ linearPairsStepProb edges c (p j) ∅ := hstep_nn ∅
  have hbg0_le1 : linearPairsStepProb edges c (p j) ∅ ≤ 1 := linearPairsStepProb_le_one hc_nn (le_of_lt hpj) hcpj ∅
  have hpe_le1 : ∏ e' ∈ edges.erase e₀, (1 - c e' * p j) ≤ 1 :=
    Finset.prod_le_one (fun e' he' => sub_nonneg.mpr (hcpj e' (Finset.mem_erase.mp he').2))
      (fun e' he' => by linarith only [mul_nonneg (hc_nn e' (Finset.mem_erase.mp he').2) (le_of_lt hpj)])
  -- Lower bound `W yLin ℓ_single ≥ c_lb * p j` and `W yLin ℓ_pair ≥ c_lb * p j`!
  have hW_s : c_lb * p j ≤ W yLin ℓ_single := by
    dsimp only [W]; unfold combinedJointMass; rw [Finset.sum_filter]
    refine le_trans ?_ (Finset.single_le_sum (s := Finset.univ) (a := (Z_u3, ζ0)) (fun Zζ _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hpj) hpjK hv0 (le_of_lt hv1) Zζ.1)
          (Finset.prod_nonneg fun _ _ => hstep_nn _)) (noisyReadoutProb_nonneg hqj0 hqj1 _ _)
      · exact le_rfl) (Finset.mem_univ _))
    have hcond : C.syndrome (terminalErr (totalTraj Z_u3 ζ0)) = yLin (Fin.last K) ∧
        cssTrajClass C (noisyRefCorr C P K yLin) (totalTraj Z_u3 ζ0) = some ℓ_single := by
      refine ⟨by rw [hZu3_te]; simp [yLin, sStar], ?_⟩
      unfold cssTrajClass; rw [hZu3_te, dif_pos hker_u3]
    rw [if_pos hcond]
    obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK (p j) v hZu3_adm
    have hr : ∀ t, roundSupp Z_u3 t = if t = Fin.last K then {u₃} else ∅ := fun t => by
      ext i; by_cases ht : t = Fin.last K <;> simp [roundSupp, Z_u3, ht]
    have hint0 : ∑ t ∈ interiorRounds K, (roundSupp Z_u3 t).card = 0 :=
      Finset.sum_eq_zero fun t ht => by simp [hr t, (Finset.mem_filter.mp ht).2.2]
    rw [hex, hr 0, hr (Fin.last K), if_neg h0ne, if_pos rfl, hint0]
    simp only [Finset.empty_union, Finset.card_singleton, add_zero, pow_one, symmDiff_empty_left,
      Finset.empty_inter, Finset.card_empty, pow_zero, mul_one]
    have hbg0 : bgSeqProb (linearPairsStepProb edges c (p j)) ζ0 = (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) := by
      unfold bgSeqProb; simp [ζ0]
    have hro : noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Z_u3 ζ0)) yLin = (1 - q j) ^ (K * r) := by
      unfold noisyReadoutProb; rw [if_pos (by rw [cumSyndromeRecord_last, hZu3_te]; simp [yLin, sStar]),
        hZu3_fl, pow_zero, one_mul, Nat.sub_zero]
    rw [hbg0, hro]
    have hKp_nn : 0 ≤ ((K : ℝ) + 1) * p j := by positivity
    have hpv_nn : 0 ≤ p j * v := mul_nonneg (le_of_lt hpj) hv0
    have h1 : (1 - ((K : ℝ) + 1) * p j) ^ n ≤ (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - 1) :=
      le_trans (pow_le_pow_of_le_one ha0 (by linarith only [hKp_nn]) (Nat.sub_le n 1))
        (pow_le_pow_left₀ ha0 (by linarith only [hpv_nn]) _)
    have h2 : (1 / 2 : ℝ) ≤ (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - 1) *
        (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) * (1 - q j) ^ (K * r) := by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg hbg0_nn (K + 1)))
        (pow_nonneg (sub_nonneg.mpr hqj1) (K * r))
      have hle' := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (pow_nonneg ha0 n) (pow_nonneg hbg0_nn (K + 1)))
        (pow_nonneg (sub_nonneg.mpr hqj1) (K * r))) hpe_le1
      linarith only [hfac, hle', hmul]
    have hclb_le : c_lb ≤ (1 / 2) * (1 - v) := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (sub_le_sub_left hvj.2 1)) (by norm_num)
    have h3 : c_lb * p j ≤ ((1 / 2) * (1 - v)) * p j := mul_le_mul_of_nonneg_right hclb_le (le_of_lt hpj)
    have h4 : ((1 / 2) * (1 - v)) * p j ≤ p j * (1 - ((K : ℝ) + 1) * p j + p j * v) ^ (n - 1) * (1 - v) *
        (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) * (1 - q j) ^ (K * r) := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_of_lt hpj) (sub_nonneg.mpr (le_of_lt hv1)))
      linarith only [this]
    linarith only [h3, h4]
  have hW_p : c_lb * p j ≤ W yLin ℓ_pair := by
    dsimp only [W]; unfold combinedJointMass; rw [Finset.sum_filter]
    refine le_trans ?_ (Finset.single_le_sum (s := Finset.univ) (a := (Z0, ζ_e0)) (fun Zζ _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (multiWordProb_cssDeadTime_nonneg hK (le_of_lt hpj) hpjK hv0 (le_of_lt hv1) Zζ.1)
          (Finset.prod_nonneg fun _ _ => hstep_nn _)) (noisyReadoutProb_nonneg hqj0 hqj1 _ _)
      · exact le_rfl) (Finset.mem_univ _))
    have hcond : C.syndrome (terminalErr (totalTraj Z0 ζ_e0)) = yLin (Fin.last K) ∧
        cssTrajClass C (noisyRefCorr C P K yLin) (totalTraj Z0 ζ_e0) = some ℓ_pair := by
      refine ⟨by rw [hZe0_te, he₀_syn]; simp [yLin], ?_⟩
      unfold cssTrajClass; rw [hZe0_te, dif_pos hker_e0]
    rw [if_pos hcond]
    obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK (p j) v hZ0_adm
    have hr0 : ∀ t, roundSupp Z0 t = ∅ := fun t => by ext i; simp [roundSupp, Z0]
    simp only [hr0, Finset.empty_union, Finset.card_empty, Finset.sum_const_zero, add_zero, Nat.sub_zero,
      Finset.empty_inter, symmDiff_empty_left, pow_zero, mul_one, one_mul] at hex
    rw [hex]
    have hbg_e0 : (linearPairsStepProb edges c (p j) ∅) ^ K *
        (c e₀ * p j * ∏ e' ∈ edges.erase e₀, (1 - c e' * p j)) ≤
        bgSeqProb (linearPairsStepProb edges c (p j)) ζ_e0 := by
      unfold bgSeqProb
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last K))]
      have hrest : ∏ t ∈ Finset.univ.erase (Fin.last K), linearPairsStepProb edges c (p j) (ζ_e0 t) =
          (linearPairsStepProb edges c (p j) ∅) ^ K := by
        have hc : ∀ t ∈ Finset.univ.erase (Fin.last K), linearPairsStepProb edges c (p j) (ζ_e0 t) =
            linearPairsStepProb edges c (p j) ∅ := fun t ht => by simp [ζ_e0, (Finset.mem_erase.mp ht).1]
        rw [Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]; simp
      have hlast : c e₀ * p j * (∏ e' ∈ edges.erase e₀, (1 - c e' * p j)) ≤
          linearPairsStepProb edges c (p j) (ζ_e0 (Fin.last K)) := by
        simp only [ζ_e0, ↓reduceIte]; unfold linearPairsStepProb
        have hsmem : ({e₀} : Finset (Finset (Fin n))) ∈ edges.powerset.filter (fun F => totalSymmDiff F id = e₀) := by
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
          refine ⟨he₀, totalSymmDiff_singleton e₀⟩
        have hle := Finset.single_le_sum
          (f := fun F => (∏ e' ∈ F, c e' * p j) * (∏ e' ∈ edges \ F, (1 - c e' * p j)))
          (fun F hF => by
            have hFsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
            exact mul_nonneg (Finset.prod_nonneg fun e' he' => mul_nonneg (hc_nn e' (hFsub he')) (le_of_lt hpj))
              (Finset.prod_nonneg fun e' he' => sub_nonneg.mpr (hcpj e' (Finset.mem_sdiff.mp he').1))) hsmem
        dsimp only at hle
        rwa [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase] at hle
      rw [hrest, mul_comm ((linearPairsStepProb edges c (p j) ∅) ^ K)]
      exact mul_le_mul_of_nonneg_right hlast (pow_nonneg hbg0_nn K)
    have hro : noisyReadoutProb (q j) (cumSyndromeRecord C (totalTraj Z0 ζ_e0)) yLin = (1 - q j) ^ (K * r) := by
      unfold noisyReadoutProb; rw [if_pos (by rw [cumSyndromeRecord_last, hZe0_te, he₀_syn]; simp [yLin]),
        hZe0_fl, pow_zero, one_mul, Nat.sub_zero]
    rw [hro]
    have h1 : (1 - ((K : ℝ) + 1) * p j) ^ n ≤ (1 - ((K : ℝ) + 1) * p j + p j * v) ^ n :=
      pow_le_pow_left₀ ha0 (by have := mul_nonneg (le_of_lt hpj) hv0; linarith only [this]) n
    have h2 : (linearPairsStepProb edges c (p j) ∅) ^ (K + 1) ≤ (linearPairsStepProb edges c (p j) ∅) ^ K :=
      pow_le_pow_of_le_one hbg0_nn hbg0_le1 (Nat.le_succ K)
    have h3 : (1 / 2 : ℝ) ≤ (1 - ((K : ℝ) + 1) * p j + p j * v) ^ n *
        (linearPairsStepProb edges c (p j) ∅) ^ K * (1 - q j) ^ (K * r) *
        (∏ e' ∈ edges.erase e₀, (1 - c e' * p j)) := by
      have ha_mul := mul_le_mul h1 h2 (pow_nonneg hbg0_nn (K + 1))
        (pow_nonneg (by have := mul_nonneg (le_of_lt hpj) hv0; linarith only [ha0, this]) n)
      have hpe_nn : 0 ≤ ∏ e' ∈ edges.erase e₀, (1 - c e' * p j) :=
        Finset.prod_nonneg fun e' he' => sub_nonneg.mpr (hcpj e' (Finset.mem_erase.mp he').2)
      have hb_mul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ha_mul (pow_nonneg (sub_nonneg.mpr hqj1) (K * r))) hpe_nn
      linarith only [hfac, hb_mul]
    have hstep1 : c_lb * p j ≤ (1 - ((K : ℝ) + 1) * p j + p j * v) ^ n *
        ((linearPairsStepProb edges c (p j) ∅) ^ K * (c e₀ * p j * ∏ e' ∈ edges.erase e₀, (1 - c e' * p j))) *
        (1 - q j) ^ (K * r) := by
      have hclb_le : c_lb ≤ (1 / 2) * c e₀ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      have h3' := mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_of_lt hce₀) (le_of_lt hpj))
      have h4 := mul_le_mul_of_nonneg_right hclb_le (le_of_lt hpj)
      linarith only [h3', h4]
    have ha0v : 0 ≤ 1 - ((K : ℝ) + 1) * p j + p j * v := by
      have := mul_nonneg (le_of_lt hpj) hv0; linarith only [ha0, this]
    have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbg_e0 (pow_nonneg ha0v n))
      (pow_nonneg (sub_nonneg.mpr hqj1) (K * r))
    linarith only [hstep1, hstep2]
  -- Deduce `bayesRisk W ≥ c_lb * p j > 0`!
  have hbayes_lb : c_lb * p j ≤ bayesRisk W := by
    have hrec_nonneg : ∀ y : Fin (K + 1) → Fin r → Bool, 0 ≤ (∑ ℓ : C.LogicalClass, W y ℓ) - maxClassMass W y := by
      intro y
      obtain ⟨ℓ_m, hℓ_m⟩ := exists_eq_maxClassMass W y
      rw [← hℓ_m]
      have := Finset.single_le_sum (fun ℓ _ => hW_nn y ℓ) (Finset.mem_univ ℓ_m)
      linarith only [this]
    have hrec_le : (∑ ℓ : C.LogicalClass, W yLin ℓ) - maxClassMass W yLin ≤ bayesRisk W := by
      unfold bayesRisk
      exact Finset.single_le_sum (f := fun y => (∑ ℓ : C.LogicalClass, W y ℓ) - maxClassMass W y)
        (fun y _ => hrec_nonneg y) (Finset.mem_univ yLin)
    have hrec_ge : c_lb * p j ≤ (∑ ℓ : C.LogicalClass, W yLin ℓ) - maxClassMass W yLin := by
      have hpair_le : W yLin ℓ_single + W yLin ℓ_pair ≤ ∑ ℓ : C.LogicalClass, W yLin ℓ := by
        rw [← Finset.sum_pair hℓ_ne.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ℓ _ _ => hW_nn yLin ℓ
      obtain ⟨ℓ_max, hℓ_max⟩ := exists_eq_maxClassMass W yLin
      rw [← hℓ_max]
      by_cases hm : ℓ_max = ℓ_single
      · subst hm; linarith only [hpair_le, hW_p]
      · have h2 : W yLin ℓ_max + W yLin ℓ_single ≤ ∑ ℓ : C.LogicalClass, W yLin ℓ := by
          rw [← Finset.sum_pair hm]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ℓ _ _ => hW_nn yLin ℓ
        linarith only [h2, hW_s]
    linarith only [hrec_le, hrec_ge]
  refine ⟨hbayes_lb,linearPairs_bayesRisk_linear C P hK hc_nn hpj.le hpj1 hpjK hv0 hv1.le
    hqj0 hqj1 hcpj,hyStar_mass_le hv0 hv1 hpj hpj1 hpjK hqj0 hqj1 hcpj,?_⟩
  intro δ
  -- `recordExcessRisk W δ yStar ≤ ∑ ℓ, W yStar ℓ ≤ C_wit * (p² + p q^K)`
  have hrec_ub : recordExcessRisk W δ yStar ≤ C_wit * (p j ^ 2 + p j * (q j)^K) := by
    have h1 : recordExcessRisk W δ yStar ≤ ∑ ℓ : C.LogicalClass, W yStar ℓ := by
      unfold recordExcessRisk
      have hrew : (∑ ℓ : C.LogicalClass, (maxClassMass W yStar - W yStar ℓ) * δ.prob yStar ℓ) =
          maxClassMass W yStar - ∑ ℓ : C.LogicalClass, W yStar ℓ * δ.prob yStar ℓ := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, δ.sum_one, mul_one]
      rw [hrew]
      have hmax_le : maxClassMass W yStar ≤ ∑ ℓ : C.LogicalClass, W yStar ℓ := by
        obtain ⟨ℓ_m, hℓ_m⟩ := exists_eq_maxClassMass W yStar
        rw [← hℓ_m]; exact Finset.single_le_sum (fun ℓ _ => hW_nn yStar ℓ) (Finset.mem_univ ℓ_m)
      have hsum_nn : 0 ≤ ∑ ℓ : C.LogicalClass, W yStar ℓ * δ.prob yStar ℓ :=
        Finset.sum_nonneg fun ℓ _ => mul_nonneg (hW_nn yStar ℓ) (δ.nonneg yStar ℓ)
      linarith only [hmax_le, hsum_nn]
    exact le_trans h1 (hyStar_mass_le hv0 hv1 hpj hpj1 hpjK hqj0 hqj1 hcpj)
  have hdiv_le : recordExcessRisk W δ yStar / bayesRisk W ≤ C_wit * (p j + (q j)^K) / c_lb := by
    have h1 : recordExcessRisk W δ yStar / bayesRisk W ≤
        (C_wit * (p j ^ 2 + p j * (q j)^K)) / (c_lb * p j) := by
      have hrec_nn : 0 ≤ recordExcessRisk W δ yStar := recordExcessRisk_nonneg W δ yStar
      calc recordExcessRisk W δ yStar / bayesRisk W
          ≤ recordExcessRisk W δ yStar / (c_lb * p j) :=
            div_le_div_of_nonneg_left hrec_nn (mul_pos hclb_pos hpj) hbayes_lb
        _ ≤ (C_wit * (p j ^ 2 + p j * (q j)^K)) / (c_lb * p j) :=
            div_le_div_of_nonneg_right hrec_ub (le_of_lt (mul_pos hclb_pos hpj))
    have h2 : (C_wit * (p j ^ 2 + p j * (q j)^K)) / (c_lb * p j) = C_wit * (p j + (q j)^K) / c_lb := by
      rw [div_eq_div_iff (ne_of_gt (mul_pos hclb_pos hpj)) (ne_of_gt hclb_pos)]; ring
    linarith only [h1, h2]
  exact hdiv_le

/-- The fixed-recurrence limit, retaining the original public signature. -/
theorem prop_S4_distance_reducing_witness_collapse {K : ℕ} (hK : 2 ≤ K)
    (hm1 : C.halfDist = 1)
    {edges : Finset (Finset (Fin n))} (_hpair : ∀ e ∈ edges, e.card = 2)
    {c : Finset (Fin n) → ℝ} (hc_nn : ∀ e ∈ edges, 0 ≤ c e)
    {u₃ : Fin n} {e₀ : Finset (Fin n)} (he₀ : e₀ ∈ edges) (hce₀ : 0 < c e₀)
    (hL'_ker : C.inKer (symmDiff e₀ {u₃})) (hL'_not : symmDiff e₀ {u₃} ∉ C.stabX)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1)
    {p q : ℕ → ℝ} (hp_pos : ∀ᶠ j in atTop, 0 < p j) (hp_zero : Tendsto p atTop (𝓝 0))
    (hq_nn : ∀ᶠ j in atTop, 0 ≤ q j) (hq_zero : Tendsto q atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ j in atTop,
      0 < bayesRisk (combinedJointMass C P K (p j) v (q j) (linearPairsStepProb edges c (p j))) ∧
      ∀ δ : RandomizedDecoder (Fin (K + 1) → Fin r → Bool) C.LogicalClass,
        recordExcessRisk (combinedJointMass C P K (p j) v (q j) (linearPairsStepProb edges c (p j))) δ
            (noisyWitnessRecord C P K) /
          bayesRisk (combinedJointMass C P K (p j) v (q j) (linearPairsStepProb edges c (p j))) < ε := by
  obtain ⟨d,B,hd,h⟩ := linearPairs_collapse_rate C P hK hm1 _hpair hc_nn he₀ hce₀
    hL'_ker hL'_not (v := fun _ => v) hv1 (Eventually.of_forall fun _ => ⟨hv0,le_rfl⟩)
    hp_pos hp_zero hq_nn hq_zero
  intro ε hε
  have hz : Tendsto (fun j => B * (p j + (q j)^K) / d) atTop (𝓝 0) := by
    simpa [zero_pow (by omega : K ≠ 0)] using
      ((hp_zero.add (hq_zero.pow K)).const_mul B).div_const d
  filter_upwards [h,hp_pos,hz.eventually_lt_const hε] with j hj hp he
  exact ⟨(mul_pos hd hp).trans_le hj.1, fun δ => (hj.2.2.2 δ).trans_lt he⟩

end LinearCorrelatedPairsSection

/-! ### 4. Concrete `Rep [[3,1,3]]` order-`Θ(p)` counterexample (`p/6`, `p/3`, `2/(3K+1)`) -/

section Rep3LinearPairCounterexample

/-- Canonical witness partition `S₁ = {0}`, `S₂ = {1}`, `R = {2}` for `Rep [[3,1,3]]`. -/
def rep3WitnessPartition : rep3CSSCode.WitnessPartition where
  S₁ := {0}
  S₂ := {1}
  R := {2}
  card_S₁ := by decide
  card_S₂ := by decide
  card_R := by decide
  disj_12 := by decide
  disj_1R := by decide
  disj_2R := by decide
  union_eq := by decide

/-- **Proposition S4(iii) — Exact `Rep [[3,1,3]]` linear-pair counterexample**:
on `Rep [[3,1,3]]` with the distance-reducing pair `e₀ = {0, 1}` firing at rate `p / 2` (`c = 1/2`),
`v_A = p`, `v_B = 3/4`:
1. `prop_S4_distance_reducing_order_p_counterexample` applies directly (`M_single = 1`, `C_pair = 1/2`,
   `1/4 < 1/2 < 1`), guaranteeing a strictly positive limiting global relative minimax excess risk
   for EVERY `K ≥ 2` and EVERY `(p_j, q_j) → (0⁺, 0⁺)`.
2. Exact leading order-`p` minimax calculation:
   - single-record absolute excess-risk coefficient `a b / (a + b) = 1 / 6`,
   - two-boundary-record (`(0,…,0,s_*)` and `(s_*,…,s_*)`) absolute coefficient `1 / 3`,
   - exact two-record limiting Bayes risks `R_A* / p = (K + 1) / 2` and `R_B* / p = K / 2`,
   - exact two-record limiting relative minimax excess risk `2 / (3K + 1)` (attained at
     `t* = (K + 1) / (3K + 1)`, equal to `2 / 7` at `K = 2`). -/
theorem rep3_linear_pair_counterexample_exact {K : ℕ} (hK : 2 ≤ K) :
    let edges : Finset (Finset (Fin 3)) := {{0, 1}}
    let c : Finset (Fin 3) → ℝ := fun _ => 1 / 2
    -- Part 1: full asymptotic theorem on `rep3CSSCode`
    (∀ {p q : ℕ → ℝ}, (∀ᶠ j in atTop, 0 < p j) → Tendsto p atTop (𝓝 0) →
      (∀ᶠ j in atTop, 0 ≤ q j) → Tendsto q atTop (𝓝 0) →
      ∃ c_rel > 0, ∀ᶠ j in atTop,
        0 < bayesRisk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) ∧
        0 < bayesRisk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (3 / 4) (q j) (linearPairsStepProb edges c (p j))) ∧
        ∀ δ : RandomizedDecoder (Fin (K + 1) → Fin 2 → Bool) rep3CSSCode.LogicalClass,
          c_rel ≤
            max ((risk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) δ -
                  bayesRisk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)))) /
                  bayesRisk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))))
                ((risk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (3 / 4) (q j) (linearPairsStepProb edges c (p j))) δ -
                  bayesRisk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (3 / 4) (q j) (linearPairsStepProb edges c (p j)))) /
                  bayesRisk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (3 / 4) (q j) (linearPairsStepProb edges c (p j))))) ∧
    -- Part 2: exact single-record (`1/6`), two-record (`1/3`), and relative (`2/(3K+1)`) minimax formulas
    (((1 / 2 : ℝ) * (1 / 4) / (1 / 2 + 1 / 4) = 1 / 6) ∧
     (∀ t : ℝ, (1 / 3 : ℝ) ≤ max (1 * t) ((1 / 2 : ℝ) * (1 - t))) ∧
     (∀ t : ℝ, (2 : ℝ) / (3 * (K : ℝ) + 1) ≤
       max ((1 * t) / (((K : ℝ) + 1) / 2)) (((1 / 2 : ℝ) * (1 - t)) / ((K : ℝ) / 2))) ∧
     max ((1 * (((K : ℝ) + 1) / (3 * (K : ℝ) + 1))) / (((K : ℝ) + 1) / 2))
         (((1 / 2 : ℝ) * (1 - (((K : ℝ) + 1) / (3 * (K : ℝ) + 1)))) / ((K : ℝ) / 2)) =
       (2 : ℝ) / (3 * (K : ℝ) + 1)) := by
  dsimp only
  let edges : Finset (Finset (Fin 3)) := {{0, 1}}
  let c : Finset (Fin 3) → ℝ := fun _ => 1 / 2
  have hM : (Finset.univ.filter fun u : Fin 3 => rep3CSSCode.syndrome {u} = rep3CSSCode.syndrome {2}).card = 1 := by
    decide
  have hE : edges.filter (fun e => rep3CSSCode.syndrome e = rep3CSSCode.syndrome {2}) = {{0, 1}} := by
    decide
  have hC : (∑ e ∈ edges.filter (fun e => rep3CSSCode.syndrome e = rep3CSSCode.syndrome {2}), c e) = 1 / 2 := by
    rw [hE, Finset.sum_singleton]
  have hmain := prop_S4_distance_reducing_order_p_counterexample rep3CSSCode rep3WitnessPartition hK
    (hm1 := rfl) (edges := edges) (hpair := by intro e he; simp [edges] at he; subst he; decide)
    (c := c) (hc_nn := by intro e _; norm_num [c]) (u₃ := 2) (e₀ := {0, 1})
    (_he₀ := by simp [edges])
    (hL'_ker := by intro j; fin_cases j <;> decide)
    (hL'_not := by decide)
    (hpair_coset := by intro e he _; simp [edges] at he; subst he; decide)
    (vB := 3 / 4) (hvB0 := by norm_num) (hvB1 := by norm_num)
    (by rw [hM, hC]; norm_num) (by rw [hM, hC]; norm_num)
  constructor
  · intro p q hp0 hpz hq0 hqz
    obtain ⟨_, _, _, hrel_pos, hlim⟩ := hmain
    let a0 : ℝ := ((Finset.univ.filter fun u : Fin 3 => rep3CSSCode.syndrome {u} = rep3CSSCode.syndrome {2}).card : ℝ) -
      ∑ e ∈ edges.filter (fun e => rep3CSSCode.syndrome e = rep3CSSCode.syndrome {2}), c e
    let b0 : ℝ := (∑ e ∈ edges.filter (fun e => rep3CSSCode.syndrome e = rep3CSSCode.syndrome {2}), c e) -
      ((Finset.univ.filter fun u : Fin 3 => rep3CSSCode.syndrome {u} = rep3CSSCode.syndrome {2}).card : ℝ) * (1 - (3 / 4 : ℝ))
    let B0 : ℝ := ((K : ℝ) + 1) * ((3 : ℝ) + ∑ e ∈ edges, c e)
    let r0 : ℝ := a0 * b0 / ((a0 + b0) * B0)
    have hr0_pos : 0 < r0 := hrel_pos
    refine ⟨r0 / 2, by linarith only [hr0_pos], ?_⟩
    filter_upwards [hlim hp0 hpz hq0 hqz (r0 / 2) (by linarith only [hr0_pos])] with j ⟨hA, hB, hδ⟩
    exact ⟨hA, hB, fun δ => by
      have hδ' : r0 - r0 / 2 ≤
          max ((risk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))) δ -
                bayesRisk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (p j) (q j) (linearPairsStepProb edges c (p j)))) /
                bayesRisk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (p j) (q j) (linearPairsStepProb edges c (p j))))
              ((risk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (3 / 4) (q j) (linearPairsStepProb edges c (p j))) δ -
                bayesRisk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (3 / 4) (q j) (linearPairsStepProb edges c (p j)))) /
                bayesRisk (combinedJointMass rep3CSSCode rep3WitnessPartition K (p j) (3 / 4) (q j) (linearPairsStepProb edges c (p j)))) := hδ δ
      have hr : r0 - r0 / 2 = r0 / 2 := by ring
      rwa [hr] at hδ'⟩
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have h3K1 : (0 : ℝ) < 3 * (K : ℝ) + 1 := by positivity
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · intro t
      have h := max_linear_tradeoff_ge (a := (1 : ℝ)) (b := (1 / 2 : ℝ)) (t := t) (by norm_num) (by norm_num)
      have hval : (1 : ℝ) * (1 / 2) / (1 + 1 / 2) = 1 / 3 := by norm_num
      rwa [hval] at h
    · intro t
      have h := max_linear_tradeoff_ge (a := 2 / ((K : ℝ) + 1)) (b := 1 / (K : ℝ)) (t := t)
        (by positivity) (by positivity)
      have hval : (2 / ((K : ℝ) + 1)) * (1 / (K : ℝ)) / (2 / ((K : ℝ) + 1) + 1 / (K : ℝ)) =
          2 / (3 * (K : ℝ) + 1) := by
        field_simp [ne_of_gt hKpos, ne_of_gt hK1pos, ne_of_gt h3K1]; ring
      have h1 : 2 / ((K : ℝ) + 1) * t = 1 * t / (((K : ℝ) + 1) / 2) := by
        field_simp [ne_of_gt hK1pos]
      have h2 : 1 / (K : ℝ) * (1 - t) = (1 / 2 : ℝ) * (1 - t) / ((K : ℝ) / 2) := by
        field_simp [ne_of_gt hKpos]
      rw [hval, h1, h2] at h; exact h
    · have h1 : 1 * (((K : ℝ) + 1) / (3 * (K : ℝ) + 1)) / (((K : ℝ) + 1) / 2) = 2 / (3 * (K : ℝ) + 1) := by
        field_simp [ne_of_gt hK1pos, ne_of_gt h3K1]
      have h2 : (1 / 2 : ℝ) * (1 - ((K : ℝ) + 1) / (3 * (K : ℝ) + 1)) / ((K : ℝ) / 2) = 2 / (3 * (K : ℝ) + 1) := by
        field_simp [ne_of_gt hKpos, ne_of_gt h3K1]; ring
      rw [h1, h2, max_self]

end Rep3LinearPairCounterexample

end RenewalQEC
