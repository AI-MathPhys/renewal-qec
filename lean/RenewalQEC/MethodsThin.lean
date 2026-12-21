import RenewalQEC.NoisySyndromeCSS
import RenewalQEC.TwoRoundSwitching

/-! # A.4. A uniform two-rate expansion before taking the joint limit -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Readout

variable {n r K : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

def thin (K : ℕ) : Finset (Fin n → Fin (K + 1) → Bool) :=
  Finset.univ.filter fun Z => isCSSDeadTimeTraj Z ∧ trajWeight Z ≤ C.halfDist ∧
    C.syndrome (terminalErr Z) = C.syndrome P.R

def atom (p v q : ℝ) (Z : Fin n → Fin (K + 1) → Bool) : ℝ :=
  multiWordProb p (cssDeadTimeRet K v) Z *
    noisyReadoutProb q (cumSyndromeRecord C Z) (noisyWitnessRecord C P K)

theorem structure_of_thin (hK : 2 ≤ K) {Z : Fin n → Fin (K + 1) → Bool}
    (hZ : Z ∈ thin C P K) :
    trajWeight Z = C.halfDist ∧
    cssTrajClass C (P.S₁ ∪ P.S₂) Z = some C.barLClass ∧
    K * muMin C P ≤ interFlipCount (cumSyndromeRecord C Z) (noisyWitnessRecord C P K) := by
  obtain ⟨hadm,hle,hs⟩ := (Finset.mem_filter.mp hZ).2
  have hw := le_antisymm hle ((card_ge_halfDist_of_syndrome_R C P hs).trans
    (card_terminalErr_le_trajWeight hK hadm))
  exact ⟨hw, by simpa only [noisyRefCorr_witness] using
    (weightM_traj_structure C P hK hadm hw hs).2.2.2⟩

theorem factor (hK : 2 ≤ K) (p v q : ℝ) {Z : Fin n → Fin (K + 1) → Bool}
    (hZ : Z ∈ thin C P K) :
    atom C P p v q Z =
      p ^ C.halfDist * (1 - ((K : ℝ) + 1) * p + p * v) ^ (n - C.halfDist) *
      (1 - v) ^ bdCount Z *
      (q ^ interFlipCount (cumSyndromeRecord C Z) (noisyWitnessRecord C P K) *
      (1 - q) ^ (K * r - interFlipCount (cumSyndromeRecord C Z) (noisyWitnessRecord C P K))) := by
  have hw := (structure_of_thin C P hK hZ).1
  obtain ⟨hadm,_,hsyn⟩ := (Finset.mem_filter.mp hZ).2
  unfold atom
  have hstr := weightM_traj_structure C P hK hadm hw hsyn
  obtain ⟨_, _, _, hex⟩ := multiWordProb_cssDeadTime_exact hK p v hadm
  have hinter_emp := hstr.2.1
  have hsd : (symmDiff (roundSupp Z 0) (roundSupp Z (Fin.last K))).card = bdCount Z := by
    have hdisj : Disjoint (roundSupp Z 0) (roundSupp Z (Fin.last K)) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hinter_emp
    rw [symmDiff_eq_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj]; rfl
  have hlast : cumSyndromeRecord C Z (Fin.last K) = noisyWitnessRecord C P K (Fin.last K) := by
    rw [cumSyndromeRecord_last, noisyWitnessRecord_last, hsyn]
  have htr : (roundSupp Z 0 ∪ roundSupp Z (Fin.last K)).card +
      ∑ t ∈ interiorRounds K, (roundSupp Z t).card = C.halfDist := hw
  unfold noisyReadoutProb
  rw [hex, htr, hinter_emp, Finset.card_empty, pow_zero, mul_one, hsd, if_pos hlast]

variable {p v q : ℝ}

theorem cap (hK : 2 ≤ K) (hp : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    {Z : Fin n → Fin (K + 1) → Bool} (hZ : Z ∈ thin C P K)
    {s : ℕ} (hs : s ≤ interFlipCount (cumSyndromeRecord C Z) (noisyWitnessRecord C P K)) :
    0 ≤ atom C P p v q Z ∧ atom C P p v q Z ≤ p ^ C.halfDist * q ^ s := by
  have hl := multiWordProb_cssDeadTime_le_pow hK hp hpK hv hv' Z
  rw [(structure_of_thin C P hK hZ).1] at hl
  have hn := noisyReadoutProb_nonneg hq hq' (cumSyndromeRecord C Z) (noisyWitnessRecord C P K)
  refine ⟨mul_nonneg (multiWordProb_cssDeadTime_nonneg hK hp hpK hv hv' Z) hn,
    mul_le_mul hl ?_ hn (pow_nonneg hp _)⟩
  unfold noisyReadoutProb
  split
  · exact (mul_le_of_le_one_right (pow_nonneg hq _)
      (pow_le_one₀ (sub_nonneg.mpr hq') (by linarith))).trans (pow_le_pow_of_le_one hq hq' hs)
  · exact pow_nonneg hq _

theorem barrier (hK : 2 ≤ K) (hp : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (∑ Z ∈ thin C P K, atom C P p v q Z) ≤
      (thin C P K).card * (p ^ C.halfDist * q ^ (K * muMin C P)) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun Z hZ =>
    (cap C P hK hp hpK hv hv' hq hq' hZ (structure_of_thin C P hK hZ).2.2).2

theorem expansion (hK : 2 ≤ K) (hp : 0 ≤ p) (hpK : ((K : ℝ) + 1) * p ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |(∑ Z ∈ thin C P K, atom C P p v q Z) -
      p ^ C.halfDist * q ^ (K * muMin C P) * (1 - q) ^ (K * (r - muMin C P)) * Q_ro C P K v| ≤
      (thin C P K).card * (p ^ C.halfDist * q ^ (K * muMin C P) *
        (((n - C.halfDist : ℕ) : ℝ) * (((K : ℝ) + 1) * p) + q)) := by
  let B := p ^ C.halfDist * q ^ (K * muMin C P)
  let a := ((K : ℝ) + 1) * p
  let E := ((n - C.halfDist : ℕ) : ℝ) * a
  have hB : 0 ≤ B := by unfold B; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hf : (thin C P K).filter (· ∈ weightMMinChains C P K) = weightMMinChains C P K := by
    ext Z
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    intro h
    obtain ⟨hd,hw,hs,_⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,hw.le,hs⟩
  rw [Q_ro, ← hf, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Z hz => ?_)
  split
  · rename_i hm
    have hl := (Finset.mem_filter.mp hm).2.2.2.2
    let t := (1 - a + p * v) ^ (n - C.halfDist)
    have ha1 : 1 - a ≤ 1 - a + p * v := le_add_of_nonneg_right (mul_nonneg hp hv)
    have ha2 : 1 - a + p * v ≤ 1 := by
      unfold a
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hp]
    have ht : t ≤ 1 := pow_le_one₀ ((sub_nonneg.mpr hpK).trans ha1) ha2
    have het : 1 - t ≤ E := by
      have h := (one_sub_mul_le_one_sub_pow ha hpK (n - C.halfDist)).trans
        (pow_le_pow_left₀ (sub_nonneg.mpr hpK) ha1 _)
      exact sub_le_comm.mp h
    let L := (1 - q) ^ (K * r - K * muMin C P) * (1 - v) ^ bdCount Z
    have hl0 : 0 ≤ L := mul_nonneg (pow_nonneg (sub_nonneg.mpr hq') _)
      (pow_nonneg (sub_nonneg.mpr hv') _)
    have hl1 : L ≤ 1 := mul_le_one₀ (pow_le_one₀ (sub_nonneg.mpr hq') (by linarith))
      (pow_nonneg (sub_nonneg.mpr hv') _) (pow_le_one₀ (sub_nonneg.mpr hv') (by linarith))
    rw [factor C P hK p v q hz, hl, Nat.mul_sub, abs_sub_comm]
    trans |B * ((1 - t) * L)|
    · apply le_of_eq
      congr 1
      unfold B t a L
      ring
    rw [abs_of_nonneg (mul_nonneg hB (mul_nonneg (sub_nonneg.mpr ht) hl0))]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (sub_nonneg.mpr ht) hl1).trans (het.trans
        (le_add_of_nonneg_right hq))) hB
  · rename_i hn
    have hs := (structure_of_thin C P hK hz).2.2
    have hlt := lt_of_le_of_ne hs (by
      intro he
      obtain ⟨hd,_,hsy⟩ := (Finset.mem_filter.mp hz).2
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,
        (structure_of_thin C P hK hz).1,hsy,he.symm⟩))
    obtain ⟨hnn,hle⟩ := cap C P hK hp hpK hv hv' hq hq' hz (Nat.succ_le_of_lt hlt)
    rw [mul_zero, sub_zero, abs_of_nonneg hnn]
    rw [pow_succ, ← mul_assoc] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hE) hB)

end Readout
end
end RenewalQEC.Methods
