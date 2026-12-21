import RenewalQEC.MethodsBackgroundMass

/-! # A.6. Cost of interior histories and of other logical classes -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Spatial

variable {n r K : ℕ} {p q : ℕ → ℝ}
variable (C : CSSCode n r) (P : C.WitnessPartition)

abbrev History (n K : ℕ) := (Fin n → Fin (K+1) → Bool) × Path n K

def record (z : History n K) := totalTraj z.1 z.2

def matching (K : ℕ) (ℓ : C.LogicalClass) : Finset (History n K) :=
  Finset.univ.filter fun z =>
    C.syndrome (terminalErr (record z)) = noisyWitnessRecord C P K (Fin.last K) ∧
    cssTrajClass C (noisyRefCorr C P K (noisyWitnessRecord C P K)) (record z) = some ℓ

def interiorFault (z : History n K) := ∃ t ∈ interiorRounds K,
  roundSupp z.1 t ≠ ∅ ∨ z.2 t ≠ ∅

def flips (z : History n K) :=
  interFlipCount (cumSyndromeRecord C (record z)) (noisyWitnessRecord C P K)

def cost (z : History n K) := trajWeight z.1 + bgWeight z.2

theorem no_flip_cost (hK : 2 ≤ K) {z : History n K} {ℓ : C.LogicalClass}
    (hm : z ∈ matching C P K ℓ) (hadm : isCSSDeadTimeTraj z.1) (hf : flips C P z = 0)
    (h : interiorFault z ∨ (ℓ ≠ C.zeroClass ∧ ℓ ≠ C.barLClass)) :
    C.halfDist + 2 ≤ cost z := by
  obtain ⟨hs,hc⟩ := (Finset.mem_filter.mp hm).2
  rw [noisyRefCorr_witness] at hc
  have hr : cssSyndromeRecord C (record z) = witnessRecord P K := by
    apply (cumSyndromeRecord_eq_noisyWitness_iff C P hK _).mp
    funext t
    by_cases ht : t = Fin.last K
    · rw [ht,cumSyndromeRecord_last,hs]
    · obtain ⟨t',rfl⟩ := Fin.exists_castSucc_eq.mpr ht
      exact (interFlipCount_eq_zero_iff _ _).mp hf t'
  have ha := (css_stage1_interior_subleading C P hK hr).1
  have hb : trajWeight (record z) ≤ cost z := deadtime_exclusivity_ineq hK hadm _
  by_contra hlt
  have hd := css_stage2_stage3_classification C P hK hr (by omega)
  rcases h with ⟨t,ht,hi⟩ | ⟨h0,h1⟩
  · have he : trajWeight (record z) = cost z := by omega
    obtain ⟨hz,hz'⟩ := (deadtime_exclusivity_eq_boundary hK (Z := z.1) (ζ := z.2) he hd.1).1 t ht
    exact hi.elim (fun e => e hz) (fun e => e hz')
  · exact h1 (hd.2.2 ℓ hc h0).1

theorem other_cost (hK : 2 ≤ K) {z : History n K} {ℓ : C.LogicalClass}
    (hm : z ∈ matching C P K ℓ) (hadm : isCSSDeadTimeTraj z.1) (h1 : ℓ ≠ C.barLClass) :
    C.halfDist + 1 ≤ cost z := by
  obtain ⟨hs,hc⟩ := (Finset.mem_filter.mp hm).2
  rw [noisyRefCorr_witness] at hc
  rw [noisyWitnessRecord_last] at hs
  have hge := card_ge_halfDist_of_syndrome_R C P hs
  have hle : (terminalErr (record z)).card ≤ cost z := card_terminalErr_totalTraj_le hK hadm _
  by_contra hlt
  have hm' : terminalErr (record z) ∈ weightMSupports C P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,hs⟩
  obtain ⟨hker,hclass⟩ := weightMSupports_class_barL C P hm'
  rw [cssTrajClass,dif_pos hker,hclass] at hc
  exact h1 (Option.some.inj hc.symm)

end Spatial
end
end RenewalQEC.Methods
