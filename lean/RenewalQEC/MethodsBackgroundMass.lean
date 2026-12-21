import RenewalQEC.MethodsBackground

/-! # Domination at the level of logical masses and optimal risks -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Spatial

variable {n r K : ℕ} {p q : ℕ → ℝ}
variable (C : CSSCode n r) (P : C.WitnessPartition)

def mass (K : ℕ) (p v q : ℝ) (b : Fin (K+1) → Step n)
    (y : Fin (K + 1) → Fin r → Bool) (ℓ : C.LogicalClass) : ℝ :=
  ∑ Zζ ∈ Finset.univ.filter (fun Zζ : (Fin n → Fin (K + 1) → Bool) × (Fin (K + 1) → Finset (Fin n)) =>
      C.syndrome (terminalErr (totalTraj Zζ.1 Zζ.2)) = y (Fin.last K) ∧
      cssTrajClass C (noisyRefCorr C P K y) (totalTraj Zζ.1 Zζ.2) = some ℓ),
    multiWordProb p (cssDeadTimeRet K v) Zζ.1 * pathProb b Zζ.2 *
      noisyReadoutProb q (cumSyndromeRecord C (totalTraj Zζ.1 Zζ.2)) y

theorem mass_le (hK : 2 ≤ K) {u v w D : ℝ}
    (hu : 0 ≤ u) (huK : ((K : ℝ) + 1) * u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) {b : Fin (K+1) → Step n} {g : Step n}
    (hd : ∀ ζ, pathProb b ζ ≤ D * bgSeqProb g ζ)
    (y : Fin (K+1) → Fin r → Bool) (ℓ : C.LogicalClass) :
    mass C P K u v w b y ℓ ≤ D * combinedJointMass C P K u v w g y ℓ := by
  unfold mass combinedJointMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Z _ => ?_
  have hZ := multiWordProb_cssDeadTime_nonneg hK hu huK hv hv' Z.1
  have hR := noisyReadoutProb_nonneg hw hw' (cumSyndromeRecord C (totalTraj Z.1 Z.2)) y
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd Z.2) hZ) hR).trans_eq
    (by ring)

theorem mass_error (hK : 2 ≤ K) {u v w D : ℝ}
    (hu : 0 ≤ u) (huK : ((K : ℝ) + 1) * u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) {b : Fin (K+1) → Step n} {g : Step n} {g' : Step n}
    (hd : ∀ ζ, |pathProb b ζ - bgSeqProb g' ζ| ≤ D * bgSeqProb g ζ)
    (y : Fin (K+1) → Fin r → Bool) (ℓ : C.LogicalClass) :
    |mass C P K u v w b y ℓ - combinedJointMass C P K u v w g' y ℓ| ≤
      D * combinedJointMass C P K u v w g y ℓ := by
  unfold mass combinedJointMass
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Z _ => ?_)
  have hZ := multiWordProb_cssDeadTime_nonneg hK hu huK hv hv' Z.1
  have hR := noisyReadoutProb_nonneg hw hw' (cumSyndromeRecord C (totalTraj Z.1 Z.2)) y
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hZ,abs_of_nonneg hR]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd Z.2) hZ) hR).trans_eq
    (by ring)

theorem risk_le {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    {A B : Y → L → ℝ} {D : ℝ} (hab : ∀ y ℓ, A y ℓ ≤ D * B y ℓ) :
    bayesRisk A ≤ D * bayesRisk B := by
  classical
  obtain ⟨δ,hδ⟩ := exists_bayesOptimal_decoder B
  refine (bayesRisk_le_risk A δ).trans ?_
  rw [← hδ,risk,risk,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hd : δ.prob y ℓ ≤ 1 := (Finset.single_le_sum (f := δ.prob y)
    (fun _ _ => δ.nonneg y _) (Finset.mem_univ ℓ)).trans_eq (δ.sum_one y)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hab y ℓ) (sub_nonneg.mpr hd)

def coefficient (K : ℕ) (lam : Step n) (κ : ℝ) (ℓ : C.LogicalClass) (v : ℝ) : ℝ :=
  if ℓ = C.zeroClass then P0_corr C P lam v
  else if ℓ = C.barLClass then PL_corr C P lam v + κ * Q_ro_corr C P K lam v else 0

theorem continuous_coefficient (K : ℕ) (lam : Step n) (κ : ℝ) (ℓ : C.LogicalClass) :
    Continuous (coefficient C P K lam κ ℓ) := by
  unfold coefficient
  split_ifs
  · unfold P0_corr
    exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun _ _ => by fun_prop
  · unfold PL_corr Q_ro_corr
    exact (continuous_id.mul (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun _ _ => by fun_prop)).add
      (continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => by fun_prop))
  · exact continuous_const

end Spatial
end
end RenewalQEC.Methods
