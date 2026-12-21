import RenewalQEC.MethodsReversal
import RenewalQEC.LinearCorrelatedPairsCSS

/-! # Proposition S1(iii). Both boundary-increment records

Uniformity in recurrence covers the moving law A. The exact class-mass
identity allows arbitrary time-independent background step probabilities.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology

namespace Reversal

variable {n r K T : ℕ}

/-- Normalized masses for every logical class at each boundary, with no
relation required between the scales of readout and data noise. -/
theorem both_masses (C : CSSCode n r) (P : C.WitnessPartition)
    (hK : 2 ≤ K) (hm1 : C.halfDist = 1)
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
      ∀ y : Fin (K+1) → Fin r → Bool, (y = yLin ∨ y = fun _ => sStar) →
      ∀ ℓ : C.LogicalClass, ∀ δ' > 0, ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        |combinedJointMass C P K (p j) v (q j) (linearPairsStepProb edges c (p j)) y ℓ / p j -
          (if ℓ = ℓ_single then (M_single : ℝ) * (1 - v)
           else if ℓ = ℓ_pair then C_pair else 0)| < δ' := by
  classical
  intro sStar M_single C_pair yLin
  obtain ⟨hu,he,hne,hl⟩ :=
    linearPairs_end_masses C P hK hm1 hpair hc_nn _he₀ hL'_ker hL'_not hpair_coset
      hp_pos hp_zero hq_nn hq_zero
  refine ⟨hu,he,hne,?_⟩
  intro y hy ℓ δ hδ
  rcases hy with rfl | rfl
  · exact hl ℓ δ hδ
  · filter_upwards [hl ℓ δ hδ] with j hj
    intro v hv
    rw [class_masses C P hK]
    exact hj v hv

end Reversal
end
end RenewalQEC.Methods
