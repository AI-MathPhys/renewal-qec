import RenewalQEC.MethodsSpatialCost

/-! # A.6. Explicit bounds on the two subleading contributions -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Spatial

variable {n r K : ℕ} {p q : ℕ → ℝ}
variable (C : CSSCode n r) (P : C.WitnessPartition)

def contribution (u v w : ℝ) (b : Fin (K+1) → Step n) (z : History n K) :=
  multiWordProb u (cssDeadTimeRet K v) z.1 * pathProb b z.2 *
    noisyReadoutProb w (cumSyndromeRecord C (record z)) (noisyWitnessRecord C P K)

theorem envelope {b : ℕ → Fin (K+1) → Step n} {lam : Step n}
    (hp : ∀ᶠ j in atTop, 0 < p j) (hs : Scales p b lam) (hn : ∀ s, 0 ≤ lam s) :
    ∀ᶠ j in atTop, ∀ ζ : Path n K, pathProb (b j) ζ ≤ budget lam K * p j ^ bgWeight ζ := by
  rw [Filter.eventually_all]
  intro ζ
  have he : (∏ t, lam (ζ t)) < budget lam K :=
    (Finset.single_le_sum (f := fun ξ : Path n K => ∏ t, lam (ξ t))
      (fun _ _ => Finset.prod_nonneg fun _ _ => hn _) (Finset.mem_univ ζ)).trans_lt
        (lt_one_add _)
  filter_upwards [hp,(path_limit hs ζ).eventually_lt_const he] with j hj he'
  exact ((div_lt_iff₀ (pow_pos hj _)).mp he').le

theorem term_le (hK : 2 ≤ K) {u v w D : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (huK : ((K : ℝ) + 1) * u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) {b : Fin (K+1) → Step n} (hd : 0 ≤ D)
    (hb : ∀ ζ, 0 ≤ pathProb b ζ) (he : ∀ ζ, pathProb b ζ ≤ D * u ^ bgWeight ζ)
    (z : History n K) {s t : ℕ} (hz : isCSSDeadTimeTraj z.1 → s ≤ cost z) (ht : t ≤ flips C P z) :
    contribution C P u v w b z ≤ D * (u ^ s * w ^ t) := by
  unfold contribution
  by_cases h : isCSSDeadTimeTraj z.1
  · have hm := multiWordProb_cssDeadTime_le_pow hK hu huK hv hv' z.1
    have h0 := mul_le_mul hm (he z.2) (hb z.2) (pow_nonneg hu _)
    rw [mul_left_comm,← pow_add] at h0
    rw [← mul_assoc]
    refine mul_le_mul (h0.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hu hu1 (hz h)) hd)) ?_ (noisyReadoutProb_nonneg hw hw' _ _)
      (mul_nonneg hd (pow_nonneg hu _))
    unfold noisyReadoutProb
    split
    · exact (mul_le_of_le_one_right (pow_nonneg hw _)
        (pow_le_one₀ (sub_nonneg.mpr hw') (by linarith))).trans (pow_le_pow_of_le_one hw hw' ht)
    · exact pow_nonneg hw _
  · rw [multiWordProb_cssDeadTime_eq_zero_of_not_adm hK _ _ h,zero_mul,zero_mul]
    positivity

theorem orders (hK : 2 ≤ K) {b : ℕ → Fin (K+1) → Step n} {lam : Step n}
    (hn : ∀ s, 0 ≤ lam s) (hs : Scales p b lam)
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hb : ∀ᶠ j in atTop, ∀ t s, 0 ≤ b j t s) :
    ∀ᶠ j in atTop, ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ ℓ : C.LogicalClass,
      (∀ S ⊆ matching C P K ℓ, (∀ z ∈ S, interiorFault z) →
        (∑ z ∈ S, contribution C P (p j) v 0 (b j) z) ≤
          S.card * (budget lam K * p j ^ (C.halfDist+2))) ∧
      (ℓ ≠ C.zeroClass → ℓ ≠ C.barLClass → ∀ w ∈ Set.Icc (0 : ℝ) 1,
        mass C P K (p j) v w (b j) (noisyWitnessRecord C P K) ℓ ≤
          (matching C P K ℓ).card *
            (budget lam K * (p j ^ (C.halfDist+2) + p j ^ (C.halfDist+1) * w))) := by
  have hkp : ∀ᶠ j in atTop, ((K : ℝ) + 1) * p j < 1 :=
    (hp0.const_mul _).eventually_lt_const (by simp)
  have hD : 0 ≤ budget lam K := add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hn _)
  filter_upwards [hp,hkp,hp0.eventually_lt_const zero_lt_one,hb,envelope hp hs hn]
    with j hj hk hj' hb' he
  intro v hv ℓ
  have ht (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) := term_le C P hK hj.le hj'.le hk.le
    hv.1 hv.2 hw.1 hw.2 hD (fun ζ => Finset.prod_nonneg fun t _ => hb' t (ζ t)) he
  constructor
  · intro S hS hi
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun z hz => ?_
    by_cases hf : flips C P z = 0
    · simpa using ht 0 ⟨le_rfl,zero_le_one⟩ z
        (fun h => no_flip_cost C P hK (hS hz) h hf (.inl (hi z hz))) (Nat.zero_le _)
    · have h := ht 0 ⟨le_rfl,zero_le_one⟩ z (fun _ => Nat.zero_le _) (Nat.one_le_iff_ne_zero.mpr hf)
      simp only [pow_one,mul_zero] at h
      exact h.trans (mul_nonneg hD (pow_nonneg hj.le _))
  · intro h0 h1 w hw
    rw [← nsmul_eq_mul,← Finset.sum_const]
    change (∑ z ∈ matching C P K ℓ, contribution C P (p j) v w (b j) z) ≤ _
    refine Finset.sum_le_sum fun z hz => ?_
    by_cases hf : flips C P z = 0
    · have h := ht w hw z (fun h => no_flip_cost C P hK hz h hf (.inr ⟨h0,h1⟩)) (Nat.zero_le _)
      rw [pow_zero,mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (pow_nonneg hj.le _) hw.1)) hD)
    · have h := ht w hw z (fun h => other_cost C P hK hz h h1) (Nat.one_le_iff_ne_zero.mpr hf)
      rw [pow_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hj.le _)) hD)

end Spatial
end
end RenewalQEC.Methods
