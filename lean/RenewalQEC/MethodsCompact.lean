import RenewalQEC.CSSNonIdentifiability
import Mathlib.Algebra.Order.Group.MinMax

/-! # A.3. A uniform positive lower bound on the larger of the two leading masses

The leading terms share the factor (1-v)^m. On the compact interval
its minimum is ε^m. The remaining envelope max(A(1-v), Bv)
has minimum AB/(A+B), attained at the limiting threshold.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace CompactCSS

variable {n r K : ℕ} (C : CSSCode n r) (P : C.WitnessPartition)

def A : ℝ := cssMult C P C.zeroClass
def B : ℝ := cssMult C P C.barLClass
def lead (v : ℝ) := (1-v)^C.halfDist * max (A C P * (1-v)) (B C P * v)
def peak (K : ℕ) (p v : ℝ) := max (cssWitnessMass C P K p v C.zeroClass)
  (cssWitnessMass C P K p v C.barLClass) / p^(C.halfDist+1)
def floorTerm (ε : ℝ) := ε^C.halfDist * (A C P * B C P / (A C P + B C P))

theorem positive : 0 < A C P ∧ 0 < B C P := by
  unfold A B
  constructor
  · exact_mod_cast (show 0 < cssMult C P C.zeroClass from cssMult_zero_pos C P)
  · exact_mod_cast (show 0 < cssMult C P C.barLClass from cssMult_barL_pos C P)

theorem envelope {ε v : ℝ} (he : 0 < ε) (hv : v ≤ 1-ε) :
    0 < floorTerm C P ε ∧ floorTerm C P ε ≤ lead C P v := by
  obtain ⟨ha,hb⟩ := positive C P
  have h : A C P * B C P / (A C P + B C P) ≤ max (A C P * (1-v)) (B C P * v) := by
    apply (div_le_iff₀ (add_pos ha hb)).mpr
    linarith [mul_le_mul_of_nonneg_left (le_max_left (A C P * (1-v)) (B C P * v)) hb.le,
      mul_le_mul_of_nonneg_left (le_max_right (A C P * (1-v)) (B C P * v)) ha.le]
  unfold floorTerm lead
  constructor
  · positivity
  · exact mul_le_mul (pow_le_pow_left₀ he.le (by linarith) _) h (by positivity)
      (pow_nonneg (by linarith) _)

theorem peak_expansion (hk : 2 ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ v ∈ Set.Icc (0:ℝ) 1,
      |peak C P K p v - lead C P v| ≤ M*p := by
  obtain ⟨M,hM,h⟩ := cssWitnessMass_uniform_expansion C P hk
  refine ⟨M,hM,?_⟩
  have hK : 0 < (K:ℝ)+1 := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (one_div_pos.mpr hK))] with p hp hp' v hv
  change 0 < p at hp
  change p < 1 / ((K:ℝ)+1) at hp'
  have ht := h p v hp.le (by rw [mul_comm]; exact ((lt_div_iff₀ hK).mp hp').le) hv.1 hv.2
  have h₁ := (abs_max_sub_max_le_max _ _ _ _).trans (max_le ht.1 ht.2.1)
  have hd := pow_pos hp (C.halfDist+1)
  unfold peak
  rw [div_sub' hd.ne',abs_div,abs_of_pos hd,div_le_iff₀ hd]
  have he : p^(C.halfDist+1) * lead C P v =
      max (A C P * p^(C.halfDist+1) * (1-v)^(C.halfDist+1))
        (B C P * p^(C.halfDist+1) * v * (1-v)^C.halfDist) := by
    rw [lead,← mul_assoc,mul_max_of_nonneg _ _ (mul_nonneg hd.le
      (pow_nonneg (sub_nonneg.mpr hv.2) _))]
    congr 1 <;> ring
  rw [he,show M*p*p^(C.halfDist+1) = M*p^(C.halfDist+2) by ring]
  exact h₁

theorem corrected (hk : 2 ≤ K) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ v ∈ Set.Icc ε (1-ε),
      0 < floorTerm C P ε - M*p ∧ floorTerm C P ε - M*p ≤ peak C P K p v := by
  obtain ⟨M,hM,h⟩ := peak_expansion C P hk
  have ht : Tendsto (fun p => M*p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_id (x := (0:ℝ))) (s := Set.Ioi 0)).const_mul M
  refine ⟨M,hM,?_⟩
  filter_upwards [h, ht.eventually_lt_const (envelope C P he (le_refl (1-ε))).1] with p hp h' v hv
  have hb := (envelope C P he hv.2).2
  have hl := (abs_le.mp (hp v ⟨he.le.trans hv.1,hv.2.trans (by linarith)⟩)).1
  exact ⟨sub_pos.mpr h', by linarith⟩

end CompactCSS
end
end RenewalQEC.Methods
