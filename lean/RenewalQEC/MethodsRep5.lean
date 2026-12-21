import RenewalQEC.MethodsCompact
import RenewalQEC.SpatiallyCorrelatedCSS

/-! # A.3. Test of the displayed compact-interval constant on the distance-five code

The comparison holds against any fixed linear error allowance, along the
actual positive-rate family. Only the intermediate estimate fails.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace CompactCSS


def displayed (C : CSSCode n r) (P : C.WitnessPartition) (ε : ℝ) :=
  min (A C P) (B C P) * ε * (1-ε)^(C.halfDist+1)

theorem counts :
    A rep5CSSCode rep5WitnessPartition = 1 ∧
    B rep5CSSCode rep5WitnessPartition = 1 := by
  simp [A,B,cssMult,rep5_leading_pairs.1,rep5_leading_pairs.2]

theorem endpoint_test :
    cssLimitingThreshold rep5CSSCode rep5WitnessPartition ∈ Set.Ioo (1/10:ℝ) (1-1/10) ∧
    lead rep5CSSCode rep5WitnessPartition (1-1/10) = 9/1000 ∧
    displayed rep5CSSCode rep5WitnessPartition (1/10) = 729/10000 ∧
    floorTerm rep5CSSCode rep5WitnessPartition (1/10) = 1/200 := by
  have hd : rep5CSSCode.halfDist = 2 := rfl
  have ht : cssLimitingThreshold rep5CSSCode rep5WitnessPartition =
      A rep5CSSCode rep5WitnessPartition /
      (A rep5CSSCode rep5WitnessPartition + B rep5CSSCode rep5WitnessPartition) := rfl
  norm_num [Set.mem_Ioo,ht,lead,displayed,floorTerm,counts.1,counts.2,hd]

theorem peak_limit {K : ℕ} (hk : 2 ≤ K) :
    Tendsto (fun p => peak rep5CSSCode rep5WitnessPartition K p (1-1/10))
      (𝓝[>] 0) (𝓝 (9/1000)) := by
  obtain ⟨M,_,h⟩ := peak_expansion rep5CSSCode rep5WitnessPartition hk
  have ht : Tendsto (fun p => M*p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_id (x := (0:ℝ))) (s := Set.Ioi 0)).const_mul M
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h,ht.eventually_lt_const he] with p hp hε
  rw [Real.dist_eq,← endpoint_test.2.1]
  exact lt_of_le_of_lt (hp _ (by norm_num [Set.mem_Icc])) hε

/-- No O(p) term repairs the displayed constant, even for a fixed code,
a fixed parameter in the specified interval and a fixed horizon. -/
theorem refutation {K : ℕ} (hk : 2 ≤ K) (M : ℝ) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), p < 1 / ((K:ℝ)+1) ∧
      peak rep5CSSCode rep5WitnessPartition K p (1-1/10) <
        displayed rep5CSSCode rep5WitnessPartition (1/10) - M*p := by
  have ht : Tendsto (fun p => M*p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_id (x := (0:ℝ))) (s := Set.Ioi 0)).const_mul M
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (by positivity : 0 < 1 / ((K:ℝ)+1))),
    ((peak_limit hk).add ht).eventually_lt_const (by norm_num : (9:ℝ)/1000+0 < 729/10000)]
    with p hp he
  exact ⟨hp,by rw [endpoint_test.2.2.1]; exact lt_sub_iff_add_lt.mpr he⟩

end CompactCSS
end
end RenewalQEC.Methods
