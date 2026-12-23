import RenewalQEC.GPairedValue

/-! # G.3. Exact enclosure and sharp paired product overlap -/
namespace RenewalQEC.Distance.OneRecord.Paired
noncomputable section
open Real Finset SuppG TwoRecords Interval Filter Topology
open Narrow (B taylor lower upper mid rem)


theorem ends : 2 < Φ 0 ∧ 2 < Φ 1 := by
  obtain ⟨m,hd⟩ := (distance_grows 2).exists
  let e : Boundary ≃ Boundary := (show Function.Involutive (toggle true) from Law.twice true).toPerm
  rw [split,split]
  simp only [Z,moment,sub_zero,rpow_zero,rpow_one,one_mul,mul_one,sub_self,q_one,
    Function.comp_apply]
  exact ⟨(model.physical hd (interiorJ rightJ)).endpoint.trans_eq
    (e.sum_comp (A 2 0.03 0.10)).symm,(model.physical hd (interiorJ leftJ)).endpoint⟩

theorem interior_min : ∃ t ∈ Set.Ioo (0:ℝ) 1, Φ t = rate ∧
    ∀ u ∈ Set.Icc (0:ℝ) 1, Φ t ≤ Φ u := by
  have hc : Continuous Φ := by
    unfold Φ moment
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const.rpow continuous_id (fun _ => Or.inl (left_pos i).ne')).mul
        (continuous_const.rpow (continuous_const.sub continuous_id)
          (fun _ => Or.inl (right_pos i).ne'))
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    hc.continuousOn
  have hl : Φ t < 2 := (hm (show τ ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num [τ])).trans_lt
    (test_value.trans (by norm_num))
  refine ⟨t,⟨lt_of_le_of_ne ht.1 (by rintro rfl; exact (not_lt_of_ge ends.1.le) hl),
    lt_of_le_of_ne ht.2 (by rintro rfl; exact (not_lt_of_ge ends.2.le) hl)⟩,?_,fun _ h => hm h⟩
  exact (IsLeast.csInf_eq (s := Φ '' Set.Icc 0 1) (a := Φ t)
    ⟨⟨t,ht,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact hm hu⟩).symm

theorem enclosure : 1.00012344 < rate ∧ rate < 1.00012347 := by
  obtain ⟨t,ht,he,hm⟩ := interior_min
  rw [← he]
  exact ⟨all_tilts ⟨ht.1.le,ht.2.le⟩,(hm τ (by constructor <;> norm_num [τ])).trans_lt test_value⟩

theorem sharp : ∃ c k : ℝ, 0 < c ∧ 0 < k ∧ ∀ n : ℕ,
    c*rate^n ≤ √((n:ℝ)+1)*overlap left right n ∧
    √((n:ℝ)+1)*overlap left right n ≤ k*rate^n := by
  obtain ⟨t,ht,he,hm⟩ := interior_min
  rw [← he]
  refine sharp_at_minimum left_pos right_pos ?_ ht hm
  by_contra! h
  have hx : Φ τ = Φ 0 := by
    unfold Φ moment
    refine sum_congr rfl fun i _ => ?_
    rw [h,← rpow_add (right_pos i),← rpow_add (right_pos i)]
    ring_nf
  linarith [test_value,ends.1]

end
end RenewalQEC.Distance.OneRecord.Paired
