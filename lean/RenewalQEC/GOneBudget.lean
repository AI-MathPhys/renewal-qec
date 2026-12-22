import RenewalQEC.GProductFloor
import RenewalQEC.GEntropy
import RenewalQEC.GListFloor

/-! # G.3. Zero or one record has exponentially growing relative excess -/
namespace RenewalQEC.Distance.OneRecord
noncomputable section
open Real Finset SuppG TwoRecords Interval Filter Topology
variable {S : Set ℝ}

def endpoints : Set ℝ := {0.03,0.10}

theorem inside : endpoints ⊆ J :=
  Set.insert_subset leftJ (Set.singleton_subset_iff.mpr rightJ)

theorem deployment :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, c*exp 0.00046^(2*m+1) ≤
      minimax (table 2 m 0.03 0.03) (table 2 m 0.03 0.10) := by
  have ha : endpoints.Nontrivial := ⟨0.03,by simp [endpoints],0.10,by simp [endpoints],
    by norm_num⟩
  have hb := inside.trans interiorJ
  obtain ⟨B,h,_,_,hl⟩ := finite_list model (show endpoints.Finite by simp [endpoints]) ha hb
  have hB := base_floor.trans (h.2 0.03 (by simp [endpoints]) 0.10 (by simp [endpoints])
    (by norm_num))
  obtain ⟨c,hc,hh⟩ := hl ((one_le_exp (by norm_num)).trans hB)
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with m hm
  have hw := hb.trans Set.Ioo_subset_Ico_self
  rw [model.paper_penalty hw] at hm
  obtain ⟨δ,hδ⟩ := minimax_attained (table 2 m 0.03 0.03) (table 2 m 0.03 0.10)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hB _) hc.le).trans
    (hm.trans ((model.penalty_bounds hw ha.nonempty δ).2.trans_eq ?_))
  rw [worst,endpoints,Set.image_insert_eq,Set.image_singleton,csSup_pair]
  exact hδ

theorem calibration :
    ∀ᶠ n : ℕ in atTop, exp (-0.0004)^n/2 ≤ overlap (law 0.03) (law 0.10) n := by
  have hn := (model.source_sampling interiorJ _ midJ).2
  simpa only [show (-0.00036:ℝ)-0.00004 = -0.0004 by norm_num] using
    product_floor (TwoRecords.nn midJ) hn low_bound high_bound low_mean high_mean
      (by norm_num : (0:ℝ) < 0.00004)

theorem one_record (hs : S ⊆ Set.Ioo 0 1) (hv : 0.03 ∈ S) (hw : 0.10 ∈ S) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      c*exp 0.00006^(2*m+1) ≤ D 2 m 0.03 S ∧
      c*exp 0.00006^(2*m+1) ≤ cost 2 m 0.03 S (samples (source 2 0.03) (2*m+1)) ∧
      c*exp 0.00006^(2*m+1) ≤ recordCost 2 m 0.03 S 1 := by
  obtain ⟨c,hc,h⟩ := deployment
  have ho : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 2*m+1 by omega) tendsto_id
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [h,ho.eventually calibration] with m hm ht
  have hj := hs.trans Set.Ioo_subset_Ico_self
  have hs' := (model.source_sampling hs).samples_ok (2*m+1)
  have hh := model.cost_pair hj hs' hv hw m
  have hu := (record_bracket model hs ⟨_,hv⟩ m 1).1
  rw [Nat.mul_one] at hu
  have hl := (mul_le_mul ht hm (by positivity) ((by positivity :
    0 ≤ exp (-0.0004)^(2*m+1)/2).trans ht)).trans hh
  have he : exp 0.00006 = exp (-0.0004)*exp 0.00046 := by rw [← exp_add]; norm_num
  have h1 : c/4*exp 0.00006^(2*m+1) ≤ cost 2 m 0.03 S (samples (source 2 0.03) (2*m+1)) := by
    rw [he,mul_pow]
    linarith only [hl]
  refine ⟨?_,h1,h1.trans hu⟩
  rw [model.paper_penalty hj]
  exact (mul_le_mul (by linarith : c/4 ≤ c) (pow_le_pow_left₀ (exp_pos _).le
    (exp_le_exp.mpr (by norm_num : (0.00006:ℝ) ≤ 0.00046)) _) (by positivity) hc.le).trans
    (hm.trans (model.pair_lower hj hv hw m))

theorem two_threshold :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      c*exp 0.00006^(2*m+1) ≤ recordCost 2 m 0.03 endpoints 1) ∧
    (∃ r ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ m : ℕ in atTop,
      recordCost 2 m 0.03 endpoints 2 ≤ r^(2*m+1)) := by
  obtain ⟨c,hc,h⟩ := one_record (inside.trans interiorJ) (by simp [endpoints]) (by simp [endpoints])
  exact ⟨⟨c,hc,h.mono (fun _ hm => hm.2.2)⟩,pair_exponential leftJ rightJ (by norm_num)⟩

end
end RenewalQEC.Distance.OneRecord
