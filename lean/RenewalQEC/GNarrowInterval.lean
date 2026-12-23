import RenewalQEC.GNarrowTransfer
import RenewalQEC.GNarrowMenu

/-! # G.2. Fixed finite sets and the full interval have different asymptotics -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}


theorem finite_sets {V : Set ℝ} (hf : V.Finite) (hn : V.Nonempty) (hv : V ⊆ J) :
    ∃ A C : ℝ, A ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < C ∧
      ∀ᶠ m in atTop, D 2 m 0.03 V ≤ C*A^(2*m+1) := by
  by_cases h : V.Nontrivial
  · exact finite_recovery hf h hv
  obtain ⟨u,hu⟩ := hn
  have he : V = {u} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨hu,fun w hw => by_contra fun hw' => h ⟨w,hw,u,hu,hw'⟩⟩
  have hi := (hv.trans subset).trans Set.Ioo_subset_Ico_self
  refine ⟨1/2,1,by constructor <;> norm_num,one_pos,Eventually.of_forall fun m => ?_⟩
  rw [model.paper_penalty hi]
  refine (model.penalty_bounds hi ⟨u,hu⟩ (design 2 m 0.03 u)).2.trans ?_
  rw [he,worst,Set.image_singleton,csSup_singleton,excess,design,optimal_zero,sub_self,zero_div]
  positivity

theorem interval_cap :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, D 2 m 0.03 J ≤ C := by
  have hn : J.Nonempty := ⟨_,midJ⟩
  obtain ⟨e,he,he',h⟩ := model.compact_box (show IsCompact J from isCompact_Icc) subset hn
  obtain ⟨C,hC,hg⟩ := uniform
  have hc := Box.const_pos he he' model.hp
  have hr : 0 < 1-geometric := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  let A := 2*C * (2/(1-geometric))
  let H := 1+A/Box.oracleConst e 0.03
  refine ⟨exp 10000000*(84*H)/Box.oracleConst e 0.03,by unfold H A; positivity,?_⟩
  filter_upwards [distance_grows 2] with m hd
  obtain ⟨N,hN,h1,h2⟩ := TwoRecords.mesh_size m
  obtain ⟨g,hu⟩ := menu hd hN h2 hC hg
  have hx (i) : fee g (node N i) ≤ H := add_le_add_right
    (relative_cap (h hd _ (node_mem hN i)) (deterministicDecoder g)
      (by unfold A; positivity : 0 ≤ A) (hu i)) _
  rw [model.paper_penalty (subset.trans Set.Ioo_subset_Ico_self)]
  refine (model.penalty_bounds (subset.trans Set.Ioo_subset_Ico_self) hn
    (deterministicDecoder g)).2.trans (csSup_le (hn.image _) (Set.forall_mem_image.mpr ?_))
  intro v hv
  refine (le_add_of_nonneg_left zero_le_one).trans ?_
  rw [le_div_iff₀ hc,mul_comm]
  exact mesh_cap g hd (h hd) hN h1 hx hv

theorem constant_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ m in atTop, c ≤ D 2 m 0.03 J ∧ D 2 m 0.03 J ≤ C := by
  have hi := subset.trans Set.Ioo_subset_Ico_self
  obtain ⟨c,hc,h⟩ := model.local_floor hi
    ⟨(interiorJ midJ).1,(model.below_iff (interiorJ midJ)).mp (active midJ)⟩
    (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨C,hC,hh⟩ := interval_cap
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h,hh] with m hl hu
  exact ⟨hl.trans_eq (model.paper_penalty hi m).symm,hu⟩

end
end RenewalQEC.Distance.Narrow
