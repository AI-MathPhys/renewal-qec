import RenewalQEC.GAllDistances
import RenewalQEC.GConstant

/-! # C.3. Finite calibration blocks and arbitrary subsets of the benchmark interval. -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {K m : ℕ} {p : ℝ} {V W : Set ℝ} {X : Type} [Fintype X]

/-- Forget the final parity. The remaining K cumulative bits give the entire prefix. -/
theorem prefix_independent (K : ℕ) (p : ℝ) :
    Observes (source K p) (fun _ => observed (source K p) Prod.fst 0) Prod.fst := by
  intro v f
  refine Eq.trans ?_ (observes_map (source K p) Prod.fst 0 f)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.sum_bool,source,renewal,site,single,↓reduceIte,Bool.false_eq_true]
  split_ifs <;> first | ring1 | tauto

/-- Any statistic of all short blocks, even the identity revealing every prefix. -/
theorem Model.short_blocks (G : Model K p) (hv : V ⊆ Set.Ioo 0 1) (hn : V.Nonempty)
    (m n : ℕ) (f : (Fin n → Fin (2*m+1) → Mask K) → X) :
    cost K m p V (observed (samples (samples (source K p) (2*m+1)) n)
      (fun x => f (fun i => Prod.fst ∘ x i))) = D K m p V := by
  let a := samples (samples (source K p) (2*m+1)) n
  let g := fun x : Fin n → Fin (2*m+1) → Site K => f (fun i => Prod.fst ∘ x i)
  let b := samples (samples (fun _ : ℝ => observed (source K p) Prod.fst 0) (2*m+1)) n
  have he : Observes a (observed b f) g :=
    (((prefix_independent K p).sample (2*m+1)).sample n).trans (observes_map b f)
  have hi (v w : ℝ) (y : X) : observed a g v y = observed a g w y := by
    have eq (u) := he u (fun x => if x = y then 1 else 0)
    simpa [observed,b,samples] using (eq v).trans (eq w).symm
  obtain ⟨w,hw⟩ := hn
  have hs := ((((G.source_sampling hv).samples_ok (2*m+1)).samples_ok n).map g) w hw
  change cost K m p V (observed a g) = _
  rw [show observed a g = fun _ => observed a g w from funext fun v => funext (hi v w)]
  exact G.no_information (hv.trans Set.Ioo_subset_Ico_self) ⟨w,hw⟩ hs.1 hs.2 m

theorem Model.cost_monotone (G : Model K p) (hv : V ⊆ W) (hn : V.Nonempty)
    (hw : W ⊆ Set.Ico 0 1) {A : ℝ → X → ℝ} (ha : Sampling A W) (m : ℕ) :
    cost K m p V A ≤ cost K m p W A := by
  letI : Nonempty (X → Rule K m) := ⟨fun _ => design K m p 0⟩
  have hs : Sampling A V := fun _ hx => ha _ (hv hx)
  refine le_ciInf fun δ => (G.cost_bounds (hv.trans hw) hn hs δ).2.trans ?_
  exact csSup_le_csSup (show BddAbove (paid p A δ '' W) from
    ⟨_,Set.forall_mem_image.mpr fun _ hx => (G.paid_bounds hw ha δ hx).2⟩)
    (hn.image _) (Set.image_mono hv)

end
end RenewalQEC.Distance.Interval

namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Interval Filter Topology

theorem diverging_records {S : Set ℝ} (hs : S ⊆ J) (hn : S.Nonempty)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun m => recordCost 2 m 0.03 S (N m)) atTop (𝓝 0) := by
  have hc : sInf J < cutoff 2 0.03 := by
    rw [show sInf J = 0.03 from csInf_Icc (by norm_num)]
    exact (model.below_iff (interiorJ OneRecord.leftJ)).mp (active OneRecord.leftJ)
  have ht := (model.records_iff interiorJ isCompact_Icc
    (show Set.OrdConnected J from Set.ordConnected_Icc)
    ⟨_,OneRecord.leftJ,_,OneRecord.rightJ,by norm_num⟩ hc N).1.mpr hN
  have ha (m) : Sampling (samples (recordLaw 2 m 0.03) (N m)) J :=
    (((model.source_sampling interiorJ).samples_ok _).map _).samples_ok _
  have hj := interiorJ.trans Set.Ioo_subset_Ico_self
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_
    (fun m => model.cost_monotone hs hn hj (ha m) m)
  intro m
  exact (model.cost_bounds (hs.trans hj) hn
    (show Sampling (samples (recordLaw 2 m 0.03) (N m)) S from fun _ hx => ha m _ (hs hx))
    (fun _ => design 2 m 0.03 0.03)).1

end
end RenewalQEC.Distance.TwoRecords
