import RenewalQEC.GWordBill

/-! # C.4. Minimax cost of hiding the calibration words, including the moving pair -/
namespace RenewalQEC.Distance.TwoRecords.Words
noncomputable section
open Real Finset Interval
open scoped Classical
variable {v w : ℝ} {m k : ℕ}


def wordCost (m k : ℕ) (V : Set ℝ) :=
  cost 2 m 0.03 V (samples (source 2 0.03) ((2*m+1)*k))

theorem penalty_bound (hv : v ∈ J) (hw : w ∈ J) (hm : 1 ≤ m) (hk : k ≤ 2) :
    0 ≤ recordCost 2 m 0.03 {v,w} k - wordCost m k {v,w} ∧
    recordCost 2 m 0.03 {v,w} k - wordCost m k {v,w} ≤ errorBar (2*m+1) := by
  let V : Set ℝ := {v,w}
  have hV : V ⊆ J := Set.insert_subset hv (Set.singleton_subset_iff.mpr hw)
  have hs := hV.trans interiorJ
  have hi := hs.trans Set.Ioo_subset_Ico_self
  have hne : V.Nonempty := ⟨v,Set.mem_insert _ _⟩
  refine ⟨sub_nonneg.mpr (record_bracket model hs hne m k).1,?_⟩
  have ht : Sampling (side m k) V :=
    (((model.source_sampling hs).samples_ok _).map _).samples_ok _
  let flatSide := samples (source 2 0.03) ((2*m+1)*k)
  have hf := (model.source_sampling hs).samples_ok ((2*m+1)*k)
  letI : Nonempty ((Fin ((2*m+1)*k) → Site 2) → Rule 2 m) := ⟨fun _ => design 2 m 0.03 v⟩
  rw [sub_le_comm]
  refine le_ciInf fun g => ?_
  let e : (Fin ((2*m+1)*k) → Site 2) ≃ (Fin k → Pattern 2 m) :=
    (Equiv.arrowCongr (layout (2*m+1) k).symm (Equiv.refl (Site 2))).trans (Equiv.curry _ _ _)
  let f : Advice m k := g ∘ e.symm
  have eq (u) : paid 0.03 (full m k) f u = paid 0.03 flatSide g u := by
    have h := rows_observed (source 2 0.03) (2*m+1) k u (fun x => excess 0.03 (f x) u)
    change (∑ x, flatSide u x * excess 0.03 (g (e.symm (e x))) u) = _ at h
    simp only [Equiv.symm_apply_apply] at h
    exact h.symm
  rw [sub_le_iff_le_add]
  refine (model.cost_bounds hi hne ht (useSyndromes v w f)).2.trans
    (csSup_le (hne.image _) ?_)
  rintro _ ⟨u,hu,rfl⟩
  refine (either_bill hv hw hm hk f hu).trans (add_le_add ?_ le_rfl)
  rw [eq]
  exact le_csSup ⟨_,Set.forall_mem_image.mpr fun _ hx => (model.paid_bounds hi hf g hx).2⟩
    (Set.mem_image_of_mem _ hu)

def moving (d : ℕ) := 0.035*√(255/(d:ℝ))

theorem moving_pair {d : ℕ} (hd : 255 ≤ d) :
    0.065-moving d ∈ J ∧ 0.065+moving d ∈ J := by
  have hx : 255 ≤ (d:ℝ) := by exact_mod_cast hd
  have hl : 0 ≤ moving d := by unfold moving; positivity
  have hh : moving d ≤ 0.035 := mul_le_of_le_one_right (by norm_num)
    (sqrt_le_one.mpr ((div_le_one (by linarith : 0 < (d:ℝ))).mpr hx))
  simp only [J,Set.mem_Icc]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem substitution (hv : v ∈ J) (hw : w ∈ J) (hm : 255 ≤ 2*m+1) (hk : k ≤ 2) :
    let Δ := recordCost 2 m 0.03 {v,w} k - wordCost m k {v,w}
    0 ≤ Δ ∧ Δ ≤ errorBar (2*m+1) ∧ errorBar (2*m+1) < 1/(10:ℝ)^14 := by
  obtain ⟨hl,hu⟩ := penalty_bound hv hw (m := m) (by omega) hk
  exact ⟨hl,hu,tiny hm⟩

end
end RenewalQEC.Distance.TwoRecords.Words
