import RenewalQEC.GWeighted
import RenewalQEC.GExceptional

/-! # G.3. Two additional syndrome records give exponential recovery for a pair -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {m : ℕ} {v w e : ℝ}

abbrev Cal (m : ℕ) := Fin 2 → Row 2 m
def cal (m : ℕ) := samples (recordLaw 2 m 0.03) 2

theorem sampling (m : ℕ) : Sampling (cal m) J :=
  (((model.source_sampling interiorJ).samples_ok _).map clean).samples_ok _

def decay (v w : ℝ) := exp (-(0.03*0.03/4)*(v-w)^2)

set_option maxHeartbeats 1200000 in
theorem budget_point (hv : v ∈ J) (hw : w ∈ J) (hd : (↑(2:ℕ):ℝ)+1 < 2^(2*m+1))
    (h : Box e (model.law hd (interiorJ hv))) (g : Cal m → Row 2 m → Bool)
    (hf : ∀ x, follows (model.law hd (interiorJ hv)) (model.law hd (interiorJ hw))
      (cal m v x) (cal m w x) (g x)) :
    paid 0.03 (cal m) (fun x => deterministicDecoder (g x)) v ≤
      128/Box.oracleConst e 0.03*√((2:ℝ)*m+2)*decay v w^(2*m+1) := by
  let P := model.law hd (interiorJ hv)
  let Q := model.law hd (interiorJ hw)
  let s := √((2:ℝ)*m+2)
  let c := Box.oracleConst e 0.03
  let z := Z 2 0.03 v w (1/2)
  have hc : 0 < c := Box.const_pos h.eps h.unit model.hp
  have hz : 0 < z := by unfold z; rw [cosh_pair hv hw]; exact cosh_pos _
  have hp := P.base_pos
  have hr := (top_pos m P.hp P.posA).trans_le (P.floor P.posA le_rfl)
  have hu (x : Cal m) : cal m v x*excess 0.03 (deterministicDecoder (g x)) v ≤
      √(cal m v x*cal m w x)*(2*s*z^(2*m+1)/c) := by
    have ha := (sampling m v hv).1 x
    have hb := (sampling m w hw).1 x
    let a := risk P.tab (deterministicDecoder (g x))-bayesRisk P.tab
    have hh : cal m v x*(a/P.base^(2*m+1)) ≤ √(cal m v x*cal m w x)*(2*z^(2*m+1)) :=
      weighted P Q ha hb (hf x)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
    change cal m v x*(a/bayesRisk P.tab) ≤ _
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hr hc]
    apply le_of_mul_le_mul_right _ (pow_pos hp (2*m+1))
    have hl : c*P.base^(2*m+1) ≤ s*bayesRisk P.tab := h.oracle_sharp.1
    linarith only [mul_le_mul_of_nonneg_right hh
      (show 0 ≤ c*P.base^(2*m+1) by positivity),
      mul_le_mul_of_nonneg_right hl (show 0 ≤
        √(cal m v x*cal m w x)*(2*z^(2*m+1))*P.base^(2*m+1) by positivity)]
  refine (sum_le_sum (s := univ) fun x _ => hu x).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (calibration_cap hv hw m) (by unfold s; positivity :
    0 ≤ 2*s*z^(2*m+1)/c)).trans ?_
  have hpos : 0 < rho v w := lt_of_lt_of_le (by norm_num) (rho_floor hv hw)
  have hz' : z*rho v w^2 ≤ decay v w := by
    rw [decay,← log_le_iff_le_exp (by positivity)]
    exact (G3 hv hw).1.trans (G3 hv hw).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity : 0 ≤ z*rho v w^2) hz' (2*m+1)) (by unfold s; positivity : 0 ≤ 128/c*s))
  rw [mul_pow]
  unfold c s
  exact le_of_eq (by ring)

theorem pair_budget (hv : v ∈ J) (hw : w ∈ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      recordCost 2 m 0.03 {v,w} 2 ≤ C*√((2:ℝ)*m+2)*decay v w^(2*m+1) := by
  have hs : ({v,w} : Set ℝ) ⊆ J := Set.insert_subset hv (Set.singleton_subset_iff.mpr hw)
  obtain ⟨e,he,he',h⟩ := model.compact_box (show IsCompact J from isCompact_Icc)
    interiorJ ⟨v,hv⟩
  have hc := Box.const_pos he he' model.hp
  refine ⟨128/Box.oracleConst e 0.03,by positivity,?_⟩
  filter_upwards [distance_grows 2] with m hd
  let P := model.law hd (interiorJ hv)
  let Q := model.law hd (interiorJ hw)
  let g := fun (x : Cal m) (y : Row 2 m) =>
    if cal m v x*(P.best y/P.base^(2*m+1)) < cal m w x*(Q.best y/Q.base^(2*m+1))
    then Q.opt y else P.opt y
  have h1 (x) : follows P Q (cal m v x) (cal m w x) (g x) := by
    intro y hy; unfold g at hy; split at hy
    · rename_i hh; exact ⟨Ne.symm hy,hh.le⟩
    · contradiction
  have h2 (x) : follows Q P (cal m w x) (cal m v x) (g x) := by
    intro y hy; unfold g at hy; split at hy
    · contradiction
    · rename_i hh; exact ⟨Ne.symm hy,le_of_not_gt hh⟩
  have ha : Sampling (cal m) {v,w} := fun x hx => sampling m x (hs hx)
  refine (model.cost_bounds ((hs.trans interiorJ).trans Set.Ioo_subset_Ico_self)
    ⟨v,by simp⟩ ha (fun x => deterministicDecoder (g x))).2.trans ?_
  rw [Set.image_insert_eq,Set.image_singleton,csSup_pair]
  have hh : decay w v = decay v w := by unfold decay; rw [sub_sq_comm]
  refine max_le (budget_point hv hw hd (h hd v hv) g h1) ?_
  rw [← hh]
  exact budget_point hw hv hd (h hd w hw) g h2

theorem pair_exponential (hv : v ∈ J) (hw : w ∈ J) (hne : v ≠ w) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ m : ℕ in atTop,
      recordCost 2 m 0.03 {v,w} 2 ≤ r^(2*m+1) := by
  obtain ⟨C,hc,hu⟩ := pair_budget hv hw
  have hd : 0 < decay v w := exp_pos _
  have ht : decay v w < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
  obtain ⟨r,hr,hr'⟩ := exists_between ht
  have hr0 := hd.trans hr
  have ho : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 2*m+1 by omega) tendsto_id
  refine ⟨r,⟨hr0,hr'⟩,?_⟩
  filter_upwards [hu,ho.eventually (SuppG.negligible hd.le hr (one_div_pos.mpr hc))] with m h1 h2
  have heq : ((↑(2*m+1):ℝ)+1) = 2*m+2 := by push_cast; ring
  rw [heq,one_div,← div_eq_inv_mul,le_div_iff₀ hc] at h2
  exact h1.trans (by linarith only [h2])

end
end RenewalQEC.Distance.TwoRecords
