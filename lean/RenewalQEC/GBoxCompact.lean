import RenewalQEC.GBoxVolume

/-! # D.4. Uniform tail and expectation on compact parameter families -/
namespace RenewalQEC.Distance.Surface.Square.Boxes
noncomputable section
open Finset Real
open scoped Classical
variable {m L k n s : ℕ} {F S : Finset (Pos m)} {u v : Pos m} {z : Pair m}

open Filter Topology
variable {X : Type} [TopologicalSpace X] {P V W Q R : X → ℝ} {A : Set X}

theorem cont_atom (hv : ContinuousOn V A) (hr : ContinuousOn R A) (x : Site 2) :
    ContinuousOn (fun i => measured 0.03 (V i) (R i) x) A := by
  have hc (y : Site 2) : ContinuousOn (fun i => source 2 0.03 (V i) y) A := by
    unfold source renewal site single
    split_ifs <;> fun_prop
  exact (continuousOn_const.sub hr |>.mul (hc x)).add (hr.mul (hc _))

theorem cont_cost (hv : ContinuousOn V A) (hw : ContinuousOn W A) (hr : ContinuousOn R A)
    (h : ∀ i ∈ A, W i ∈ Set.Ioo (0:ℝ) 1 ∧ R i ∈ Set.Ioo (0:ℝ) 1) :
    ContinuousOn (fun i => ratioCost (V i) (W i) (R i)) A := by
  unfold ratioCost
  refine continuousOn_finsetSum _ fun x _ => ?_
  by_cases hx : allowed x.1
  · exact (cont_atom hv hr x).div (cont_atom hw hr (swapLast x)) fun i hi =>
      ((measured_support (valid_center (h i hi).1) (h i hi).2 (swapLast x)).mpr hx).ne'
  refine (continuousOn_const (c := (0:ℝ))).congr ?_
  intro i hi
  have hz := valid_center (h i hi).1
  have hh := (h i hi).2
  have he : measured 0.03 (W i) (R i) (swapLast x) = 0 :=
    le_antisymm (not_lt.mp (mt (measured_support hz hh (swapLast x)).mp hx))
      (measured_nonneg hz hh _)
  simp [he]

theorem compact_tail (ha : IsCompact A)
    (hp : ContinuousOn P A) (hv : ContinuousOn V A) (hw : ContinuousOn W A)
    (hr : ContinuousOn R A)
    (h : ∀ i ∈ A, Params (P i) (V i) (Q i) (R i) ∧ W i ∈ Set.Ioo (0:ℝ) 1 ∧
      bulk (P i) (R i) < 1/2 ∧ rho (P i) (R i) < 1) :
    ∃ C : ℕ, ∀ i ∈ A, ∀ m : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      let μ := tiltMass m (P i) (V i) (W i) (Q i) (R i) t
      (∑ z : Out m × Pair m, if C*side m < disagreements (coupled z.2)
        then μ z else 0) ≤ exp (-(side m:ℝ)) ∧
      (∑ z : Out m × Pair m, μ z * (disagreements (coupled z.2):ℝ)) ≤
        (C:ℝ)*side m+(side m:ℝ)^2*exp (-(side m:ℝ)) := by
  rcases A.eq_empty_or_nonempty with rfl|hn
  · exact ⟨0,by simp⟩
  have hρ : ContinuousOn (fun i => rho (P i) (R i)) A := by
    unfold rho bulk
    fun_prop
  have hc : ContinuousOn (fun i => bound (V i) (W i) (R i)) A :=
    (cont_cost hv hw hr (fun i hi => ⟨(h i hi).2.1,(h i hi).1.late⟩)).sup
      (cont_cost hw hv hr (fun i hi => ⟨(h i hi).1.recur,(h i hi).1.late⟩))
  obtain ⟨a,ha',h1⟩ := ha.exists_isMaxOn hn hρ
  obtain ⟨b,_,h2⟩ := ha.exists_isMaxOn hn hc
  obtain ⟨C,hC⟩ := uniform_tail (by unfold rho; positivity) (h a ha').2.2.2
    (bound (V b) (W b) (R b))
  refine ⟨C,?_⟩
  intro i hi m t ht
  obtain ⟨hg,hj,hl,_⟩ := h i hi
  have ht' := hC hg hj hl (h1 hi) (h2 hi) m t ht
  refine ⟨ht',expected_disagreements _ _ (tilt_nn hg hj ht) (tilt_one hg hj ht m)
    (fun z => C*side m < disagreements (coupled z.2)) (by positivity)
    (fun z => ?_) (fun z hz => ?_) ht'⟩
  · exact_mod_cast disagreements_cap (coupled z.2)
  · exact_mod_cast not_lt.mp hz

end
end RenewalQEC.Distance.Surface.Square.Boxes
