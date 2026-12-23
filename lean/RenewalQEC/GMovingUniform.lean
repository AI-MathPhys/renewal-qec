import RenewalQEC.GMovingUpper

/-! # G.2. Uniform product-overlap estimates for varying interior tilts -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset
variable {X T : Type} [Fintype X] [Nonempty X] [TopologicalSpace T]
  {P Q : X → ℝ} {S : Set T} {t : ℝ}

theorem moving_uniform (P Q : T → X → ℝ) (τ : T → ℝ)
    (ht : ContinuousOn τ S) (hi : ∀ x ∈ S, τ x ∈ Set.Icc (1/4:ℝ) (3/4)) (hc : IsCompact S) (hn : S.Nonempty)
    (hp : ∀ x ∈ S, ∀ i, 0 < P x i) (hq : ∀ x ∈ S, ∀ i, 0 < Q x i)
    (hd : ∀ x ∈ S, ∃ i j, P x i < P x j ∧ Q x j < Q x i)
    (hP : ∀ i, ContinuousOn (fun x => P x i) S)
    (hQ : ∀ i, ContinuousOn (fun x => Q x i) S) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ n : ℕ,
      √((n:ℝ)+1)*overlap (P x) (Q x) n ≤
        C*moment (P x) (Q x) (τ x)^n := by
  have hz (x) (hx : x ∈ S) := tilt_pos (t := τ x) (hp x hx) (hq x hx)
  have h (x) (hx : x ∈ S) := tilt_center (t := τ x) (hp x hx) (hq x hx) (hd x hx)
  have hr (i) : ContinuousOn
      (fun x => P x i ^ (τ x) * Q x i ^ (1-τ x)) S :=
    ((hP i).rpow ht (fun x hx => .inl (hp x hx i).ne')).mul
      ((hQ i).rpow (continuousOn_const.sub ht) (fun x hx => .inl (hq x hx i).ne'))
  have hm : ContinuousOn (fun x => moment (P x) (Q x) (τ x)) S :=
    continuousOn_finsetSum _ fun i _ => hr i
  have hu (i) : ContinuousOn (fun x => tiltMass (P x) (Q x) (τ x) i) S :=
    (hr i).div hm (fun x hx => (hz x hx).ne')
  have hl (i) : ContinuousOn (fun x => scoreDiff (P x) (Q x) i) S :=
    ((hP i).log (fun x hx => (hp x hx i).ne')).sub ((hQ i).log (fun x hx => (hq x hx i).ne'))
  have hd' : ContinuousOn (fun x => drift (tiltMass (P x) (Q x) (τ x)) (scoreDiff (P x) (Q x))) S :=
    continuousOn_finsetSum _ fun i _ => (hu i).mul (hl i)
  have hf (i) : ContinuousOn (fun x => fluctuation (P x) (Q x) (τ x) i) S := (hl i).sub hd'
  have hv : ContinuousOn (fun x => tiltVar (P x) (Q x) (τ x)) S :=
    continuousOn_finsetSum _ fun i _ => (hu i).mul ((hf i).pow 2)
  have hb : ContinuousOn (fun x => tiltBound (P x) (Q x) (τ x)) S :=
    continuousOn_const.add (continuousOn_finsetSum _ fun i _ => (hf i).abs)
  have hc' : ContinuousOn (fun x => tiltConst (P x) (Q x) (τ x)) S := by
    unfold tiltConst
    refine (continuousOn_const.mul hb).div
      ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hb).neg)).mul hv) ?_
    intro x hx
    have hv' := (h x hx).pos
    exact ne_of_gt (by positivity)
  obtain ⟨y,hy,hy'⟩ := hc.exists_isMaxOn hn hc'
  refine ⟨tiltConst (P y) (Q y) (τ y),?_,?_⟩
  · have hb' := (h y hy).size
    have hv' := (h y hy).pos
    unfold tiltConst
    positivity
  intro x hx n
  exact (moving_bound (hp x hx) (hq x hx) (hd x hx) (hi x hx) n).trans
    (mul_le_mul_of_nonneg_right (hy' hx) (pow_nonneg (hz x hx).le _))

end
end RenewalQEC.Distance.SuppG
