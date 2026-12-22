import RenewalQEC.GOffset

/-! # G.3. Uniformity of the translated overlap on compact families -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset
variable {X T : Type} [Fintype X] [Nonempty X] [TopologicalSpace T]
  {P Q : X → ℝ} {S : Set T}

def midMass (P Q : X → ℝ) (i : X) := (P i)^(1/2:ℝ)*(Q i)^(1-(1/2:ℝ))/moment P Q (1/2)
def scoreDiff (P Q : X → ℝ) (i : X) := log (P i)-log (Q i)
def centeredScore (P Q : X → ℝ) := centeredLog (midMass P Q) (scoreDiff P Q)
def midBound (P Q : X → ℝ) := 1+∑ i, |centeredScore P Q i|
def midVar (P Q : X → ℝ) := ∑ i, midMass P Q i*(centeredScore P Q i)^2
def midConst (P Q : X → ℝ) :=
  2*midBound P Q/(1/2*exp (-(1/2*midBound P Q))*midVar P Q)

theorem mid_pos (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i) :
    0 < moment P Q (1/2) :=
  sum_pos (fun i _ => mul_pos (rpow_pos_of_pos (hp i) _) (rpow_pos_of_pos (hq i) _))
    univ_nonempty

theorem mid_center (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i)
    (hd : ∃ i j, P i < P j ∧ Q j < Q i) :
    Centered (midMass P Q) (centeredScore P Q) (midBound P Q) (midVar P Q) := by
  have hz := mid_pos hp hq
  have hu (i) : 0 < midMass P Q i := div_pos
    (mul_pos (rpow_pos_of_pos (hp i) _) (rpow_pos_of_pos (hq i) _)) hz
  have hn : ∑ i, midMass P Q i = 1 := by
    unfold midMass; rw [← sum_div]; exact div_self hz.ne'
  refine ⟨fun i => (hu i).le,hn,?_,?_,rfl,?_,by unfold midBound; positivity⟩
  · simp only [centeredScore,centeredLog,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul,drift,sub_self]
  · intro i
    exact (single_le_sum (f := fun j => |centeredScore P Q j|) (fun _ _ => abs_nonneg _)
      (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  · obtain ⟨i,j,h1,h2⟩ := hd
    have h : ∃ k, centeredScore P Q k ≠ 0 := by
      by_contra! he
      have hi := he i
      have hj := he j
      simp only [centeredScore,centeredLog,scoreDiff] at hi hj
      linarith only [hi,hj,log_lt_log (hp _) h1,log_lt_log (hq _) h2]
    obtain ⟨k,hk⟩ := h
    exact sum_pos' (fun y _ => mul_nonneg (hu y).le (sq_nonneg _))
      ⟨k,mem_univ _,mul_pos (hu _) (sq_pos_of_ne_zero hk)⟩

theorem half_uniform (P Q : T → X → ℝ) (hc : IsCompact S) (hn : S.Nonempty)
    (hp : ∀ x ∈ S, ∀ i, 0 < P x i) (hq : ∀ x ∈ S, ∀ i, 0 < Q x i)
    (hd : ∀ x ∈ S, ∃ i j, P x i < P x j ∧ Q x j < Q x i)
    (hP : ∀ i, ContinuousOn (fun x => P x i) S)
    (hQ : ∀ i, ContinuousOn (fun x => Q x i) S) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ n : ℕ,
      √((n:ℝ)+1)*shiftedBill (P x) (Q x) n a b ≤
        C*√(a*b)*moment (P x) (Q x) (1/2)^n := by
  have hz (x) (hx : x ∈ S) := mid_pos (hp x hx) (hq x hx)
  have h (x) (hx : x ∈ S) := mid_center (hp x hx) (hq x hx) (hd x hx)
  have hr (i) : ContinuousOn
      (fun x => P x i ^ (1/2:ℝ) * Q x i ^ (1-(1/2:ℝ))) S :=
    ((hP i).rpow_const (fun x hx => .inl (hp x hx i).ne')).mul
      ((hQ i).rpow_const (fun x hx => .inl (hq x hx i).ne'))
  have hm : ContinuousOn (fun x => moment (P x) (Q x) (1/2)) S :=
    continuousOn_finsetSum _ fun i _ => hr i
  have hu (i) : ContinuousOn (fun x => midMass (P x) (Q x) i) S :=
    (hr i).div hm (fun x hx => (hz x hx).ne')
  have hl (i) : ContinuousOn (fun x => scoreDiff (P x) (Q x) i) S :=
    ((hP i).log (fun x hx => (hp x hx i).ne')).sub ((hQ i).log (fun x hx => (hq x hx i).ne'))
  have hd' : ContinuousOn (fun x => drift (midMass (P x) (Q x)) (scoreDiff (P x) (Q x))) S :=
    continuousOn_finsetSum _ fun i _ => (hu i).mul (hl i)
  have hf (i) : ContinuousOn (fun x => centeredScore (P x) (Q x) i) S := (hl i).sub hd'
  have hv : ContinuousOn (fun x => midVar (P x) (Q x)) S :=
    continuousOn_finsetSum _ fun i _ => (hu i).mul ((hf i).pow 2)
  have hb : ContinuousOn (fun x => midBound (P x) (Q x)) S :=
    continuousOn_const.add (continuousOn_finsetSum _ fun i _ => (hf i).abs)
  have ht : ContinuousOn (fun x => midConst (P x) (Q x)) S := by
    unfold midConst
    refine (continuousOn_const.mul hb).div
      ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hb).neg)).mul hv) ?_
    intro x hx
    have hv' := (h x hx).pos
    exact ne_of_gt (by positivity)
  obtain ⟨y,hy,hy'⟩ := hc.exists_isMaxOn hn ht
  refine ⟨midConst (P y) (Q y),?_,?_⟩
  · have hb' := (h y hy).size
    have hv' := (h y hy).pos
    unfold midConst
    positivity
  intro x hx a b ha hb n
  refine ((tilt_of_powers (hp x hx) (hq x hx) (hz x hx) (1/2)).offset
    (h x hx) ha hb n).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hy' hx) (sqrt_nonneg _))
    (pow_nonneg (hz x hx).le _)

end
end RenewalQEC.Distance.SuppG
