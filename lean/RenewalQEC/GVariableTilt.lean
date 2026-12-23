import RenewalQEC.GUniformHalf

/-! # G.2. Centering at any tilt in a compact interior interval -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset
variable {X T : Type} [Fintype X] [Nonempty X] [TopologicalSpace T]
  {P Q : X → ℝ} {S : Set T} {t : ℝ}

def tiltMass (P Q : X → ℝ) (t : ℝ) (i : X) := (P i)^t*(Q i)^(1-t)/moment P Q t
def fluctuation (P Q : X → ℝ) (t : ℝ) := centeredLog (tiltMass P Q t) (scoreDiff P Q)
def tiltBound (P Q : X → ℝ) (t : ℝ) := 1+∑ i, |fluctuation P Q t i|
def tiltVar (P Q : X → ℝ) (t : ℝ) := ∑ i, tiltMass P Q t i*(fluctuation P Q t i)^2
def tiltConst (P Q : X → ℝ) (t : ℝ) :=
  2*tiltBound P Q t/(1/4*exp (-(1/4*tiltBound P Q t))*tiltVar P Q t)

theorem tilt_pos (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i) :
    0 < moment P Q t :=
  sum_pos (fun i _ => mul_pos (rpow_pos_of_pos (hp i) _) (rpow_pos_of_pos (hq i) _))
    univ_nonempty

theorem tilt_center (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i)
    (hd : ∃ i j, P i < P j ∧ Q j < Q i) :
    Centered (tiltMass P Q t) (fluctuation P Q t) (tiltBound P Q t) (tiltVar P Q t) := by
  have hz := tilt_pos (t := t) hp hq
  have hu (i) : 0 < tiltMass P Q t i := div_pos
    (mul_pos (rpow_pos_of_pos (hp i) _) (rpow_pos_of_pos (hq i) _)) hz
  have hn : ∑ i, tiltMass P Q t i = 1 := by
    unfold tiltMass; rw [← sum_div]; exact div_self hz.ne'
  refine ⟨fun i => (hu i).le,hn,?_,?_,rfl,?_,by unfold tiltBound; positivity⟩
  · simp only [fluctuation,centeredLog,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul,drift,sub_self]
  · intro i
    exact (single_le_sum (f := fun j => |fluctuation P Q t j|) (fun _ _ => abs_nonneg _)
      (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  · obtain ⟨i,j,h1,h2⟩ := hd
    have h : ∃ k, fluctuation P Q t k ≠ 0 := by
      by_contra! he
      have hi := he i
      have hj := he j
      simp only [fluctuation,centeredLog,scoreDiff] at hi hj
      linarith only [hi,hj,log_lt_log (hp _) h1,log_lt_log (hq _) h2]
    obtain ⟨k,hk⟩ := h
    exact sum_pos' (fun y _ => mul_nonneg (hu y).le (sq_nonneg _))
      ⟨k,mem_univ _,mul_pos (hu _) (sq_pos_of_ne_zero hk)⟩

end
end RenewalQEC.Distance.SuppG
