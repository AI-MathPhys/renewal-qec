import RenewalQEC.GVariableTilt

/-! # G.2. The overlap upper bound does not need a stationary tilt -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset
variable {X T : Type} [Fintype X] [Nonempty X] [TopologicalSpace T]
  {P Q : X → ℝ} {S : Set T} {t : ℝ}

theorem moving_bound (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i)
    (hd : ∃ i j, P i < P j ∧ Q j < Q i) (ht : t ∈ Set.Icc (1/4:ℝ) (3/4)) (n : ℕ) :
    √((n:ℝ)+1)*overlap P Q n ≤ tiltConst P Q t * moment P Q t ^ n := by
  let μ := tiltMass P Q t
  let l := scoreDiff P Q
  let u := (n:ℝ)*drift μ l
  have h := tilt_center (t := t) hp hq hd
  have hz := tilt_pos (t := t) hp hq
  have hh : Tilt P Q μ l (moment P Q t) t := tilt_of_powers hp hq hz t
  have hx (s : ℝ) : loss t s ≤ -(1/4*|s|) := by
    unfold loss
    rcases le_total 0 s with he|he
    · rw [abs_of_nonneg he,min_eq_right (by linarith)]
      nlinarith [ht.1]
    rw [abs_of_nonpos he,min_eq_left (by linarith)]
    nlinarith [ht.2]
  rw [hh.identity h.nn,mul_left_comm _ (moment P Q t ^ n),mul_comm (moment P Q t ^ n)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz.le _)
  refine le_trans ?_ (h.top (by norm_num : (0:ℝ) < 1/4) n u)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (sqrt_nonneg _)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (prod_nonneg fun _ _ => h.nn _)
  have he : u+total (centeredLog μ l) x = total l x := by
    simp only [u,total,centeredLog,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  exact (hx _).trans_eq (by change _ = -(1/4*|u+total (centeredLog μ l) x|); rw [he])

end
end RenewalQEC.Distance.SuppG
