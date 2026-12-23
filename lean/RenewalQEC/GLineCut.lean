import RenewalQEC.GLineJoin

/-! # G.4. Uniform likelihood bounds at one cut, including empty pieces -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

theorem link_range (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (z : Word n) (y : Word k)
    (u : Hidden n) (x : Hidden k) :
    (∏ i, link q z y u x i) ∈ Set.Icc (4*q^2) (4*(1-q)^2) := by
  cases k with
  | zero =>
    simp only [Fintype.prod_empty]
    constructor <;> nlinarith [hq.1,hq.2]
  | succ k =>
    rw [prod_eq_single_of_mem (0 : Fin (k+1)) (mem_univ _)]
    · rw [link,Fin.val_zero,if_pos rfl]
      have h := emission_range hq (Fin.append z y) (Fin.append u x) (Fin.natAdd n 0)
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    intro j _ hj
    exact if_neg (fun he => hj (Fin.ext he))

theorem F_cut (hv : Valid v q r) (z : Word n) (y : Word k) :
    F v q r (Fin.append z y) ∈ Set.Icc (4*q^2*(F v q r z*F v q r y))
      (4*(1-q)^2*(F v q r z*F v q r y)) := by
  unfold F
  rw [← (join n k).sum_comp (weight v q r (Fin.append z y)),Fintype.sum_prod_type,
    sum_mul_sum,mul_sum,mul_sum (a := 4*(1-q)^2)]
  have he (u : Hidden n) (x : Hidden k) := link_range hv.early z y u x
  constructor <;> refine sum_le_sum fun u _ => ?_ <;>
    rw [mul_sum] <;> refine sum_le_sum fun x _ => ?_
  · change _ ≤ weight v q r (Fin.append z y) (Fin.append u x)
    rw [piece]
    exact mul_le_mul_of_nonneg_right (he u x).1
      (mul_nonneg (weight_nn hv _ _) (weight_nn hv _ _))
  change weight v q r (Fin.append z y) (Fin.append u x) ≤ _
  rw [piece]
  exact mul_le_mul_of_nonneg_right (he u x).2
    (mul_nonneg (weight_nn hv _ _) (weight_nn hv _ _))

def H (n : ℕ) (v w q r t : ℝ) :=
  ∑ z : Word n, (F v q r z)^t*(F w q r (flip z))^(1-t)

theorem H_pos (hv : Valid v q r) (hw : Valid w q r) (n : ℕ) (t : ℝ) :
    0 < H n v w q r t :=
  sum_pos (fun z _ => mul_pos (rpow_pos_of_pos (F_pos hv z) _)
    (rpow_pos_of_pos (F_pos hw _) _)) univ_nonempty

theorem H_zero (v w q r t : ℝ) : H 0 v w q r t = 1 := by
  simp [H,F,weight,Hidden,Word]

theorem merge_power (hv : Valid v q r) (hw : Valid w q r) (z : Word n) (y : Word k) (t : ℝ) :
    Surface.weight t (F v q r z*F v q r y) (F w q r (flip z)*F w q r (flip y)) =
      ((F v q r z)^t*(F w q r (flip z))^(1-t))*((F v q r y)^t*(F w q r (flip y))^(1-t)) := by
  rw [Surface.weight,mul_rpow (F_pos hv _).le (F_pos hv _).le,
    mul_rpow (F_pos hw _).le (F_pos hw _).le,mul_mul_mul_comm]


end
end RenewalQEC.Distance.Surface.Line
