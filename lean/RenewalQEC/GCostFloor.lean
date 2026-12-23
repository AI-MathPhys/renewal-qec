import RenewalQEC.GShiftLine

/-! # G.5. Uniform affinity floor from the common zero hidden mask -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


theorem zero_lower (hv : Valid v q 0) (hw : Valid w q 0) (ha : v ≤ 0.75) (hb : w ≤ 0.75)
    (b : Bool) :
    0.075^2 ≤ measured 0.03 v 0 (flat 2 false,b)*measured 0.03 w 0 (flat 2 false,!b) := by
  change 0.075^2 ≤ measured 0.03 v 0 (masks 0,b)*measured 0.03 w 0 (masks 0,!b)
  rw [read_rows,read_rows]
  cases b <;> norm_num [rows]
  · nlinarith [hv.source.1,hw.source.1,mul_nonneg hv.source.1.le (sub_nonneg.mpr hb)]
  nlinarith [hv.source.1,hw.source.1,mul_nonneg hw.source.1.le (sub_nonneg.mpr ha)]

def dark (q : ℝ) (y : Fin n → Mask 2) :=
  ∏ i, edge q (y i) (flat 2 false) (flat 2 false)

theorem dark_nn (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (y : Fin n → Mask 2) : 0 ≤ dark q y := by
  unfold dark edge
  exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => bern_nn hq _

theorem dark_one (n : ℕ) (q : ℝ) : ∑ y : Fin n → Mask 2, dark q y = 1 := by
  unfold dark
  rw [← Fintype.prod_sum (fun _ : Fin n =>
    fun y => edge q y (flat 2 false) (flat 2 false))]
  simp only [edge_one,prod_const_one]

def stay (v q : ℝ) (z : Record n) :=
  (∏ i, measured 0.03 v 0 (flat 2 false,z.1 i))*dark q z.2

theorem stay_bounds (hv : Valid v q 0) (z : Record n) :
    0 ≤ stay v q z ∧ stay v q z ≤ joint v q 0 z := by
  refine ⟨mul_nonneg (prod_nonneg fun _ _ => measured_nn hv _) (dark_nn hv.early _),?_⟩
  unfold joint
  refine single_le_sum (f := fun h : Hidden (n+1) =>
    (∏ i, measured 0.03 v 0 (h i,z.1 i)) *
      ∏ i : Fin n, edge q (z.2 i) (h i.castSucc) (h i.succ)) ?_
    (mem_univ (fun _ => flat 2 false))
  intro h _
  refine mul_nonneg (prod_nonneg fun _ _ => measured_nn hv _) (prod_nonneg fun i _ => ?_)
  unfold edge
  exact prod_nonneg fun _ _ => bern_nn hv.early _

theorem stay_floor (hv : Valid v q 0) (hw : Valid w q 0) (ha : v ≤ 0.75) (hb : w ≤ 0.75)
    (z : Record n) : 0.075^(n+1)*dark q z.2 ≤ √(joint v q 0 z*joint w q 0 (opposite z)) := by
  obtain ⟨h1,h2⟩ := stay_bounds hv z
  obtain ⟨h3,h4⟩ := stay_bounds hw (opposite z)
  refine le_trans ?_ (sqrt_le_sqrt (mul_le_mul h2 h4 h3 (h1.trans h2)))
  rw [le_sqrt (mul_nonneg (by positivity) (dark_nn hv.early _)) (mul_nonneg h1 h3)]
  unfold stay opposite
  simp only [mul_pow,mul_mul_mul_comm _ (dark q z.2),← prod_mul_distrib]
  rw [← sq (dark q z.2),pow_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa using prod_le_prod (s := univ) (fun _ _ => sq_nonneg (0.075:ℝ))
    (fun i _ => zero_lower hv hw ha hb (z.1 i))

theorem cost_floor (hv : Valid v q 0) (hw : Valid w q 0) (ha : v ≤ 0.75) (hb : w ≤ 0.75)
    (n : ℕ) : 0.15^(n+1) ≤ cost v w q 0 (0 : Word (n+1)) := by
  rw [cost_zero hv hw,H_joint hv hw (by constructor <;> norm_num)]
  have hl : (∑ z : Record n, 0.075^(n+1)*dark q z.2) = 0.15^(n+1) := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,dark_one,mul_one,sum_const,card_univ,nsmul_eq_mul]
    simp [← mul_pow]
    norm_num
  rw [← hl]
  refine sum_le_sum fun z _ => ?_
  have hh := stay_floor hv hw ha hb z
  rw [sqrt_mul (joint_pos hv z).le,sqrt_eq_rpow,sqrt_eq_rpow] at hh
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
  exact hh

end
end RenewalQEC.Distance.Surface.Line
