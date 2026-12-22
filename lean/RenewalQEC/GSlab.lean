import RenewalQEC.GCentered

/-! # G.1. Matching finite upper and lower bounds at a centered tilt

A clipped linear test and a sign test replace the normal approximation.
The proof is valid for lattice scores and gives explicit uniform constants. -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset
variable {X : Type} [Fintype X] {μ l : X → ℝ} {B V r : ℝ}

structure Centered (μ l : X → ℝ) (B V : ℝ) : Prop where
  nn : ∀ i, 0 ≤ μ i
  norm : ∑ i, μ i = 1
  mean : ∑ i, μ i*l i = 0
  bound : ∀ i, |l i| ≤ B
  var : ∑ i, μ i*(l i)^2 = V
  pos : 0 < V
  size : 0 < B

theorem Centered.cap (h : Centered μ l B V) : V ≤ B^2 := by
  rw [← h.var]
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((h.bound i).trans (le_abs_self B))) (h.nn i)).trans_eq ?_
  rw [← sum_mul,h.norm,one_mul]

theorem abs_test {s u : ℝ} (h : |u| ≤ 1) : s*u ≤ |s| :=
  (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h)

theorem Centered.spread (h : Centered μ l B V) (n : ℕ) :
    ((n:ℝ)+1)*V/2 ≤ 3*B*√((n:ℝ)+1)*avg μ l (n+1) (fun s => |s|) := by
  let R := B*√((n:ℝ)+1)
  have hb := h.size
  have hv := h.pos
  have hr : B ≤ R := le_mul_of_one_le_right hb.le (one_le_sqrt.mpr (by simp))
  have hr' := hb.trans_le hr
  let f (s : ℝ) := max (-(3*R)) (min (3*R) s)
  have hf : Monotone f := fun _ _ h' => max_le_max le_rfl (min_le_min le_rfl h')
  have hu (s : ℝ) : |f s| ≤ 3*R := abs_le.mpr
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have he (s : ℝ) (hs : |s| ≤ 3*R) : f s = s :=
    by rw [show f s = max (-(3*R)) (min (3*R) s) from rfl,
      min_eq_right (abs_le.mp hs).2,max_eq_right (abs_le.mp hs).1]
  let a (s : ℝ) := ∑ i, μ i*(l i*(f (s+l i)-f s))
  have ha (s : ℝ) : -(V/(4*R^2))*s^2 + V ≤ a s := by
    by_cases hs : |s| ≤ 2*R
    · have h1 (i : X) : f (s+l i) = s+l i := he _ ((abs_add_le _ _).trans
        (by linarith [h.bound i]))
      have he' : a s = V := by
        simp only [a,h1,he s (by linarith),add_sub_cancel_left,← sq,h.var]
      rw [he']
      exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    · have h2 : 4*R^2 ≤ s^2 := by nlinarith [lt_of_not_ge hs,sq_abs s]
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ V/(4*R^2))
      rw [div_mul_cancel₀ _ (by positivity)] at h3
      refine le_trans (by linarith : -(V/(4*R^2))*s^2+V ≤ 0) ?_
      refine sum_nonneg fun i _ => mul_nonneg (h.nn i) ?_
      rcases le_total 0 (l i) with h1|h1
      · exact mul_nonneg h1 (sub_nonneg.mpr (hf (by linarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos h1 (sub_nonpos.mpr (hf (by linarith)))
  have h1 : V/2 ≤ avg μ l n a := by
    refine le_trans ?_ (mono h.nn ha)
    rw [linear μ l n (fun s => s^2) (fun _ => V) (-(V/(4*R^2))),
      second h.norm h.mean,h.var,const h.norm,neg_mul,div_mul_eq_mul_div]
    have e : R^2=B^2*((n:ℝ)+1) := by rw [show R=B*_ from rfl,mul_pow,sq_sqrt (by positivity)]
    rw [neg_add_eq_sub,le_sub_comm,div_le_iff₀ (by positivity),e]
    nlinarith only [mul_le_mul_of_nonneg_left h.cap (by positivity : 0 ≤ (n:ℝ)*V),
      mul_nonneg hv.le (sq_nonneg B),mul_nonneg hv.le (by positivity : 0 ≤ (n:ℝ)*B^2)]
  have h2 := centered_exchange h.mean n f
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n:ℝ)+1)).trans ?_
  change _ * avg μ l n (fun s => ∑ i, μ i*(l i*(f (s+l i)-f s))) ≤ _
  rw [← h2, mul_assoc 3 B,avg,avg,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm (3*R)]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => h.nn _)
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm (3*R)]
  exact mul_le_mul_of_nonneg_left (hu _) (abs_nonneg _)

theorem Centered.bottom (h : Centered μ l B V) (n : ℕ) :
    V/(12*B^2*exp B) ≤ √((n:ℝ)+1)*avg μ l n (fun s => exp (-|s|)) := by
  let f (s : ℝ) : ℝ := if 0 ≤ s then 1 else -1
  have he (s : ℝ) : s*f s = |s| := by
    unfold f; split
    · rename_i ha; rw [abs_of_nonneg ha,mul_one]
    · rename_i ha; rw [abs_of_neg (lt_of_not_ge ha)]; ring
  have hb := h.size
  have hu (s : ℝ) : (∑ i, μ i*(l i*(f (s+l i)-f s))) ≤
      2*B*exp B*exp (-|s|) := by
    conv_rhs => rw [← one_mul (2*B*exp B*exp (-|s|)),← h.norm,sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h.nn i)
    have hi := abs_le.mp (h.bound i)
    by_cases ha : |s| ≤ B
    · have hl : 2*B ≤ 2*B*exp B*exp (-|s|) := by
        rw [mul_assoc,← exp_add]
        exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by linarith))
      apply le_trans _ hl
      unfold f; split_ifs <;> linarith
    · have hh : f (s+l i) = f s := by
        unfold f
        rw [not_le,lt_abs] at ha
        split_ifs <;> rcases ha with ha|ha <;> first | rfl | linarith
      rw [hh,sub_self,mul_zero]
      positivity
  have h1 := mono (l := l) (n := n) h.nn hu
  have h2 := centered_exchange h.mean n f
  simp only [he] at h2
  have h3 := h.spread n
  rw [h2] at h3
  have h4 : avg μ l n (fun s => 2*B*exp B*exp (-|s|)) =
      2*B*exp B*avg μ l n (fun s => exp (-|s|)) := by
    rw [avg,avg,mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [h4] at h1
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
  linarith only [h3,mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ 3*B*√((n:ℝ)+1)*((n:ℝ)+1))]

end
end RenewalQEC.Distance.SuppG
