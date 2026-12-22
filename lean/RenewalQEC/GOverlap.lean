import RenewalQEC.GUpper

/-! # G.1, step 2. Product overlap at an interior stationary tilt -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset
variable {X : Type} [Fintype X] {A C μ l : X → ℝ} {B V r t Z : ℝ}

/-- Pointwise factorization of two product laws under an exponential tilt. -/
structure Tilt (A C μ l : X → ℝ) (Z t : ℝ) : Prop where
  base : 0 < Z
  left : ∀ i, A i = Z*μ i*exp ((1-t)*l i)
  right : ∀ i, C i = Z*μ i*exp (-t*l i)

omit [Fintype X] in
theorem tilt_of_powers (ha : ∀ i, 0 < A i) (hc : ∀ i, 0 < C i) (hz : 0 < Z) (t : ℝ) :
    Tilt A C (fun i => A i ^ t * C i ^ (1-t)/Z)
      (fun i => log (A i)-log (C i)) Z t := by
  refine ⟨hz,?_,?_⟩ <;> intro i <;>
    rw [mul_div_cancel₀ _ hz.ne',rpow_def_of_pos (ha i),rpow_def_of_pos (hc i),
        ← exp_add,← exp_add]
  · convert (exp_log (ha i)).symm using 2
    ring
  · convert (exp_log (hc i)).symm using 2
    ring

omit [Fintype X] in
theorem product_weight {a : ℝ} (h : ∀ i, A i = Z*μ i*exp (a*l i))
    {n : ℕ} (x : Fin n → X) :
    iidMass A x = Z^n*iidMass μ x*exp (a*total l x) := by
  simp only [iidMass,h,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    total,mul_sum,exp_sum]

def loss (t s : ℝ) := min ((1-t)*s) (-t*s)

theorem Tilt.identity (H : Tilt A C μ l Z t) (hp : ∀ i, 0 ≤ μ i) (n : ℕ) :
    overlap A C n = Z^n*avg μ l n (fun s => exp (loss t s)) := by
  rw [overlap,avg,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h := H.base
  have hx : 0 ≤ iidMass μ x := prod_nonneg fun _ _ => hp _
  rw [product_weight H.left,product_weight H.right,← mul_assoc,loss,
    exp_strictMono.monotone.map_min,mul_min_of_nonneg _ _ (by positivity)]

theorem Tilt.sharp (H : Tilt A C μ l Z t) (h : Centered μ l B V)
    (hr : 0 < r) (ht : r ≤ t) (hu : t ≤ 1-r) (n : ℕ) :
    V/(12*B^2*exp B)*Z^n ≤ √((n:ℝ)+1)*overlap A C n ∧
    √((n:ℝ)+1)*overlap A C n ≤ (2*B/(r*exp (-(r*B))*V))*Z^n := by
  have hZ := H.base
  have hl (s : ℝ) : -|s| ≤ loss t s ∧ loss t s ≤ -(r*|s|) := by
    unfold loss
    rcases le_total 0 s with h'|h'
    · rw [abs_of_nonneg h',min_eq_right (by linarith)]
      constructor <;> nlinarith
    · rw [abs_of_nonpos h',min_eq_left (by linarith)]
      constructor <;> nlinarith
  rw [H.identity h.nn,mul_left_comm _ (Z^n),mul_comm (Z^n)]
  constructor
  · exact mul_le_mul_of_nonneg_right ((h.bottom n).trans
      (mul_le_mul_of_nonneg_left (mono h.nn (fun s => exp_le_exp.mpr (hl s).1)) (sqrt_nonneg _)))
        (by positivity)
  · have hh := h.top hr n 0
    simp only [zero_add] at hh
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (mono h.nn (fun s => exp_le_exp.mpr (hl s).2)) (sqrt_nonneg _)).trans hh) (by positivity)

/-- Strict interior minimizers are stationary. The two endpoint values
can be compared with any witness tilt to certify interiority. -/
def moment (A C : X → ℝ) (t : ℝ) := ∑ i, A i ^ t * C i ^ (1-t)

theorem stationary (ha : ∀ i, 0 < A i) (hc : ∀ i, 0 < C i)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hm : ∀ u ∈ Set.Icc (0:ℝ) 1, moment A C t ≤ moment A C u) :
    ∑ i, A i ^ t * C i ^ (1-t) / moment A C t * (log (A i)-log (C i)) = 0 := by
  let L (i : X) := log (A i) - log (C i)
  have e (i : X) (u : ℝ) : A i ^ u * C i ^ (1-u) = exp (u*L i+log (C i)) := by
    rw [rpow_def_of_pos (ha i),rpow_def_of_pos (hc i),← exp_add]
    unfold L
    ring_nf
  have h (i : X) (_ : i ∈ univ) : HasDerivAt (fun u : ℝ => A i ^ u * C i ^ (1-u))
      (A i ^ t * C i ^ (1-t)*L i) t := by
    simp only [e]
    simpa using (((hasDerivAt_id' t).mul_const (L i)).add_const (log (C i))).exp
  have h' : HasDerivAt (moment A C) (∑ i, A i ^ t * C i ^ (1-t)*L i) t :=
    HasDerivAt.fun_sum h
  have hmin : IsLocalMin (moment A C) t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using hm u ⟨hu.1.le,hu.2.le⟩
  have hz := hmin.hasDerivAt_eq_zero h'
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [show (∑ i, A i ^ t * C i ^ (1-t)*(log (A i)-log (C i))) = 0 from hz,zero_div]

end
end RenewalQEC.Distance.SuppG
