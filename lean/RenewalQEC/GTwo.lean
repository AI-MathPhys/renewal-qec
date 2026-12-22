import RenewalQEC.GCounts
import RenewalQEC.GOracle

/-! # G.2. The weighted truncated moment (G2) on the full four-word law -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset
open Interval (Words wt wt_nonneg wt_pos wt_sum Concentrated kernel)
variable {μ g : Boundary → ℝ} {r : ℝ}

/-- The score is twice the log of the product of square-root odds.
The residual counts exactly equal the counts minus their expectations. -/
def integrand {d : ℕ} (μ g : Boundary → ℝ) (z : Words d) :=
  let S := 2*log (wt g z)
  if S ≤ log 2 then exp (S/2)*(1+fluct μ z/√(d:ℝ)) else 0

theorem g2 (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hg : ∀ i, 0 < g i) (hs : Concentrated μ g r 1) (hr : 0 < r)
    (d : ℕ) (hd : 0 < d) :
    ∑ z : Words d, wt μ z * integrand μ g z ≤ (136/r)/√(d:ℝ) := by
  have h (z : Words d) : wt μ z * integrand μ g z ≤
      2*(wt μ z*kernel (wt g z)) + (2/√(d:ℝ))*(wt μ z*kernel (wt g z)*fluct μ z) := by
    have ha := wt_pos hg z
    have hb := wt_nonneg hp z
    have hc := kernel_nn ha
    have hf : 0 ≤ fluct μ z := sum_nonneg fun _ _ => abs_nonneg _
    simp only [integrand]
    split
    · rename_i hl
      have he : wt g z ^ 2 ≤ 2 := by
        rw [← log_le_log_iff (by positivity) (by norm_num),log_pow]; norm_num; exact hl
      have hu : wt g z ≤ 2*kernel (wt g z) := by
        rw [kernel,mul_min_of_nonneg _ _ (by norm_num)]
        apply le_min (by linarith)
        rw [← mul_div_assoc,le_div_iff₀ ha]; nlinarith
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log ha]
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1+fluct μ z/√(d:ℝ))) hb) ?_
      exact le_of_eq (by ring)
    · rw [mul_zero]; positivity
  have h1 := hs (by norm_num : (0:ℝ) < 1) d
  simp only [one_mul,one_pow,mul_one] at h1
  have h2 : r*(∑ z : Words d, wt μ z*kernel (wt g z)*fluct μ z) ≤ 64 := by
    have h' := weighted_fluct hp hn hg hs hr (d/2) (d-d/2) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : d/2 ≤ d)] at h'
  have h3 : 0 ≤ ∑ z : Words d, wt μ z*kernel (wt g z) :=
    sum_nonneg fun z _ => mul_nonneg (wt_nonneg hp z) (kernel_nn (wt_pos hg z))
  have hu := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt (by linarith : (d:ℝ) ≤ (d:ℝ)+1)) h3) hr.le).trans h1
  refine (sum_le_sum fun z _ => h z).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  field_simp
  linarith

end
end RenewalQEC.Distance.SuppG

namespace RenewalQEC.Distance.Law
noncomputable section
open Interval Real Finset SuppG
variable {K m : ℕ} {p r : ℝ} (P Q : Law K m p)

def nu (t : Bool) (i : Boundary) := P.tilted Q t i/P.tiltSum Q

theorem tilt_pos : 0 < P.tiltSum Q := (P.tilted_sum Q true) ▸
  sum_pos (fun i _ => P.tilted_pos Q true i) univ_nonempty

theorem G2 (t : Bool) (hr : 0 < r)
    (hx : r ≤ P.a * (√Q.b / √Q.a)) (hy : r ≤ P.c * (√Q.b / √Q.c))
    (hsep : 2*√Q.c ≤ √Q.a) (d : ℕ) (hd : 0 < d) :
    ∑ z : Words d, wt (P.nu Q t) z * integrand (P.nu Q t) (Q.oddsRoot t) z ≤
      (136*P.tiltSum Q/r)/√(d:ℝ) := by
  have hm := P.tilt_pos Q
  have ha (i) : 0 ≤ P.nu Q t i := div_nonneg (P.tilted_pos Q t i).le hm.le
  have hn : ∑ i, P.nu Q t i = 1 := by
    simp only [nu,← sum_div,P.tilted_sum Q,div_self hm.ne']
  have hs : Concentrated (P.nu Q t) (Q.oddsRoot t) (r/P.tiltSum Q) 1 := by
    intro u hu n
    have he (z : Words n) : wt (P.nu Q t) z = wt (P.tilted Q t) z/(P.tiltSum Q)^n := by
      simp [wt,nu,prod_div_distrib]
    simp only [he,div_mul_eq_mul_div,← sum_div,one_pow,mul_one]
    have hh := (P.atom_concentration Q t hr hx hy hsep).1 hu n
    rw [pow_succ] at hh
    field_simp
    linarith
  refine (g2 ha hn (Q.root_pos t) hs (div_pos hr hm) d hd).trans_eq ?_
  rw [div_div_eq_mul_div]

end
end RenewalQEC.Distance.Law
