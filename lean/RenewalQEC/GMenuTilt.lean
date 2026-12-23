import RenewalQEC.GPlacement
import RenewalQEC.GZLimit
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # G.5. Differentiation on common support and the two endpoint inequalities -/
namespace RenewalQEC.Distance.Surface.Match
noncomputable section
open Real Finset
variable {X : Type} [Fintype X] {a b : X → ℝ} {t : ℝ}

def score (a b : X → ℝ) (x : X) := log (a x)-log (b x)
def law (a b : X → ℝ) (t : ℝ) (x : X) := commonWeight t (a x) (b x)/shared a b t

theorem law_total (h : 0 < shared a b t) : ∑ x, law a b t x = 1 := by
  simp only [law,← sum_div]
  exact div_self h.ne'

theorem law_nn (h : 0 < shared a b t) (x) : 0 ≤ law a b t x :=
  div_nonneg (common_nonneg _ _ _) h.le

theorem log_slope (h : 0 < shared a b t) :
    HasDerivAt (fun u => log (shared a b u)) (∑ x, law a b t x*score a b x) t := by
  have hd (x : X) (_ : x ∈ univ) :
      HasDerivAt (fun u => commonWeight u (a x) (b x))
        (commonWeight t (a x) (b x)*score a b x) t := by
    by_cases hh : 0 < a x ∧ 0 < b x
    · have he (u : ℝ) : commonWeight u (a x) (b x) =
          exp (u*score a b x+log (b x)) := by
        rw [commonWeight,if_pos hh,weight,rpow_def_of_pos hh.1,rpow_def_of_pos hh.2,
          ← exp_add,score]
        congr 1
        ring
      simp only [he]
      simpa using (((hasDerivAt_id' t).mul_const (score a b x)).add_const (log (b x))).exp
    simp only [commonWeight,if_neg hh,zero_mul]
    exact hasDerivAt_const _ _
  have hs : HasDerivAt (shared a b)
      (∑ x, commonWeight t (a x) (b x)*score a b x) t := HasDerivAt.fun_sum hd
  simp only [law,div_mul_eq_mul_div,← sum_div]
  exact hs.log h.ne'

theorem endpoints {f : ℝ → ℝ} {s : ℝ} (ht : t ∈ rangeT)
    (hm : IsMinOn f rangeT t) (hd : HasDerivAt f s t) :
    0 ≤ (1-t)*s ∧ 0 ≤ -t*s := by
  have hh (u : ℝ) (hu : u ∈ rangeT) : 0 ≤ (u-t)*s := by
    have hc : Convex ℝ rangeT := convex_Icc _ _
    have h := hm.localize.hasFDerivWithinAt_nonneg
      hd.hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hc.segment_subset ht hu))
    simpa using h
  exact ⟨hh 1 ⟨zero_le_one,le_rfl⟩,by simpa using hh 0 ⟨le_rfl,zero_le_one⟩⟩

theorem factors (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hs : ∀ x, 0 < a x ↔ 0 < b x) (h : 0 < shared a b t) :
    SuppG.Tilt a b (law a b t) (score a b) (shared a b t) t := by
  refine ⟨h,?_,?_⟩ <;> intro x <;>
    rw [law,mul_div_cancel₀ _ h.ne',commonWeight,score] <;> by_cases hx : 0 < a x
  · rw [if_pos ⟨hx,(hs x).mp hx⟩,weight,rpow_def_of_pos hx,rpow_def_of_pos ((hs x).mp hx),
      ← exp_add,← exp_add]
    convert (exp_log hx).symm using 2
    ring
  · rw [if_neg (fun e => hx e.1),zero_mul]
    exact (ha x).antisymm' (not_lt.mp hx)
  · rw [if_pos ⟨hx,(hs x).mp hx⟩,weight,rpow_def_of_pos hx,rpow_def_of_pos ((hs x).mp hx),
      ← exp_add,← exp_add]
    convert (exp_log ((hs x).mp hx)).symm using 2
    ring
  · rw [if_neg (fun e => hx e.1),zero_mul]
    exact (hb x).antisymm' (not_lt.mp (mt (hs x).mpr hx))

end
end RenewalQEC.Distance.Surface.Match
