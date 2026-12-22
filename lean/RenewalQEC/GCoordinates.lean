import RenewalQEC.GPairBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # G.3. Root coordinates on the interval [0.03,0.10] -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real

def J := Set.Icc (0.03:ℝ) 0.10
def U (v : ℝ) := √(0.91+0.03*v)
def R (v : ℝ) := √(0.03*(1-v))
def V (v : ℝ) := √(0.03*v)
def F (v : ℝ) := log ((U v+V v)/R v)
def variance (v w : ℝ) := (U v-U w)^2 + 2*(R v-R w)^2 + (V v-V w)^2
def rho (v w : ℝ) := U v*U w + 2*R v*R w + V v*V w + 0.03

variable {v w : ℝ}

theorem coords (hv : v ∈ J) :
    U v ^ 2 = 0.91+0.03*v ∧ R v ^ 2 = 0.03*(1-v) ∧ V v ^ 2 = 0.03*v ∧
    0 < U v ∧ 0 < R v ∧ 0 < V v ∧ 3*V v ≤ R v := by
  obtain ⟨hl,hu⟩ := hv
  have ha : 0 < 0.91+0.03*v := by linarith
  have hb : 0 < 0.03*(1-v) := by linarith
  have hc : 0 < 0.03*v := by linarith
  unfold U R V
  refine ⟨sq_sqrt ha.le,sq_sqrt hb.le,sq_sqrt hc.le,by positivity,
    by positivity,by positivity,?_⟩
  rw [le_sqrt (by positivity) hb.le,mul_pow,sq_sqrt hc.le]
  linarith

theorem logs {f g : ℝ → ℝ} {x y a c : ℝ} (hx : a ≤ x) (hy : a ≤ y)
    (hd : ∀ z, a ≤ z → HasDerivAt f (g z) z) (hc : ∀ z, a ≤ z → |g z| ≤ c) :
    |f x-f y| ≤ c*|x-y| := by
  have aux {u v : ℝ} (hu : a ≤ u) (h : u < v) : |f v-f u| ≤ c*|v-u| := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z hz => (hd z (hu.trans hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (hu.trans hz.1.le))
    have hl := hc z (hu.trans hz.1.le)
    rw [he,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h.ne'))] at hl
    exact hl
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_sub_comm,abs_sub_comm x]; exact aux hx h
  · simp
  · exact aux hy h

def curve (x : ℝ) := log (√(0.91+x^2)+x)

theorem curve_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |curve x-curve y| ≤ 1.049*|x-y| := by
  refine logs (g := fun z => 1/√(0.91+z^2)) hx hy ?_ ?_
  · intro z hz
    have hh : 0 < 0.91+z^2 := by positivity
    have hd := ((((hasDerivAt_id' z).pow 2).const_add 0.91).sqrt hh.ne').add (hasDerivAt_id' z)
    have h1 : 0 < √(0.91+z^2)+z := by positivity
    convert hd.log h1.ne' using 1
    dsimp
    field_simp
    ring
  · intro z _
    dsimp
    rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    nlinarith [sq_nonneg z]

theorem F_bound (hv : v ∈ J) (hw : w ∈ J) :
    |F v-F w| ≤ 1.049*|V v-V w| + 6.087*|R v-R w| := by
  have h {a} (ha : a ∈ J) : F a = curve (V a)-log (R a) ∧ √0.027 ≤ R a := by
    obtain ⟨_,h2,h3,h4,h5,h6,_⟩ := coords ha
    have hu := ha.2
    unfold F curve
    rw [log_div (by positivity) h5.ne',h3]
    exact ⟨rfl,(sqrt_le_iff.mpr ⟨h5.le,by linarith⟩)⟩
  have hl : |log (R v)-log (R w)| ≤ 6.087*|R v-R w| := by
    have h0 : (0:ℝ) < √0.027 := by positivity
    refine logs (g := fun z => z⁻¹) (h hv).2 (h hw).2
      (fun z hz => hasDerivAt_log (h0.trans_le hz).ne') ?_
    intro z hz
    have hz' := h0.trans_le hz
    dsimp only
    rw [abs_of_pos (by positivity),inv_eq_one_div,div_le_iff₀ hz']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 6.087))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by norm_num)]; norm_num
  rw [(h hv).1,(h hw).1,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add
    (curve_bound (coords hv).2.2.2.2.2.1.le (coords hw).2.2.2.2.2.1.le) hl)

theorem F_square (hv : v ∈ J) (hw : w ∈ J) : (F v-F w)^2 ≤ 7.76*variance v w := by
  obtain ⟨_,hv1,hv2,_,hr,hs,hv3⟩ := coords hv
  obtain ⟨_,hw1,hw2,_,hr',hs',hw3⟩ := coords hw
  have he : (R v-R w)*(R v+R w) = (V w-V v)*(V v+V w) := by linarith
  have hl : 3*|R v-R w| ≤ |V v-V w| := by
    have ha := congrArg abs he
    rw [abs_mul,abs_mul,abs_of_pos (add_pos hr hr'),abs_of_pos (add_pos hs hs'),
      abs_sub_comm (V w)] at ha
    apply le_of_mul_le_mul_right _ (add_pos hr hr')
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hv3 hw3) (abs_nonneg (V v-V w))]
  have ha := pow_le_pow_left₀ (abs_nonneg _) (F_bound hv hw) 2
  rw [sq_abs] at ha
  unfold variance
  generalize V v-V w = x, R v-R w = y at hl ha ⊢
  nlinarith only [ha,sq_abs x,sq_abs y,sq_nonneg (U v-U w),sq_nonneg x,
    mul_nonneg (sub_nonneg.mpr hl) (abs_nonneg y),
    mul_nonneg (sub_nonneg.mpr hl) (abs_nonneg x)]

end
end RenewalQEC.Distance.TwoRecords
