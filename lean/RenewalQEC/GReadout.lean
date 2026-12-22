import RenewalQEC.GSurface
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # G.5. Independent binary readout and the derivative of a tilted log moment -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset SuppG
variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {q t : ℝ} (τ : I → Equiv.Perm Y)

def bitProb (b : Bool) (q : ℝ) := if b then q else 1-q

def readout (p : X → Y → ℝ) (b : X → Y → I → Bool) (q : ℝ) (y : Y) :=
  ∑ x, p x y * ∏ i, bitProb (b x y i) q

def slope (τ : I → Equiv.Perm Y) (p : Y → ℝ) (q : ℝ) (y : Y) :=
  (∑ i, (p (τ i y)-p y))/(1-2*q)

theorem bit_slope (b : Bool) (hq : 0 < 1-2*q) :
    HasDerivAt (bitProb b) ((bitProb (!b) q-bitProb b q)/(1-2*q)) q := by
  cases b
  · have h : (q-(1-q))/(1-2*q) = -1 := (div_eq_iff hq.ne').mpr (by ring)
    simpa [bitProb,h] using (hasDerivAt_id' q).const_sub 1
  · have h : (1-q-q)/(1-2*q) = 1 := (div_eq_iff hq.ne').mpr (by ring)
    simpa [bitProb,h] using hasDerivAt_id' q

omit [Fintype Y] in
theorem readout_slope (p : X → Y → ℝ) (b : X → Y → I → Bool)
    (hp : ∀ i x y, p x (τ i y) = p x y)
    (hb : ∀ i x y, b x (τ i y) i = !(b x y i))
    (he : ∀ i x y j, j ≠ i → b x (τ i y) j = b x y j)
    (hq : 0 < 1-2*q) (y : Y) :
    HasDerivAt (fun r => readout p b r y) (slope τ (readout p b q) q y) q := by
  classical
  let f (x : X) (r : ℝ) (z : Y) := p x z * ∏ i, bitProb (b x z i) r
  have h (x : X) (_ : x ∈ univ) :
      HasDerivAt (fun r => f x r y) (slope τ (f x q) q y) q := by
    have hd := (HasDerivAt.fun_finsetProd (u := univ) (f := fun i => bitProb (b x y i))
      (fun i _ => bit_slope _ hq)).const_mul (p x y)
    refine hd.congr_deriv ?_
    rw [mul_sum,slope,sum_div]
    refine sum_congr rfl fun i _ => ?_
    have hh : (∏ j ∈ univ.erase i, bitProb (b x (τ i y) j) q) =
        ∏ j ∈ univ.erase i, bitProb (b x y j) q :=
      prod_congr rfl fun j hj => by rw [he i x y j (mem_erase.mp hj).1]
    unfold f
    rw [hp,← mul_prod_erase _ (fun j => bitProb (b x (τ i y) j) q) (mem_univ i),
      ← mul_prod_erase _ (fun j => bitProb (b x y j) q) (mem_univ i),hh,hb,smul_eq_mul]
    ring
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  simp only [slope,← sum_div,readout,f,← sum_sub_distrib]
  rw [sum_comm]

def gap (t u v : ℝ) := t*u+(1-t)*v-weight t u v

theorem gap_bounds {u v : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ gap t u v ∧ gap t u v ≤ |u-v| := by
  obtain ⟨h,h'⟩ := between ht hu hv
  refine ⟨sub_nonneg.mpr h',?_⟩
  unfold gap
  rcases le_total u v with h1|h1
  · rw [min_eq_left h1] at h
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    nlinarith [mul_le_mul_of_nonneg_left h1 ht.1]
  · rw [min_eq_right h1] at h
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2)]

def localGap (τ : I → Equiv.Perm Y) (P Q : Y → ℝ) (t : ℝ) (y : Y) :=
  ∑ j, gap t (P (τ j y)/P y) (Q (τ j y)/Q y)

theorem log_slope [Nonempty Y] (P Q : ℝ → Y → ℝ) (t : ℝ)
    (hp : ∀ y, 0 < P q y) (hr : ∀ y, 0 < Q q y)
    (hP : ∀ y, HasDerivAt (fun r => P r y) (slope τ (P q) q y) q)
    (hQ : ∀ y, HasDerivAt (fun r => Q r y) (slope τ (Q q) q y) q) :
    HasDerivAt (fun r => log (moment (P r) (Q r) t))
      (((∑ y, weight t (P q y) (Q q y)*localGap τ (P q) (Q q) t y) /
        moment (P q) (Q q) t)/(1-2*q)) q := by
  let W (y : Y) := weight t (P q y) (Q q y)
  let R (y : Y) (j : I) := W y*(t*(P q (τ j y)/P q y-1)+(1-t)*(Q q (τ j y)/Q q y-1))
  have hn : 0 < moment (P q) (Q q) t :=
    sum_pos (fun y _ => mul_pos (rpow_pos_of_pos (hp y) _) (rpow_pos_of_pos (hr y) _))
      univ_nonempty
  have h (y : Y) (_ : y ∈ univ) :
      HasDerivAt (fun r => P r y ^ t * Q r y ^ (1-t)) ((∑ j, R y j)/(1-2*q)) q := by
    refine (((hP y).rpow_const (p := t) (.inl (hp y).ne')).mul
      ((hQ y).rpow_const (p := 1-t) (.inl (hr y).ne'))).congr_deriv ?_
    rw [rpow_sub_one (hp y).ne',rpow_sub_one (hr y).ne']
    simp only [slope,sum_div,sum_mul,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold R W weight
    field_simp [(hp y).ne',(hr y).ne']
  refine ((HasDerivAt.fun_sum h).log hn.ne').congr_deriv ?_
  change (∑ y, (∑ j, R y j)/(1-2*q))/moment (P q) (Q q) t = _
  rw [← sum_div,div_right_comm]
  congr 2
  unfold localGap
  simp only [mul_sum]
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun (y : Y) (j : I) =>
    weight t (P q y) (Q q y)*gap t (P q (τ j y)/P q y) (Q q (τ j y)/Q q y))]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ y, (R y j + W y - W (τ j y)) := by
      rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp]; ring
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      unfold R W gap weight
      rw [div_rpow (hp _).le (hp _).le,div_rpow (hr _).le (hr _).le]
      have h1 := rpow_pos_of_pos (hp y) t
      have h2 := rpow_pos_of_pos (hr y) (1-t)
      field_simp
      ring

end
end RenewalQEC.Distance.Surface
