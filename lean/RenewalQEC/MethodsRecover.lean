import RenewalQEC.MethodsBoundaryMoments
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # B.2. Smooth local inverse for the 64 record probabilities -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


abbrev Table := Record → ℝ

def m (P : Table) (f : Record → ℝ) := ∑ y, P y * f y
def lAtt (P : Table) := m P (left 1) / m P (left 0)
def rAtt (P : Table) := m P (cross 0) / m P (left 0)
def event (P : Table) := (1 - Real.sqrt (m P (left 0) / lAtt P)) / 2
def lagOne (P : Table) := m P (cross 1) / (m P (cross 0) * rAtt P)
def lagTwo (P : Table) := m P (cross 2) / m P (cross 0)
def back (P : Table) (j : ℝ) := (j-1+4*event P)/(4*event P)

def inverse (P : Table) : Param :=
  fun i => if i = 0 then event P else if i = 1 then back P (lagOne P)
    else if i = 2 then back P (lagTwo P)
    else if i = 3 then (1-lAtt P)/2 else (1-rAtt P)/2

def box (x : Param) := 0 < x 0 ∧ x 0 < 1/2 ∧ x 3 < 1/2 ∧ x 4 < 1/2

theorem formulas {x : Param} (hx : box x) :
    0 < m (cells x) (left 0) ∧ 0 < m (cells x) (cross 0) ∧
    lAtt (cells x) = 1-2*x 3 ∧ rAtt (cells x) = 1-2*x 4 ∧
    event (cells x) = x 0 ∧ lagOne (cells x) = lag 1 x ∧ lagTwo (cells x) = lag 2 x := by
  obtain ⟨_,hp,hl,hr⟩ := hx
  have ho : 0 < 1-2*x 0 := by linarith
  have ha : 0 < 1-2*x 3 := by linarith
  have hb : 0 < 1-2*x 4 := by linarith
  obtain ⟨h0,h1,h2,h3,h4⟩ := identities x
  have hL : 0 < moment x (left 0) := by rw [h0,meanSq]; positivity
  have hR : 0 < moment x (cross 0) := by rw [h2]; positivity
  have l : lAtt (cells x) = 1-2*x 3 := by
    change moment x (left 1) / moment x (left 0) = _
    rw [h1,mul_div_cancel_left₀ _ hL.ne']
  have r : rAtt (cells x) = 1-2*x 4 := by
    change moment x (cross 0) / moment x (left 0) = _
    rw [h2,mul_div_cancel_left₀ _ hL.ne']
  refine ⟨hL,hR,l,r,?_,?_,?_⟩
  · rw [event,l,show m (cells x) (left 0) = _ from h0,
      mul_div_cancel_right₀ _ ha.ne',meanSq,Real.sqrt_sq ho.le]; ring
  · change moment x (cross 1) / (moment x (cross 0) * rAtt (cells x)) = _
    rw [h3,r,← mul_assoc,mul_div_cancel_left₀ _ (mul_pos hR hb).ne']
  · change moment x (cross 2) / moment x (cross 0) = _
    rw [h4,mul_div_cancel_left₀ _ hR.ne']

theorem recover {x : Param} (hx : box x) : inverse (cells x) = x := by
  obtain ⟨_,_,hl,hr,hp,h₁,h₂⟩ := formulas hx
  have ha (i : Fin 5) : back (cells x) (lag i x) = x i := by
    have h := hx.1
    rw [back,hp,lag]
    field_simp
    ring
  funext i
  fin_cases i <;> norm_num [inverse,h₁,h₂,hp,ha,hl,hr,Fin.ext_iff] <;> rfl

theorem open_box (b : Bool) : ∀ᶠ x in 𝓝 (center b), box x := by
  have ht (i : Fin 5) : Tendsto (fun x : Param => x i) (𝓝 (center b)) (𝓝 (center b i)) :=
    (continuous_apply i).tendsto _
  exact ((ht 0).eventually_const_lt (by norm_num [center])).and
    (((ht 0).eventually_lt_const (by norm_num [center])).and
      (((ht 3).eventually_lt_const (by norm_num [center,Fin.ext_iff])).and
       ((ht 4).eventually_lt_const (by norm_num [center,Fin.ext_iff]))))

theorem smooth_inverse {x : Param} (hx : box x) : DifferentiableAt ℝ inverse (cells x) := by
  obtain ⟨hl,hr,ha,hb,hp,_⟩ := formulas hx
  have hL : 0 < lAtt (cells x) := by rw [ha]; linarith [hx.2.2.1]
  have hR : 0 < rAtt (cells x) := by rw [hb]; linarith [hx.2.2.2]
  have ht (f) : DifferentiableAt ℝ (fun P => m P f) (cells x) := by unfold m; fun_prop
  have hd : DifferentiableAt ℝ lAtt (cells x) := by
    unfold lAtt
    fun_prop (disch := exact hl.ne')
  have he : DifferentiableAt ℝ rAtt (cells x) := by
    unfold rAtt
    fun_prop (disch := exact hl.ne')
  have hz : DifferentiableAt ℝ event (cells x) := by
    unfold event
    fun_prop (disch := first | exact hL.ne' | exact (div_pos hl hL).ne')
  have h₁ : DifferentiableAt ℝ lagOne (cells x) := by
    unfold lagOne
    fun_prop (disch := exact (mul_pos hr hR).ne')
  have h₂ : DifferentiableAt ℝ lagTwo (cells x) := by
    unfold lagTwo
    fun_prop (disch := exact hr.ne')
  have hn : 4*event (cells x) ≠ 0 := by rw [hp]; exact (mul_pos (by norm_num) hx.1).ne'
  rw [differentiableAt_pi]
  intro i
  unfold inverse back
  split_ifs <;> fun_prop

theorem injective_derivative (b : Bool) :
    Function.Injective (fderiv ℝ cells (center b)) := by
  have hx := (open_box b).self_of_nhds
  have ht : DifferentiableAt ℝ cells (center b) :=
    differentiableAt_pi.mpr fun y => (smooth_cell y).differentiable (by norm_num) _
  have he : inverse ∘ cells =ᶠ[𝓝 (center b)] id := (open_box b).mono fun _ h => recover h
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (smooth_inverse hx) ht,fderiv_id] at hh
  exact Function.LeftInverse.injective
    (show Function.LeftInverse (fderiv ℝ inverse (cells (center b))) (fderiv ℝ cells (center b)) from
      fun v => DFunLike.congr_fun hh v)

end Fit
end
end RenewalQEC.Methods
