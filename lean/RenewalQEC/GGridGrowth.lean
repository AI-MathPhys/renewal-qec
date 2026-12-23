import RenewalQEC.GGridRows

/-! # G.4. Growth from finite row tests, using the same mesh at all three tilts -/
namespace RenewalQEC.Distance.Surface.Line.Grid
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ}
variable {v w q r t u a b c : ℝ}

structure Samples (v w q r a b c target : ℝ) : Prop where
  left : a ∈ rangeT
  right : c ∈ rangeT
  first : a < b
  second : b < c
  spaced : b-a = c-b
  checks : ∃ (I J : Type) (_fi : Fintype I) (_ni : Nonempty I) (_fj : Fintype J)
    (M : Mesh I J) (A C lo₁ hi₁ lo₂ hi₂ lo₃ hi₃ : ℝ),
    High v v q r A ∧ High w w q r C ∧ M.Nodes v w r ∧ M.Ordinary v w q r ∧
    Rows M A C a lo₁ hi₁ ∧ Rows M A C b lo₂ hi₂ ∧ Rows M A C c lo₃ hi₃ ∧
    hi₂ ≤ lo₁ ∧ hi₂ ≤ lo₃ ∧ target < 2*lo₂-max hi₁ hi₃

theorem growth_base (hv : Valid v q r) (hw : Valid w q r)
    (h : Samples v w q r a b c u) : u < B v w q r := by
  obtain ⟨I,J,fi,ni,fj,M,A,C,l₁,h₁,l₂,h₂,l₃,h₃,hA,hC,hs,hd,h1,h2,h3,hl,hr,he⟩ := h.checks
  have ha := high_sound hv hv hA
  have hc := high_sound hw hw hC
  have hp : 0 < A := (show 0 < L v v q r (1/2) from exp_pos _).trans_le ha
  have hq : 0 < C := (show 0 < L w w q r (1/2) from exp_pos _).trans_le hc
  have h₁' := rows_sound hp hq h1
  have h₂' := rows_sound hp hq h2
  have h₃' := rows_sound hp hq h3
  obtain ⟨t,ht,_,hb⟩ := base_at hv hw
  rw [hb]
  refine lt_of_lt_of_le he (le_trans ?_ (M.lower_normalized hv hw hs hd ha hc ht))
  have hh := secant_bound (M.graph.convex M.affine hp hq) h.left h.right h.first h.second
    h.spaced (h₂'.2.trans (hl.trans h₁'.1)) (h₂'.2.trans (hr.trans h₃'.1)) ht
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left h₂'.1 (by norm_num))
    (max_le_max h₁'.2 h₃'.2)) hh

def Quoted : Prop :=
  ∃ (I J : Type) (_fi : Fintype I) (_ni : Nonempty I) (_fj : Fintype J) (M : Mesh I J) (A C : ℝ),
    High 0.03 0.03 0.008 0.008 A ∧ High 0.50 0.50 0.008 0.008 C ∧
    M.Nodes 0.03 0.50 0.008 ∧ M.Ordinary 0.03 0.50 0.008 0.008 ∧
    Rows M A C (131/256) 1.00047193 1.00047195 ∧
    Rows M A C (132/256) 1.00032516 1.00032518 ∧
    Rows M A C (133/256) 1.00033462 1.00033465

theorem quoted_growth (h : Quoted) : 1.00017 < exampleB 0.008 := by
  obtain ⟨I,J,fi,ni,fj,M,A,C,hA,hC,hs,hd,h1,h2,h3⟩ := h
  have hv : Valid 0.03 0.008 0.008 := by constructor <;> norm_num
  have hw : Valid 0.50 0.008 0.008 := by constructor <;> norm_num
  refine growth_base hv hw (a := 131/256) (b := 132/256) (c := 133/256)
    ⟨by norm_num [rangeT],by norm_num [rangeT],by norm_num,by norm_num,by norm_num,?_⟩
  exact ⟨I,J,fi,ni,fj,M,A,C,_,_,_,_,_,_,hA,hC,hs,hd,h1,h2,h3,by norm_num,by norm_num,
    by norm_num [max_def]⟩

end
end RenewalQEC.Distance.Surface.Line.Grid
