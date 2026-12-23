import RenewalQEC.GTiltPair

/-! # G.4–G.5. Uniform growth by three row enclosures on one dominated graph -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
noncomputable section
open Real Finset Cert
open scoped Classical

variable {P T : Data} {V W Q R m : ℕ} {v w q r t : ℝ} {F G : ℕ → ℕ → ℕ}
variable {a b c d A C x y x₁ y₁ x₂ y₂ : ℝ}

theorem conclude {I J : Type} [Fintype I] [Nonempty I] [Fintype J] {M : Mesh I J}
    (hv : Valid v q r) (hw : Valid w q r)
    (ha : a ∈ rangeT) (hc : c ∈ rangeT) (hab : a < b) (hbc : b < c) (he : b-a = c-b)
    (hA : L v v q r (1/2) ≤ A) (hC : L w w q r (1/2) ≤ C)
    (hs : M.Nodes v w r) (hd : Dominated M v w q r)
    (h1 : Rows M A C a x₁ y₁) (h2 : Rows M A C b x y) (h3 : Rows M A C c x₂ y₂)
    (hl : y ≤ x₁) (hr : y ≤ x₂) (hu : d < 2*x - max y₁ y₂) : d < B v w q r := by
  have hp : 0 < A := (show 0 < L v v q r (1/2) from exp_pos _).trans_le hA
  have hq : 0 < C := (show 0 < L w w q r (1/2) from exp_pos _).trans_le hC
  have h₁ := rows_sound hp hq h1
  have h₂ := rows_sound hp hq h2
  have h₃ := rows_sound hp hq h3
  obtain ⟨t,ht,_,hb⟩ := base_at hv hw
  rw [hb]
  refine lt_of_lt_of_le hu (le_trans ?_ (normalized M hv hw hs hd hA hC ht))
  have hh := secant_bound (M.graph.convex M.affine hp hq) ha hc hab hbc he
    (h₂.2.trans (hl.trans h₁.1)) (h₂.2.trans (hr.trans h₃.1)) ht
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left h₂.1 (by norm_num))
    (max_le_max h₁.2 h₃.2)) hh


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
