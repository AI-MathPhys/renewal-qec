import RenewalQEC.GFlagLaw

/-! # G.5. P6 for the physical square given a geometric path cover -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {m : ℕ} {p v w q r : ℝ}

def tiltMass (m : ℕ) (p v w q r t : ℝ) :=
  joint (@mass m p v q r) (fun o => mass p w q r (opposite o)) (kernel p v w q r) t

theorem bulk_pos (h : Params p v q r) : 0 < bulk p r := by
  have hs := h.bulk.1
  have ht := h.late.2
  have hr := h.late.1
  have he : 2.97*p < 1 := by linarith [h.bulk.2.1]
  unfold bulk
  nlinarith

theorem diff_flag (x y : Site 2) (h : x ≠ y) : flag x = true ∨ flag y = true := by
  by_cases hx : x = (flat 2 false,false)
  · subst x; exact .inr (decide_eq_true (Ne.symm h))
  exact .inl (decide_eq_true hx)

/-- The path family is deterministic. Its witness index may depend on the
coupled configuration. No independence between histories is imposed. -/
theorem square_P6 (h : Params p v q r) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hh : bulk p r < 1/2)
    {s L k : ℕ} {I : Type} [Fintype I]
    (u : I → Fin (L*k) → Pos m) (hu : ∀ i, Function.Injective (u i))
    (hb : ∀ i j, (u i j).2 ≠ center m)
    (E : Pair m → Prop) [DecidablePred E]
    (hE : ∀ z, (∀ a, differs z a → Linked z a) → E z → ∃ i, ∀ j, differs z (u i j))
    (hc : (Fintype.card I:ℝ) ≤ 8^(4*s)*(100*(L:ℝ)^2*3^L)^k) :
    (∑ z : Out m × Pair m, if E (coupled z.2) then tiltMass m p v w q r t z else 0) ≤
      2*exp (2*bound v w r*(↑(2*m+1:ℕ)))*8^(4*s)*(100*(L:ℝ)^2*(rho p r)^L)^k := by
  have h' : Params p w q r := {h with recur := hw}
  have hd : 0 ≤ bound v w r * (↑(2*m+1:ℕ)) :=
    mul_nonneg ((ratio_nonneg h.recur hw h.late).trans (le_max_left _ _)) (by positivity)
  have hr (o : Out m) : mass p w q r (opposite o) ≤
      exp (bound v w r * (↑(2*m+1:ℕ))) * mass p v q r o := by
    have he := mass_ratio h' h.recur (le_max_right (ratioCost v w r) _) (opposite o)
    rw [opposite_twice o] at he
    exact he
  refine coupled_P6 (mass_nonneg h) (fun o => mass_nonneg h' (opposite o))
    (kernel_nonneg h hw) (mass_one m p v q r) (opposite_one m p w q r)
    hd ht (fun o => (likelihoods h hw o).2) hr (bulk_pos h) hh
    (fun z => E (coupled z.2)) (fun i z => flags (u i) (coupled z.2).1)
    (fun i z => flags (u i) (coupled z.2).2) ?_ hc ?_ ?_
  · intro z he
    obtain ⟨i,hi⟩ := hE _ (connected z.2) he
    exact ⟨i,fun j => diff_flag _ _ (hi j)⟩
  · intro i f
    exact (full_left h hw (fun x => f (flags (u i) x))).trans
      (flag_law _ _ _ _ _ (hu i) (hb i) f)
  · intro i f
    exact (full_right h hw (fun x => f (flags (u i) x))).trans
      (flag_law _ _ _ _ _ (hu i) (hb i) f)

end
end RenewalQEC.Distance.Surface.Square
