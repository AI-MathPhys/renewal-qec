import RenewalQEC.GCheckRow

/-! # G.4–G.5. Extract the normalization directly from integer forward numerators -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Check
noncomputable section
open Real Finset
variable {A B D m S l u x y a b : ℕ} {t : ℝ}
open Lattice
open scoped Classical
variable {V W R Q n : ℕ} {v w q r : ℝ} {b : Bool}

theorem scale_max (hn : 0 < n) (hv : Valid v q r) (pow : Bool)
    (p : Side n r b) (s : Symbol) :
    ∃ k, (decompose hn hv pow p s).scale = forward v q r s (vector p.val) (masks k) ∧
      ∀ j, forward v q r s (vector p.val) (masks j) ≤ (decompose hn hv pow p s).scale := by
  let f (i) := forward v q r s (vector p.val) (masks i)
  have hm := exists_max_image univ f univ_nonempty
  exact ⟨Classical.choose hm,rfl,fun j => (Classical.choose_spec hm).2 j (mem_univ _)⟩

def peak (f : Fin 3 → ℕ) := max (f 0) (max (f 1) (f 2))

theorem peak_attained (f : Fin 3 → ℕ) : ∃ k, peak f = f k := by
  rcases le_total (f 1) (f 2) with h|h
  · unfold peak
    rw [max_eq_right h]
    rcases le_total (f 0) (f 2) with a|a
    · exact ⟨2,max_eq_right a⟩
    exact ⟨0,max_eq_left a⟩
  unfold peak
  rw [max_eq_left h]
  rcases le_total (f 0) (f 1) with a|a
  · exact ⟨1,max_eq_right a⟩
  exact ⟨0,max_eq_left a⟩

theorem scale_int (hn : 0 < n) (hv : Valid v q r) (pow : Bool)
    (p : Side n r b) (s : Symbol) {f : Fin 3 → ℕ}
    (hf : ∀ j, forward v q r s (vector p.val) (masks j) = f j / (D:ℝ)) :
    (decompose hn hv pow p s).scale = peak f / (D:ℝ) := by
  obtain ⟨i,he,hm⟩ := scale_max hn hv pow p s
  obtain ⟨j,hj⟩ := peak_attained f
  have hu : f i ≤ peak f := by fin_cases i <;> simp [peak]
  apply le_antisymm
  · rw [he,hf]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity)
  rw [hj,← hf];exact hm j

def ints (p : Point n) (i : Fin 3) := (p i).val^4

theorem phys (p : Point n) (i : Fin 3) : vector p (masks i) = ints p i / (n:ℝ)^4 := by
  rw [vector_at];simp [level,ints]

theorem noisy_scale (hn : 0 < n) (hv : Valid (V/1000) (1/Q) (1/R))
    (hV : V ≤ 1000) (hR : 0 < R) (hQ : 0 < Q)
    (pow : Bool) (p : Side n (1/(R:ℝ)) b) (s : Symbol) :
    (decompose hn hv pow p s).scale =
      peak (Integer.update V R Q (ints p.val) s) / (Integer.den R Q n:ℝ) :=
  scale_int hn hv pow p s
    (Integer.update_eq hV hR hQ _ _ (phys p.val) (vector_off p.val) s)

theorem ideal_scale (hn : 0 < n) (hv : Valid (V/1000) (1/Q) 0)
    (hV : V ≤ 1000) (hQ : 0 < Q) (pow : Bool) (p : Side n 0 b) (s : Symbol) :
    (decompose hn hv pow p s).scale =
      peak (Integer.perfect V Q (ints p.val) s) / (Integer.den 1 Q n:ℝ) :=
  scale_int hn hv pow p s
    (Integer.exact_update hV hQ _ _ (phys p.val) (vector_off p.val) s)

theorem grid_mass (hn : 0 < n) (hv : Valid v q r) (hw : Valid w q r) (pow : Bool)
    (i : State n r) (s : Symbol) : ∑ j, (grid hn hv hw pow).d i s j = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [grid,← mul_sum,Split.one,mul_one]

end
end RenewalQEC.Distance.Surface.Line.Grid.Check
