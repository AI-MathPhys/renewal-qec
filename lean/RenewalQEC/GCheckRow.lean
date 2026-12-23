import RenewalQEC.GCheckPower

/-! # G.4–G.5. Exact integer enclosures for a full row of a dyadic test -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Check
noncomputable section
open Real Finset
variable {A B D m S l u x y a b : ℕ} {t : ℝ}

variable {I J : Type} [Fintype J]
variable {M : Mesh I J} {i : I}

theorem Bounds.add {L U : ℕ} {s : ℝ} (h : Bounds S l u t) (k : Bounds S L U s) :
    Bounds S (l+L) (u+U) (t+s) := by
  unfold Bounds at *
  push_cast
  rw [add_mul]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem Bounds.mul {L U T : ℕ} {s : ℝ} (h : Bounds S l u t) (k : Bounds T L U s) :
    Bounds (S*T) (l*L) (u*U) (t*s) := by
  unfold Bounds at *
  push_cast
  rw [mul_mul_mul_comm]
  exact ⟨mul_le_mul h.1 k.1 (by positivity) ((Nat.cast_nonneg _).trans h.1),
    mul_le_mul h.2 k.2 ((Nat.cast_nonneg _).trans k.1) (by positivity)⟩

theorem Bounds.sum {X : Type} [Fintype X] {L U : X → ℕ} {F : X → ℝ}
    (h : ∀ j, Bounds S (L j) (U j) (F j)) :
    Bounds S (∑ j, L j) (∑ j, U j) (∑ j, F j) := by
  unfold Bounds
  rw [Nat.cast_sum,Nat.cast_sum,sum_mul]
  exact ⟨sum_le_sum (fun j _ => (h j).1),sum_le_sum (fun j _ => (h j).2)⟩

theorem Bounds.ratio (h : Bounds S l u t) (hS : 0 < S) (hD : 0 < D) (ha : 0 < a)
    (hl : x*a*S ≤ l*D) (hu : u*D ≤ y*a*S) :
    t/a ∈ Set.Icc ((x:ℝ)/D) ((y:ℝ)/D) := by
  have h1 := mul_le_mul_of_nonneg_right h.1 (Nat.cast_nonneg (α := ℝ) D)
  have h2 := mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg (α := ℝ) D)
  have h3 : (x:ℝ)*a*S ≤ l*D := by exact_mod_cast hl
  have h4 : (u:ℝ)*D ≤ y*a*S := by exact_mod_cast hu
  have h5 : (0:ℝ) < S := by positivity
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_mul_le_mul_right _ h5
    linarith only [h1,h3]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ h5
  linarith only [h2,h4]

theorem step_bounds {T : ℕ} {lo hi : Symbol → J → ℕ} {L U : Symbol → ℕ} (z : I → ℕ)
    (hd : ∀ s j, Bounds T (lo s j) (hi s j) (M.d i s j))
    (ht : ∀ s, Bounds S (L s) (U s) (Surface.weight t (M.A i s) (M.B i s))) :
    Bounds (T*S)
      (∑ s, ∑ j, lo s j*L s*z (M.dest i s j))
      (∑ s, ∑ j, hi s j*U s*z (M.dest i s j))
      (M.graph.step t (fun k => z k) i) := by
  rw [Mesh.action]
  refine Bounds.sum fun s => Bounds.sum fun j => ?_
  have hz (k) : Bounds 1 (z k) (z k) (z k) := by simp [Bounds]
  simpa only [mul_one] using ((hd s j).mul (ht s)).mul (hz (M.dest i s j))

theorem unit_row (M : Mesh I J) (i : I) (t : ℝ) (hd : ∀ s, ∑ j, M.d i s j = 1) :
    M.graph.step t (fun _ => 1) i =
      ∑ s, Surface.weight t (M.A i s) (M.B i s) := by
  rw [Mesh.action]
  simp only [mul_one,← sum_mul,hd,one_mul]

end
end RenewalQEC.Distance.Surface.Line.Grid.Check
