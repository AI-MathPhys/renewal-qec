import RenewalQEC.GPhysicalRates

/-! # G.4. Noisy repetition memory with an independent uniform initial mask -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Square
open scoped Classical
variable {n k : ℕ} {v r q : ℝ}

abbrev Symbol := Bool × Mask 2
abbrev Word (n : ℕ) := Fin n → Symbol
abbrev Hidden (n : ℕ) := Fin n → Mask 2
def flip (z : Word n) : Word n := fun i => (!(z i).1,(z i).2)

theorem flip_twice : Function.Involutive (@flip n) := by
  intro z; funext i; simp [flip]

structure Valid (v q r : ℝ) : Prop where
  source : v ∈ Set.Ioo (0:ℝ) 1
  early : q ∈ Set.Ioc (0:ℝ) (1/2)
  late : r ∈ Set.Ico (0:ℝ) 1

def edge (q : ℝ) (y u w : Mask 2) := ∏ j, bern q (y j ^^ u j ^^ w j)
def emission (q : ℝ) (z : Word n) (h : Hidden n) (i : Fin n) :=
  if hi : i.val = 0 then (1:ℝ)/4 else
    edge q (z i).2 (h ⟨i.val-1,by omega⟩) (h i)

def siteFactor (v q r : ℝ) (z : Word n) (h : Hidden n) (i : Fin n) :=
  measured 0.03 v r (h i,(z i).1) * emission q z h i

def weight (v q r : ℝ) (z : Word n) (h : Hidden n) := ∏ i, siteFactor v q r z h i
def F (v q r : ℝ) (z : Word n) := ∑ h, weight v q r z h

theorem emission_range (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (z : Word n) (h : Hidden n)
    (i : Fin n) : emission q z h i ∈ Set.Icc (q^2) ((1-q)^2) := by
  have he (b) : q ≤ bern q b ∧ bern q b ≤ 1-q := by
    unfold bern; split <;> constructor <;> linarith [hq.2]
  unfold emission
  split
  · constructor <;> nlinarith [hq.1,hq.2]
  unfold edge
  rw [Fin.prod_univ_two,sq,sq]
  exact ⟨mul_le_mul (he _).1 (he _).1 hq.1.le (hq.1.le.trans (he _).1),
    mul_le_mul (he _).2 (he _).2 (hq.1.le.trans (he _).1) (by linarith [hq.2])⟩

theorem measured_nn (h : Valid v q r) (z : Site 2) : 0 ≤ measured 0.03 v r z :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr h.late.2.le) (source_nonneg (valid_center h.source) _))
    (mul_nonneg h.late.1 (source_nonneg (valid_center h.source) _))

theorem weight_nn (h : Valid v q r) (z : Word n) (x : Hidden n) : 0 ≤ weight v q r z x :=
  prod_nonneg fun i _ => mul_nonneg (measured_nn h _)
    ((sq_nonneg q).trans (emission_range h.early z x i).1)

theorem F_pos (h : Valid v q r) (z : Word n) : 0 < F v q r z := by
  let x : Hidden n := fun _ => flat 2 false
  have hs (b : Bool) : 0 < source 2 0.03 v (flat 2 false,b) := by
    cases b
    · simp only [source,renewal,site,ite_true,Bool.false_eq_true,if_false]
      push_cast
      linarith [h.source.1]
    exact terminal_pos (valid_center h.source) (.inl (.inl rfl))
  refine sum_pos' (fun i _ => weight_nn h _ _) ⟨x,mem_univ _,prod_pos (fun i _ => ?_)⟩
  exact mul_pos (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h.late.2) (hs _))
    (mul_nonneg h.late.1 (hs _).le))
    ((sq_pos_of_pos h.early.1).trans_le (emission_range h.early z x i).1)

end
end RenewalQEC.Distance.Surface.Line
