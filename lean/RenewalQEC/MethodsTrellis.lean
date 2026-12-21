import Mathlib.Algebra.BigOperators.Field
import RenewalQEC.MethodsAge

/-! # C.3. Exact forward and backward contraction of a weighted trellis

An edge specifies the previous state, configuration and next state.
Incoming likelihoods have already been multiplied into the edges.
The path sum is defined by exhaustive branching over the configurations
and next states. The messages have only the state as a free index.
-/
namespace RenewalQEC.Methods
noncomputable section
namespace Trellis

variable {S Z X : Type} [Fintype S] [Fintype Z] [Fintype X] [DecidableEq Z]

abbrev Edge (S X : Type) := S → X → S → ℝ
abbrev Mat (S : Type) := S → S → ℝ

def collapse (e : Edge S X) : Mat S := fun i j => ∑ x, e i x j

def paths : List (Edge S X) → S → ℝ
  | [], _ => 1
  | e :: es, i => ∑ x, ∑ j, e i x j * paths es j

def left (e : Mat S) (a : S → ℝ) (j : S) := ∑ i, a i * e i j

def right (e : Mat S) (b : S → ℝ) (i : S) := ∑ j, e i j * b j

def forward (a : S → ℝ) : List (Mat S) → S → ℝ
  | [] => a
  | e :: es => forward (left e a) es

def backward : List (Mat S) → S → ℝ
  | [] => fun _ => 1
  | e :: es => right e (backward es)

def total (init : S → ℝ) (es : List (Edge S X)) := ∑ i, init i * paths es i

theorem backward_eq (es : List (Edge S X)) :
    backward (es.map collapse) = paths es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    funext i
    simp only [List.map_cons,backward,ih,right,collapse,Finset.sum_mul,paths]
    rw [Finset.sum_comm]

theorem dual (e : Mat S) (a b : S → ℝ) :
    ∑ i, a i * right e b i = ∑ j, left e a j * b j := by
  simp only [left,right,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem cut (init : S → ℝ) (pre post : List (Mat S)) :
    ∑ i, init i * backward (pre ++ post) i =
      ∑ i, forward init pre i * backward post i := by
  induction pre generalizing init with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append,backward,forward]
    rw [dual,ih]

theorem bridge (init : S → ℝ) (pre post : List (Edge S X)) (e : Edge S X) :
    total init (pre ++ e :: post) =
      ∑ i, ∑ j, forward init (pre.map collapse) i * collapse e i j *
        backward (post.map collapse) j := by
  unfold total
  rw [← backward_eq,List.map_append,List.map_cons,cut,backward]
  simp only [right,Finset.mul_sum,mul_assoc]

/-- Compress configurations by their emitted symbol before updating a message. -/
def push (σ : X → Z) (a : X → ℝ) (z : Z) := ∑ x, if σ x = z then a x else 0

def lifted (D : Z → Mat S) (σ : X → Z) (q : Z → ℝ) (a : X → ℝ) : Edge S X :=
  fun i x j => D (σ x) i j * (a x / q (σ x))

omit [Fintype S] in
theorem compressed (D : Z → Mat S) (σ : X → Z) (q : Z → ℝ) (a : X → ℝ) (i j : S) :
    collapse (lifted D σ q a) i j = ∑ z, D z i j * (push σ a z / q z) := by
  simp only [push,Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single (σ x)]
  · simp [lifted]
  · intro z hz; simp [Ne.symm hz]

omit [Fintype S] in
theorem baseline (D : Z → Mat S) (σ : X → Z) (a : X → ℝ)
    (hq : ∀ z, 0 < push σ a z) (i j : S) :
    collapse (lifted D σ (push σ a) a) i j = ∑ z, D z i j := by
  rw [compressed]
  exact Finset.sum_congr rfl fun z _ => by rw [div_self (hq z).ne',mul_one]

end Trellis
end
end RenewalQEC.Methods
