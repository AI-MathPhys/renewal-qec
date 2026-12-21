import RenewalQEC.MethodsTrellis

/-! # C.3. Leave-one-out binary marginals before numerical safeguards

The target bit is fixed, its incoming likelihood omitted, and every other
bit at the same round keeps its likelihood. The sum over hidden paths
agrees with the contraction of the two messages and the response divided
by the baseline symbol mass. Positive rescaling of either message cancels.
-/
namespace RenewalQEC.Methods
noncomputable section
namespace Trellis

variable {S Z X : Type} [Fintype S] [Fintype X]

def response (D : Z → Mat S) (q : Z → ℝ) (a b : S → ℝ) (z : Z) :=
  (∑ j, left (D z) a j * b j) / q z

def message (D : Z → Mat S) (σ : X → Z) (q : Z → ℝ) (a b : S → ℝ) (v : X → ℝ) :=
  ∑ x, response D q a b (σ x) * v x

theorem path_message (init : S → ℝ) (pre post : List (Edge S X))
    (D : Z → Mat S) (σ : X → Z) (q : Z → ℝ) (v : X → ℝ) :
    total init (pre ++ lifted D σ q v :: post) =
      message D σ q (forward init (pre.map collapse)) (backward (post.map collapse)) v := by
  rw [bridge]
  simp only [message,response,left,collapse,lifted,Finset.sum_div,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset S))]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun x _ => by ring

theorem rescale (D : Z → Mat S) (σ : X → Z) (q : Z → ℝ) (a b : S → ℝ) (v : X → ℝ)
    (r s : ℝ) : message D σ q (r • a) (s • b) v = (r*s) * message D σ q a b v := by
  simp only [message,response,left,Pi.smul_apply,smul_eq_mul,Finset.sum_div,Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => by ring

variable {J : Type} [Fintype J] [DecidableEq J]

def omitBit (bit : X → J → Bool) (π : X → ℝ) (L : J → Bool → ℝ) (j : J)
    (d : Bool) (x : X) :=
  if bit x j = d then π x * ∏ k ∈ Finset.univ.erase j, L k (bit x k) else 0

omit [Fintype X] in
theorem independent_input (bit : X → J → Bool) (π : X → ℝ) (L L' : J → Bool → ℝ)
    (j : J) (h : ∀ k, k ≠ j → L k = L' k) : omitBit bit π L j = omitBit bit π L' j := by
  funext d x
  unfold omitBit
  rw [Finset.prod_congr (s₂ := Finset.univ.erase j) rfl
    (show ∀ k ∈ Finset.univ.erase j, L k (bit x k) = L' k (bit x k) from
      fun k hk => congrFun (h k (Finset.mem_erase.mp hk).1) _)]

def normalize (v : Bool → ℝ) := v true / (v false + v true)

theorem cavity (init : S → ℝ) (pre post : List (Edge S X))
    (D : Z → Mat S) (σ : X → Z) (q : Z → ℝ) (bit : X → J → Bool)
    (π : X → ℝ) (L : J → Bool → ℝ) (j : J) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    let V := omitBit bit π L j
    let a := forward init (pre.map collapse)
    let b := backward (post.map collapse)
    normalize (fun d => message D σ q (r • a) (s • b) (V d)) =
      normalize (fun d => total init (pre ++ lifted D σ q (V d) :: post)) := by
  intro V a b
  simp only [normalize,rescale,path_message,← mul_add]
  exact mul_div_mul_left _ _ (mul_pos hr hs).ne'

end Trellis
end
end RenewalQEC.Methods
