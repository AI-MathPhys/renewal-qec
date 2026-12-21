import RenewalQEC.MathlibExt.RenewalProcess

/-! # Supplement C.1. Edge-emitting representation of a capped hazard

The capped chain can be initialized with any distribution of ages. Contracting
the two transition matrices for a word gives its full renewal likelihood,
including the unfinished final gap. The unbounded age keeps track of actual
elapsed time. No memoryless assumption is made before the cap.
-/
namespace RenewalQEC.Methods
noncomputable section
namespace Age

variable {A : ℕ}

abbrev State (A : ℕ) := Fin (A+1)

def cap (A t : ℕ) : State A := ⟨min t A, by omega⟩

def step (a : State A) (z : Bool) : State A :=
  if z then 0 else cap A (a.val + 1)

def emission (x : ℝ) (z : Bool) := if z then x else 1-x

def edge (h : State A → ℝ) (z : Bool) (a b : State A) :=
  if b = step a z then emission (h a) z else 0

theorem edge_one (h : State A → ℝ) (a : State A) :
    edge h true a 0 = h a := by simp [edge, step, emission]

theorem edge_zero (h : State A → ℝ) (a : State A) :
    edge h false a (cap A (a.val + 1)) = 1 - h a := by simp [edge, step, emission]

theorem edge_nonneg (h : State A → ℝ) (hh : ∀ a, h a ∈ Set.Icc (0:ℝ) 1)
    (z : Bool) (a b : State A) : 0 ≤ edge h z a b := by
  unfold edge
  split
  · cases z
    · exact sub_nonneg.mpr (hh a).2
    · exact (hh a).1
  · exact le_rfl

theorem edge_normalized (h : State A → ℝ) (a : State A) :
    ∑ z, ∑ b, edge h z a b = 1 := by
  simp [edge, emission]

/-- The age process before capping. -/
def likelihood (g : ℕ → ℝ) : List Bool → ℕ → ℝ
  | [], _ => 1
  | z :: zs, t => emission (g t) z * likelihood g zs (if z then 0 else t+1)

/-- Backward matrix-vector contraction of the hidden-state model. -/
def contract (h : State A → ℝ) : List Bool → State A → ℝ
  | [], _ => 1
  | z :: zs, a => ∑ b, edge h z a b * contract h zs b

theorem step_cap (t : ℕ) (z : Bool) :
    step (cap A t) z = cap A (if z then 0 else t+1) := by
  cases z <;> apply Fin.ext <;> simp [step, cap]
  omega

theorem exact_word (h : State A → ℝ) (g : ℕ → ℝ) (hg : ∀ t, g t = h (cap A t))
    (zs : List Bool) (t : ℕ) : contract h zs (cap A t) = likelihood g zs t := by
  induction zs generalizing t with
  | nil => rfl
  | cons z zs ih =>
    simp [contract, likelihood, edge, ite_mul, step_cap, ih, hg]

theorem exact_mixture (h : State A → ℝ) (g : ℕ → ℝ) (hg : ∀ t, g t = h (cap A t))
    (init : State A → ℝ) (zs : List Bool) :
    ∑ a, init a * contract h zs a = ∑ a, init a * likelihood g zs a.val := by
  apply Finset.sum_congr rfl
  intro a _
  have ha : cap A a.val = a := Fin.ext (min_eq_left (Nat.le_of_lt_succ a.isLt))
  rw [← exact_word h g hg, ha]

/-- Interpolate between independent and shared-uniform Bernoulli draws. -/
def joint (θ x y : ℝ) := (1-θ)*x*y + θ * min x y

def pair (θ x y : ℝ) : Bool → Bool → ℝ
  | true, true => joint θ x y
  | true, false => x - joint θ x y
  | false, true => y - joint θ x y
  | false, false => 1 - x - y + joint θ x y

theorem pair_marginals (θ x y : ℝ) (z : Bool) :
    (∑ b, pair θ x y z b) = emission x z ∧
    (∑ b, pair θ x y b z) = emission y z := by
  cases z <;> simp [pair, emission]
  ring

theorem pair_nonneg {θ x y : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (a b : Bool) :
    0 ≤ pair θ x y a b := by
  have mix (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ (1-θ)*u + θ*v :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) hu) (mul_nonneg hθ.1 hv)
  have x' := sub_nonneg.mpr hx.2
  have y' := sub_nonneg.mpr hy.2
  cases a <;> cases b <;> simp only [pair, joint]
  · have l : 0 ≤ 1-x-y+min x y := by
      rcases le_total x y with e | e
      · rw [min_eq_left e]; linarith
      · rw [min_eq_right e]; linarith
    linarith [mix _ _ (mul_nonneg x' y') l]
  · linarith [mix _ _ (mul_nonneg x' hy.1) (sub_nonneg.mpr (min_le_right x y))]
  · linarith [mix _ _ (mul_nonneg hx.1 y') (sub_nonneg.mpr (min_le_left x y))]
  · linarith [mix _ _ (mul_nonneg hx.1 hy.1) (le_min hx.1 hy.1)]

end Age

end
end RenewalQEC.Methods
