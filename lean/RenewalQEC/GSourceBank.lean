import RenewalQEC.GPin

/-! # G.5. Independent trials for a menu and a common exterior trial -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset Match
open scoped Classical
variable {I : Type} {M : ℕ} {n : I → ℕ} {p v q r : ℝ}

abbrev Bank (M : ℕ) (n : I → ℕ) := Trial M × (∀ i, Trial (n i))
abbrev DataPin (M : ℕ) (n : I → ℕ) := Pos M ⊕ (Σ i, Pos (n i))
abbrev ReadPin (M : ℕ) (n : I → ℕ) := Early M ⊕ (Σ i, Early (n i))
abbrev Fields (M : ℕ) (n : I → ℕ) := (DataPin M n → Site 2) × (ReadPin M n → Bool)

def flatten (M : ℕ) (n : I → ℕ) : Bank M n ≃ Fields M n where
  toFun s := (Sum.elim s.1.1 (fun u => (s.2 u.1).1 u.2),
    Sum.elim s.1.2 (fun u => (s.2 u.1).2 u.2))
  invFun y := ((fun j => y.1 (.inl j),fun j => y.2 (.inl j)),
    fun i => (fun j => y.1 (.inr ⟨i,j⟩),fun j => y.2 (.inr ⟨i,j⟩)))
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun j => by cases j <;> rfl)
    (funext fun j => by cases j <;> rfl)

def dataWeight (p v r : ℝ) : DataPin M n → Site 2 → ℝ :=
  Sum.elim (localLaw p 0.03 r) (fun u => localLaw p v r u.2)

theorem dataWeight_one (p v r : ℝ) (u : DataPin M n) :
    ∑ z, dataWeight p v r u z = 1 := by
  cases u <;> simp only [dataWeight,Sum.elim_inl,Sum.elim_inr,localLaw] <;>
    split <;> apply measured_one

theorem dataWeight_nn (h : Params p v q r) (u : DataPin M n) (x : Site 2) :
    0 ≤ dataWeight p v r u x := by
  cases u with
  | inl j => exact local_nonneg {h with recur := by constructor <;> norm_num} j x
  | inr j => exact local_nonneg h j.2 x

variable [Fintype I]

def bankLaw (p v q r : ℝ) (s : Bank M n) :=
  raw p 0.03 q r s.1 * product (fun i => @raw (n i) p v q r) s.2

theorem flatten_law (p v q r : ℝ) (s : Bank M n) :
    bankLaw p v q r s =
    product (dataWeight p v r) ((flatten M n s).1) *
    product (fun _ => bern q) ((flatten M n s).2) := by
  unfold bankLaw product
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sigma,Fintype.prod_sigma]
  simp only [raw,prod_mul_distrib]
  rw [mul_mul_mul_comm]
  rfl

structure Wiring (M : ℕ) (n : I → ℕ) where
  data : Wire (DataPin M n) (Pos M) (Site 2)
  noise : Wire (ReadPin M n) (Early M) Bool

def Wiring.emit (w : Wiring M n) (s : Bank M n) : Trial M :=
  (w.data.run (flatten M n s).1,w.noise.run (flatten M n s).2)

def Wiring.validAt (w : Wiring M n) (p v q r c : ℝ) : Prop :=
  w.data.legal (dataWeight p v r) (localLaw p v r) c ∧
  w.noise.legal (fun _ => bern q) (fun _ => bern q) c

def Wiring.cost (w : Wiring M n) := w.data.pins + w.noise.pins

end
end RenewalQEC.Distance.Surface.Square
