import RenewalQEC.GSurface

/-! # G.5 (P9). Affinity of the reduced square experiment

The group may encode the two vectors of terminal parities and contact
masks together. Absorb complementation into the second line table.
In an XOR group the two shift directions coincide. -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem split_root {a b : X → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    √((∑ i, a i)*(∑ j, b j)) ≤ ∑ i, ∑ j, √(a i*b j) := by
  have aux (g : X → ℝ) (h : ∀ i, 0 ≤ g i) : √(∑ i, g i) ≤ ∑ i, √(g i) := by
    rw [sqrt_le_iff]
    refine ⟨sum_nonneg fun _ _ => sqrt_nonneg _,?_⟩
    have hh := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i => √(g i))
      (fun _ _ => sqrt_nonneg _)
    simpa only [sq_sqrt (h _)] using hh
  rw [sqrt_mul (sum_nonneg fun _ _ => ha _)]
  refine (mul_le_mul (aux a ha) (aux b hb) (sqrt_nonneg _) (sum_nonneg fun _ _ =>
    sqrt_nonneg _)).trans_eq ?_
  simp only [sum_mul,mul_sum,sqrt_mul (ha _)]
  exact sum_comm

variable [AddCommGroup X]
def reduced (E : Y → X → ℝ) (F : X → ℝ) (z : Y) (x : X) :=
  ∑ i, E z i * F (x-i)

def exterior (E : Y → X → ℝ) (s : X) := ∑ z, ∑ i, √(E z i*E z (i+s))
def line (F G : X → ℝ) (s : X) := ∑ i, √(F i*G (i-s))

theorem P9 {E : Y → X → ℝ} {F G : X → ℝ} (he : ∀ z i, 0 ≤ E z i)
    (hf : ∀ i, 0 ≤ F i) (hg : ∀ i, 0 ≤ G i) :
    (∑ z, ∑ x, √(reduced E F z x*reduced E G z x)) ≤
      ∑ s, exterior E s * line F G s := by
  let f := fun z x i j => √(E z i*F (x-i)*(E z j*G (x-j)))
  refine le_trans (b := ∑ z, ∑ x, ∑ i, ∑ j, f z x i j) ?_ ?_
  · exact sum_le_sum fun z _ => sum_le_sum fun x _ => split_root
      (fun i => mul_nonneg (he z i) (hf (x-i))) (fun j => mul_nonneg (he z j) (hg (x-j)))
  have h (z : Y) (x i : X) : (∑ j, f z x i j) =
      ∑ s, √(E z i*E z (i+s))*√(F (x-i)*G (x-i-s)) := by
    rw [← Equiv.sum_comp (Equiv.addLeft i) (f z x i)]
    refine sum_congr rfl fun s _ => ?_
    rw [← sqrt_mul (mul_nonneg (he z i) (he z (i+s))),sub_sub]
    unfold f
    rw [Equiv.coe_addLeft]
    congr 1
    ring
  simp only [h]
  conv_lhs =>
    enter [2,z,2,x]
    rw [sum_comm]
  conv_lhs =>
    enter [2,z]
    rw [sum_comm]
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun s _ => ?_)
  rw [exterior,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.subRight i) (fun x => √(F x * G (x-s)))

end
end RenewalQEC.Distance.Surface
