import RenewalQEC.GRecoverContact
import RenewalQEC.GConvolution

/-! # G.5. Convolution law for the actual retained observations -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def E (p q r : ℝ) (y : Rem m) (d : Obs m) :=
  bill (outside p q r) (fun z => (fixed z,delta z)) (y,d)

theorem E_nn (h : Params p v q r) (y : Rem m) (d : Obs m) : 0 ≤ E p q r y d :=
  sum_nonneg fun _ _ => ite_nonneg (outside_nn h _) le_rfl

theorem reduced_law (p q r : ℝ) (F : Obs m → ℝ) (y : Rem m) (u : Obs m) :
    reduced (E p q r) F y u =
    ∑ z, outside p q r z * ∑ x, F x*(if project (view z x) = (y,u) then 1 else 0) := by
  unfold reduced E bill
  simp only [sum_mul,ite_mul,zero_mul,projected,Prod.mk.injEq]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : fixed z = y
  · simp only [h,true_and,eq_comm (a := delta z),← eq_sub_iff_add_eq,mul_ite,mul_one,
      mul_zero,sum_ite_eq',mem_univ,ite_true]
  simp [h]

theorem reduced_left (p v q r : ℝ) (y : Rem m) (u : Obs m) :
    bill (mass p v q r) project (y,u) = reduced (E p q r) (Line.joint v q 0) y u := by
  rw [reduced_law,← view_law p v q r (fun o => if project o = (y,u) then 1 else 0)]
  simp only [bill,mul_ite,mul_one,mul_zero]

theorem reversed_law (p w q r : ℝ) (f : Out m → ℝ) :
    (∑ o, mass p w q r (opposite o)*f o) =
      ∑ z, outside p q r z*∑ x, Line.joint w q 0 (Line.opposite x)*f (view z x) := by
  have hi : Function.Involutive (@Line.opposite (2*m)) := by intro x; simp [Line.opposite]
  rw [← Equiv.sum_comp opposite_twice.toPerm (fun o => mass p w q r (opposite o)*f o)]
  change (∑ o, mass p w q r (opposite (opposite o))*f (opposite o)) = _
  simp only [opposite_twice _]
  rw [view_law p w q r (fun o => f (opposite o))]
  refine sum_congr rfl fun z _ => congrArg (outside p q r z * ·) ?_
  rw [← Equiv.sum_comp hi.toPerm (fun x => Line.joint w q 0 x*f (opposite (view z x)))]
  refine sum_congr rfl fun x _ => ?_
  change Line.joint w q 0 (Line.opposite x)*f (opposite (view z (Line.opposite x))) = _
  rw [view_opposite,opposite_twice _]

theorem reduced_right (p w q r : ℝ) (y : Rem m) (u : Obs m) :
    bill (fun o => mass p w q r (opposite o)) project (y,u) =
      reduced (E p q r) (fun x => Line.joint w q 0 (Line.opposite x)) y u := by
  rw [reduced_law,← reversed_law p w q r (fun o => if project o = (y,u) then 1 else 0)]
  simp only [bill,mul_ite,mul_one,mul_zero]

end
end RenewalQEC.Distance.Surface.Square.Column
