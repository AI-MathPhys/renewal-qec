import RenewalQEC.IntervalCharge
import RenewalQEC.IntervalRisk

/-! # Exact product evaluation of the endpoint comparison -/
namespace RenewalQEC.Distance
noncomputable section
open Real
variable {K m : ℕ} {p : ℝ}

namespace Law
open Interval
variable (P Q : Law K m p)

def aff := 2 * √P.b * (√P.a + √P.c)
def tiltSum := P.a*(√Q.b/√Q.a) + P.b*(√Q.a/√Q.b) +
               P.c*(√Q.b/√Q.c) + P.b*(√Q.c/√Q.b)

theorem entry_pos (x : Boundary) : 0 < edgePair P.a P.b P.c x := by
  unfold edgePair
  split_ifs <;> first | exact P.posA | exact P.hb | exact P.hc

theorem product_tilt (t : Bool) :
    (∑ z : EdgeVec m, P.edgeWeight z * (√(Q.edgeWeight (toggle t ∘ z))/√(Q.edgeWeight z))) =
    (P.tiltSum Q)^(2*m+1) := by
  let f (x : Boundary) := edgePair P.a P.b P.c x *
    (√(edgePair Q.a Q.b Q.c (toggle t x)) / √(edgePair Q.a Q.b Q.c x))
  have hf : ∑ x, f x = P.tiltSum Q := by
    cases t <;> simp [f,Fintype.sum_prod_type,toggle,edgePair,tiltSum] <;> ring
  rw [← hf]
  trans ∑ z : EdgeVec m, ∏ i, f (z i)
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp only [edgeWeight,f,Function.comp_apply,Finset.prod_mul_distrib,Finset.prod_div_distrib,
      sqrt_prod _ (fun _ _ => (Q.entry_pos _).le)]
  · rw [← Fintype.prod_sum (fun _ : Places m => f)]
    simp

def turn (t : Bool) : EdgeVec m ≃ EdgeVec m :=
  let h : Function.Involutive (fun z : EdgeVec m => toggle t ∘ z) := by
    intro z
    funext i
    cases t <;> simp [toggle]
  h.toPerm

theorem product_aff (t : Bool) :
    (∑ z : EdgeVec m, √(P.edgeWeight z * P.edgeWeight (toggle t ∘ z))) =
    P.aff^(2*m+1) := by
  have hf : (∑ x, P.pairRoot P t x) = P.aff := by
    cases t <;> simp [Fintype.sum_prod_type,toggle,edgePair,pairRoot,aff,
      sqrt_mul P.posA.le,sqrt_mul P.hb.le,sqrt_mul P.hc.le] <;> ring
  rw [← hf]
  trans ∑ z : EdgeVec m, ∏ i, P.pairRoot P t (z i)
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [edgeWeight,edgeWeight,← Finset.prod_mul_distrib,sqrt_prod _ (fun _ _ =>
      mul_nonneg (P.entry_pos _).le (P.entry_pos _).le)]
    rfl
  · rw [← Fintype.prod_sum (fun _ : Places m => P.pairRoot P t)]
    simp

theorem gap_sum :
    (∑ z, ∑ t, P.edgeGap Q z t) =
    4*((P.tiltSum Q)^(2*m+1)-P.aff^(2*m+1)) := by
  have h (t : Bool) : (∑ z, P.edgeGap Q z t) =
      2*((P.tiltSum Q)^(2*m+1)-P.aff^(2*m+1)) := by
    have ht := (turn (m := m) t).sum_comp (fun z =>
      P.edgeWeight z * (√(Q.edgeWeight (toggle t ∘ z))/√(Q.edgeWeight z)))
    change (∑ z : EdgeVec m, P.edgeWeight (toggle t ∘ z) *
      (√(Q.edgeWeight (toggle t ∘ toggle t ∘ z))/√(Q.edgeWeight (toggle t ∘ z)))) = _ at ht
    have hi (z : EdgeVec m) : toggle t ∘ toggle t ∘ z = z := by
      funext i
      cases t <;> simp [toggle]
    simp only [hi,product_tilt] at ht
    simp only [edgeGap,gap,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      product_tilt,ht,product_aff]
    ring
  rw [Finset.sum_comm,Fintype.sum_bool,h,h]
  ring

theorem relative_transfer {ε : ℝ} (he : 0 < ε) :
    risk P.tab (deterministicDecoder Q.opt) - bayesRisk P.tab ≤
      ε*bayesRisk P.tab + (1+1/ε)*(4*((P.tiltSum Q)^(2*m+1)-P.aff^(2*m+1))) := by
  have h := P.transfer Q he
  rw [P.gap_sum Q] at h
  linarith

theorem single_gap :
    P.tiltSum Q - P.aff = gap P.a P.b Q.a Q.b + gap P.c P.b Q.c Q.b := by
  rw [tiltSum,aff,gap,gap,sqrt_mul P.posA.le,sqrt_mul P.hc.le]
  ring

end Law
end
end RenewalQEC.Distance
