import RenewalQEC.GGridConvex
import RenewalQEC.GLineRows

/-! # G.4. Exact forward recursion on the mask alphabet -/
namespace RenewalQEC.Distance.Surface.Line.Grid
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n : ℕ}
variable {v w q r t u a b c : ℝ}

abbrev Vec := Mask 2 → ℝ
def initial (v r : ℝ) (b : Bool) (h : Mask 2) := measured 0.03 v r (h,b)
def reverse (z : Symbol) : Symbol := (!z.1,z.2)
def forward (v q r : ℝ) (z : Symbol) (x : Vec) (h : Mask 2) :=
  ∑ u, x u * (initial v r z.1 h * edge q z.2 u h)

def factors (v q r : ℝ) (z : Word n) (h : Hidden (n+1)) :=
  ∏ i : Fin n, initial v r (z i).1 (h i.succ) * edge q (z i).2 (h i.castSucc) (h i.succ)
def future (v q r : ℝ) (z : Word n) (x : Vec) :=
  ∑ h : Hidden (n+1), x (h 0) * factors v q r z h

theorem factors_cons (v q r : ℝ) (z : Symbol) (s : Word n) (u : Mask 2) (h : Hidden (n+1)) :
    factors v q r (Fin.cons z s) (Fin.cons u h) =
      initial v r z.1 (h 0)*edge q z.2 u (h 0)*factors v q r s h := by
  unfold factors
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.castSucc_zero,Fin.castSucc_succ]

theorem future_cons (v q r : ℝ) (z : Symbol) (s : Word n) (x : Vec) :
    future v q r (Fin.cons z s) x = future v q r s (forward v q r z x) := by
  unfold future
  rw [← (Fin.consEquiv (n := n+1) (fun _ => Mask 2)).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [forward,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  change x ((Fin.cons u h : Hidden (n+2)) 0) * factors v q r (Fin.cons z s) (Fin.cons u h) = _
  simp only [Fin.cons_zero,factors_cons,mul_assoc]

theorem future_nil (v q r : ℝ) (z : Word 0) (x : Vec) :
    future v q r z x = ∑ u, x u := by
  unfold future
  rw [← (Fin.consEquiv (n := 0) (fun _ => Mask 2)).sum_comp,Fintype.sum_prod_type]
  simp [factors,Fin.consEquiv]

theorem edge_bounds (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (z u h : Mask 2) :
    edge q z u h ∈ Set.Icc (0:ℝ) 1 := by
  have hh (b : Bool) : bern q b ∈ Set.Icc (0:ℝ) 1 := by
    unfold bern; split <;> constructor <;> linarith [hq.1,hq.2]
  exact ⟨prod_nonneg fun _ _ => (hh _).1,prod_le_one (fun _ _ => (hh _).1) (fun _ _ => (hh _).2)⟩

theorem factors_nn (hv : Valid v q r) (s : Word n) (h : Hidden (n+1)) :
    0 ≤ factors v q r s h :=
  prod_nonneg fun _ _ => mul_nonneg (measured_nn hv _) (edge_bounds hv.early _ _ _).1

theorem forward_nn (hv : Valid v q r) (z : Symbol) {x : Vec} (hx : ∀ u, 0 ≤ x u)
    (h : Mask 2) : 0 ≤ forward v q r z x h :=
  sum_nonneg fun _ _ => mul_nonneg (hx _) (mul_nonneg (measured_nn hv _)
    (edge_bounds hv.early _ _ _).1)

end
end RenewalQEC.Distance.Surface.Line.Grid
