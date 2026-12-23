import RenewalQEC.GTiltTable

/-! # G.4–G.5. A single dominated graph for the full tilt interval -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
noncomputable section
open Real Finset Cert
open scoped Classical

variable {P T : Data} {V W Q R m : ℕ} {v w q r t : ℝ} {F G : ℕ → ℕ → ℕ}
variable (h : Ready P R) (g : Ready T R) (hp : Live P = true) (hg : Live T = true)
variable (hv : Valid v q (1/R)) (hw : Valid w q (1/R))

def model := pairedMesh (cover h hp hv) (cover g hg hw)

include h g hp hg hv hw

theorem comparison (hl : Minor (Cert.table h) v q (1/R)) (hr : Minor (Cert.table g) w q (1/R)) :
    Dominated (model h g hp hg hv hw) v w q (1/R) := by
  let X := normTable h hp
  let Y := normTable g hg
  have hx (i s) : ∑ j, X.prob i s j = 1 := norm_one h hp i s
  have hy (i s) : ∑ j, Y.prob i s j = 1 := norm_one g hg i s
  let e := fun i : Fin P.size => P.bit i
  let M := oriented X Y e
  let S := opp P T
  have hc : M.ClosedRows S := closed (cover h hp hv) (cover g hg hw)
  change Dominated (M.restrictTo S hc) _ _ _ _
  constructor
  · intro i s u
    have he : ∑ j, M.d i s j * (M.restrictTo S hc).x ((M.restrictTo S hc).dest i s j) u =
        ∑ j, M.d i s j * M.x (M.dest i s j) u := by
      refine sum_congr rfl fun j _ => ?_
      by_cases ha : M.d i s j = 0 <;> simp [Mesh.restrictTo,ha]
    change M.A i s * (∑ j, M.d i s j * _) ≤ _
    rw [he,Fintype.sum_prod_type]
    simp only [M,oriented,combine,← sum_mul,← mul_sum,hy,mul_one]
    exact norm_dom h hp hl _ _ _
  intro i s u
  have he : ∑ j, M.d i s j * (M.restrictTo S hc).y ((M.restrictTo S hc).dest i s j) u =
      ∑ j, M.d i s j * M.y (M.dest i s j) u := by
    refine sum_congr rfl fun j _ => ?_
    by_cases ha : M.d i s j = 0 <;> simp [Mesh.restrictTo,ha]
  change M.B i s * (∑ j, M.d i s j * _) ≤ _
  rw [he,Fintype.sum_prod_type,sum_comm]
  simp only [M,oriented,combine,← sum_mul,hx,one_mul]
  exact norm_dom g hg hr _ _ _


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
