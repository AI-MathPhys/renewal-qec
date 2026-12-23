import RenewalQEC.GLatticeSplit

/-! # G.4–G.5. Closed finite fourth-power meshes for either terminal channel -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Lattice
noncomputable section
open Real Finset
variable {n : ℕ} {v w q r : ℝ}
open Arithmetic
open scoped Classical
variable {x : ℝ} {b : Bool}

abbrev Choices := Branch × Branch

variable (hn : 0 < n) (hv : Valid v q r) (hw : Valid w q r)

def grid (hn : 0 < n) (hv : Valid v q r) (hw : Valid w q r) (pow : Bool) : Mesh (State n r) Choices where
  x i := vector i.2.1.val
  y i := vector i.2.2.val
  orient i := i.1
  dest i s j := ⟨s.1,(decompose hn hv pow i.2.1 s).child j.1,
    (decompose hn hw pow i.2.2 (reverse s)).child j.2⟩
  A i s := (decompose hn hv pow i.2.1 s).scale
  B i s := (decompose hn hw pow i.2.2 (reverse s)).scale
  d i s j := (decompose hn hv pow i.2.1 s).weight j.1 *
    (decompose hn hw pow i.2.2 (reverse s)).weight j.2
  left _ _ := vector_nn _ _
  right _ _ := vector_nn _ _
  posA _ _ := Split.pos _
  posB _ _ := Split.pos _
  nn _ _ _ := mul_nonneg (Split.nn _ _) (Split.nn _ _)

theorem grid_nodes (pow : Bool) : (grid hn hv hw pow).Nodes v w r :=
  ⟨fun i => vector_le hn hv i.2.1,fun i => vector_le hn hw i.2.2,
    fun i => vector_mass hn i.2.1,fun i => vector_mass hn i.2.2⟩

theorem grid_starts (pow : Bool) : (grid hn hv hw pow).Starts v w r :=
  fun b => ⟨startNode n r b,unit_eq hn hv b,unit_eq hn hw (!b)⟩

variable {c : Bool} {f g : Vec}

theorem x_mean (P : Split n r b false f) (Q : Split n r c false g) (h : Mask 2) :
    f h = P.scale * ∑ j : Choices,
      (P.weight j.1 * Q.weight j.2) * vector (P.child j.1).val h := by
  have he := P.mean h
  simp only [coord,Bool.false_eq_true,if_false] at he
  rw [mul_comm,← div_eq_iff P.pos.ne',← he,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [← sum_mul,← mul_sum,Q.one,mul_one]

theorem y_mean (P : Split n r b false f) (Q : Split n r c false g) (h : Mask 2) :
    g h = Q.scale * ∑ j : Choices,
      (P.weight j.1 * Q.weight j.2) * vector (Q.child j.2).val h := by
  have he := Q.mean h
  simp only [coord,Bool.false_eq_true,if_false] at he
  rw [mul_comm,← div_eq_iff Q.pos.ne',← he,Fintype.sum_prod_type,sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun i _ => ?_
  simp only [← sum_mul,P.one,one_mul]

theorem grid_ordinary : (grid hn hv hw false).Ordinary v w q r :=
  ⟨fun i s => x_mean (decompose hn hv false i.2.1 s) (decompose hn hw false i.2.2 (reverse s)),
   fun i s => y_mean (decompose hn hv false i.2.1 s) (decompose hn hw false i.2.2 (reverse s))⟩

end
end RenewalQEC.Distance.Surface.Line.Grid.Lattice
