import RenewalQEC.GLineOverlap

/-! # G.4. Both terminal lifts and the actual binary oracle risk -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

def lifts (n : ℕ) : (Distance.Record 2 n × Bool) ≃ Record n where
  toFun z := (terminalEquiv n (z.1.1,z.2),z.1.2)
  invFun z := ((((terminalEquiv n).symm z.1).1,z.2),((terminalEquiv n).symm z.1).2)
  left_inv := by rintro ⟨⟨x,y⟩,b⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

theorem lifts_flip (s : Distance.Record 2 n) (b : Bool) :
    opposite (lifts n (s,b)) = lifts n (s,!b) := by
  refine Prod.ext (funext fun i => ?_) rfl
  exact (terminal_flip s.1 b i).symm

def table (n : ℕ) (v q r : ℝ) (s : Distance.Record 2 n) (b : Bool) :=
  joint v q r (lifts n (s,b))

def oracle (n : ℕ) (v q r : ℝ) := bayesRisk (table n v q r)
def risk (n : ℕ) (v w q r : ℝ) := minimax (table n v q r) (table n w q r)
def U (n : ℕ) (v w q r : ℝ) := Comparison.U (table n v q r) (table n w q r)

theorem test_table (n : ℕ) (v w q r B C : ℝ) :
    test (n+1) v w q r B C =
    ∑ s, ∑ b, min (exp (-B)*table n v q r s b) (exp (-C)*table n w q r s (!b)) := by
  rw [test_joint,← (lifts n).sum_comp (fun z =>
    min (exp (-B)*joint v q r z) (exp (-C)*joint w q r (opposite z))),
    Fintype.sum_prod_type]
  simp only [lifts_flip,table]

theorem twice (n : ℕ) (v q r : ℝ) : test (n+1) v v q r 0 0 = 2*oracle n v q r := by
  rw [test_table,oracle,bayesRisk_bool,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [neg_zero,exp_zero,one_mul,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  rw [min_comm (table n v q r s true),two_mul]

theorem oracle_pos (hv : Valid v q r) (n : ℕ) : 0 < oracle n v q r := by
  rw [oracle,bayesRisk_bool]
  exact sum_pos (fun _ _ => lt_min (joint_pos hv _) (joint_pos hv _)) univ_nonempty

theorem U_eq (hv : Valid v q r) (hw : Valid w q r) (n : ℕ) :
    U n v w q r = test (n+1) v w q r (log (oracle n v q r)) (log (oracle n w q r)) := by
  rw [test_table]
  simp only [U,Comparison.U,Comparison.unitMass,exp_neg,exp_log (oracle_pos hv n),
    exp_log (oracle_pos hw n),div_eq_inv_mul]
  rfl

end
end RenewalQEC.Distance.Surface.Line
