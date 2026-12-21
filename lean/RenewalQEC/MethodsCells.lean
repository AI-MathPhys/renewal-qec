import RenewalQEC.MethodsTangent
import RenewalQEC.FiniteSampleCertification

/-! # B.2. Three-round record likelihood with ideal endpoints -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit

abbrev Record := Fin 3 → Fin 2 → Bool
abbrev Data := Fin 3 → Fin 3 → Bool
abbrev Bits := Fin 2 → Bool

def par (x : Param) : CertParam 3 :=
  (x 0,fun i => if i = 0 then x 1 else x 2,x 3,x 4)

def weight (x : Param) (Z : Data) (l r : Bits) :=
  multiWordProb (x 0) (par x).ret Z * bernoulliInteriorProb (T := 3) (x 3) l *
    bernoulliInteriorProb (T := 3) (x 4) r

def report (Z : Data) (l r : Bits) : Record := rep3NoisySyndrome Z l r

def cells (x : Param) (y : Record) :=
  ∑ Z, ∑ l, ∑ r, if report Z l r = y then weight x Z l r else 0

theorem sum_classes (x : Param) (y : Record) : cells x y =
    rep3NoisyJointMass (par x) y false + rep3NoisyJointMass (par x) y true := by
  unfold cells rep3NoisyJointMass
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun r _ => ?_
  cases rep3LogicalClass Z <;> simp [report,weight,CertParam.p,CertParam.qL,CertParam.qR,par]

theorem expect (x : Param) (f : Record → ℝ) :
    ∑ y, cells x y * f y = ∑ Z, ∑ l, ∑ r, weight x Z l r * f (report Z l r) := by
  simp only [cells,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [ite_mul]

def flips (q : ℝ) (l : Bits) := bernoulliInteriorProb (T := 3) q l

theorem sum_flips (q : ℝ) : ∑ l, flips q l = 1 := by
  unfold flips bernoulliInteriorProb
  change ∑ l : Bits, (∏ i : Fin 2, if l i then q else 1-q) = _
  rw [← Fintype.prod_sum (fun (_ : Fin 2) (b : Bool) => if b then q else 1-q)]
  exact Finset.prod_eq_one fun _ _ => by simp

theorem factor (x : Param) (f : Record → ℝ) (g : Data → ℝ) (a b : Bits → ℝ)
    (hf : ∀ Z l r, f (report Z l r) = g Z * a l * b r) :
    ∑ y, cells x y * f y = (∑ Z, multiWordProb (x 0) (par x).ret Z * g Z) *
      (∑ l, flips (x 3) l * a l) * (∑ r, flips (x 4) r * b r) := by
  rw [expect]
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Finset.mul_sum (a := multiWordProb (x 0) (par x).ret Z * g Z),Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
  rw [hf]
  unfold weight flips
  ring

theorem normalized (x : Param) : ∑ y, cells x y = 1 := by
  simpa [sum_flips,sum_multiWordProb] using
    factor x (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (by simp)

theorem smooth_cell (y : Record) : ContDiff ℝ 2 (fun x => cells x y) := by
  have hs (z : Fin 3 → Bool) : ContDiff ℝ 2 (fun x => wordProb (x 0) (par x).ret z) := by
    simp only [wordProb_three]
    cases z 0 <;> cases z 1 <;> cases z 2 <;>
      simp only [CertParam.ret,CertParam.rVec,par] <;> norm_num <;> fun_prop
  have hf (l : Bits) (i : Fin 5) :
      ContDiff ℝ 2 (fun x : Param => bernoulliInteriorProb (T := 3) (x i) l) := by
    change ContDiff ℝ 2 (fun x : Param => ∏ s : Fin 2, if l s then x i else 1 - x i)
    simp only [Fin.prod_univ_two]
    split_ifs <;> fun_prop
  unfold cells
  refine ContDiff.sum fun Z _ => ContDiff.sum fun l _ => ContDiff.sum fun r _ => ?_
  split_ifs
  · unfold weight multiWordProb
    simp only [Fin.prod_univ_three]
    exact ((((hs _).mul (hs _)).mul (hs _)).mul (hf l 3)).mul (hf r 4)
  · exact contDiff_const

end Fit
end
end RenewalQEC.Methods
