import RenewalQEC.GPairedMap

/-! # G.3. Comparing the paired test with the two oracle-normalized risks -/
namespace RenewalQEC.Distance.OneRecord.Paired
noncomputable section
open Real Finset SuppG TwoRecords Interval Filter Topology
open Narrow (B taylor lower upper mid rem)

variable {m : ℕ} {v : ℝ}

def atom (v : ℝ) (s : Bool) (i : Pair) := A 2 0.03 v (shift s i.1) * Q v i.2

def total (δ : Policy m) (v : ℝ) :=
  1 + paid 0.03 (samples (source 2 0.03) (2*m+1)) δ v

theorem mass_eq (δ : Policy m) (s : Bool) (hv : v ∈ J)
    (hd : (↑(2:ℕ):ℝ)+1 < 2^(2*m+1)) (x : Trial m) :
    iidMass (atom v s) x * loss δ s x =
      charge δ v (embed s x) / (model.law hd (interiorJ hv)).base^(2*m+1) := by
  let P := model.law hd (interiorJ hv)
  let z := fun i => shift s (x i).1
  have hc : (∏ i, Q v (x i).2) = iidMass (law v) (embed s x).1 :=
    prod_congr rfl fun i _ => (letter_mass v (x i).2).symm
  have he : iidMass (atom v s) x = iidMass P.scaled z * iidMass (law v) (embed s x).1 := by
    rw [← hc]
    unfold iidMass atom
    rw [prod_mul_distrib]
    rfl
  rw [he,P.scaled_mass,← P.edge_mass]
  change iidMass (law v) (embed s x).2 / P.base^(2*m+1) *
      iidMass (law v) (embed s x).1 * loss δ s x =
    (iidMass (law v) (embed s x).1 * (iidMass (law v) (embed s x).2 * loss δ s x)) /
      P.base^(2*m+1)
  ring

theorem normalize (δ : Policy m) (hv : v ∈ J) :
    (∑ i, iidMass (law v) i * risk (table 2 m 0.03 v) (δ i)) =
    total δ v * bayesRisk (table 2 m 0.03 v) := by
  have hb := model.pos (Set.Ioo_subset_Ico_self (interiorJ hv)) m
  have hn : ∑ i : Pattern 2 m, iidMass (law v) i = 1 :=
    ((model.source_sampling interiorJ).samples_ok (2*m+1) v hv).2
  change _ = (1+(∑ i, iidMass (law v) i*excess 0.03 (δ i) v))*_
  simp only [excess,← mul_div_assoc,← sum_div,add_mul,one_mul,div_mul_cancel₀ _ hb.ne',
    mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul]
  ring

theorem charge_bound (δ : Policy m) (s : Bool) (hv : v ∈ J)
    (hd : (↑(2:ℕ):ℝ)+1 < 2^(2*m+1)) :
    √((2:ℝ)*m+2)*(∑ x, iidMass (atom v s) x * loss δ s x) ≤ 42*total δ v := by
  let P := model.law hd (interiorJ hv)
  have h0 : 0 ≤ total δ v := add_nonneg zero_le_one
    (model.paid_bounds (interiorJ.trans Set.Ioo_subset_Ico_self)
      ((model.source_sampling interiorJ).samples_ok (2*m+1)) δ hv).1
  have hp := pow_pos P.base_pos (2*m+1)
  simp_rw [mass_eq δ s hv hd]
  rw [← sum_div,← mul_div_assoc,div_le_iff₀ hp]
  have hl := charge_sum δ s hv
  rw [normalize δ hv] at hl
  refine (mul_le_mul_of_nonneg_left hl (sqrt_nonneg _)).trans ?_
  have hq := P.oracle_upper (model.physical hd (interiorJ hv)).largeA
  rw [show (32+5*(↑(2:ℕ):ℝ))=42 by norm_num] at hq
  rw [mul_left_comm,mul_comm 42,mul_assoc]
  exact mul_le_mul_of_nonneg_left hq h0

end
end RenewalQEC.Distance.OneRecord.Paired
