import RenewalQEC.GOneBudget
import RenewalQEC.GNarrowExp

/-! # G.3. The paired alphabet and rational witnesses for the one-record base

The fifth calibration letter is the single interior fault. The four
deployment letters are the ambiguous histories of one data site. -/
namespace RenewalQEC.Distance.OneRecord.Paired
noncomputable section
open Real Finset SuppG TwoRecords Interval Filter Topology
open Narrow (B taylor lower upper mid rem)

abbrev Letters := Option Boundary
abbrev Pair := Boundary × Letters

def five (a b c d e : ℝ) : Letters → ℝ
  | none => e
  | some i => four a b c d i

def Q (v : ℝ) := five (0.91+0.03*v) (0.03*(1-v)) (0.03*(1-v)) (0.03*v) 0.03
def left (i : Pair) := A 2 0.03 0.03 i.1 * Q 0.03 i.2
def right (i : Pair) := A 2 0.03 0.10 (toggle true i.1) * Q 0.10 i.2
def Φ := moment left right
def rate := sInf (Φ '' Set.Icc 0 1)
def τ : ℝ := 0.5023158856
def ε : ℝ := 0.0000000005

def dW := four 0.4732456831006 0.4840012546056 0.0281140154651 0.0146390468287
def dL := four 1.7458918015156 (-1.7202759766994) 1.1255432991794 (-1.6979795667454)
def dR := four (-1.7611958606882) 1.7372303232607 (-1.1350739927873) 1.7147264084593
def cW := five 0.9122606018809 0.0280449200348 0.0280449200348 0.0016391603875 0.0300103976620
def cL := five (-0.0014925751819) 0.0369306625387 0.0369306625387 (-0.5995446675568) (-0.0003465286853)
def cR := five 0.0008101836623 (-0.0379706456344) (-0.0379706456344) 0.6044281367691 (-0.0003465286853)

def μ (i : Pair) := dW i.1*cW i.2
def l (i : Pair) := dL i.1+cL i.2
def r (i : Pair) := dR i.1+cR i.2

theorem q_pos {v : ℝ} (hv : v ∈ J) (i : Letters) : 0 < Q v i := by
  rcases i with _|⟨_|_,_|_⟩ <;> norm_num [Q,five,four] <;> nlinarith [hv.1,hv.2]

theorem q_one (v : ℝ) : ∑ i, Q v i = 1 := by
  norm_num [Fintype.sum_option,Fintype.sum_prod_type,Q,five,four]
  ring

theorem left_pos (i : Pair) : 0 < left i :=
  mul_pos (posA model (interiorJ leftJ) _) (q_pos leftJ _)

theorem right_pos (i : Pair) : 0 < right i :=
  mul_pos (posA model (interiorJ rightJ) _) (q_pos rightJ _)

theorem split (t : ℝ) : Φ t = Z 2 0.03 0.03 0.10 t * moment (Q 0.03) (Q 0.10) t := by
  rw [Φ,moment,Fintype.sum_prod_type,Z,moment,moment,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [left,right,Function.comp_apply]
  rw [mul_rpow (posA model (interiorJ leftJ) _).le (q_pos leftJ _).le,
    mul_rpow (posA model (interiorJ rightJ) _).le (q_pos rightJ _).le,mul_mul_mul_comm]

theorem weight_pos (i : Pair) : 0 < μ i := by
  have hd : 0 < dW i.1 := by rcases i.1 with ⟨_|_,_|_⟩ <;> norm_num [dW,four]
  have hc : 0 < cW i.2 := by rcases i.2 with _|⟨_|_,_|_⟩ <;> norm_num [cW,five,four]
  exact mul_pos hd hc

theorem weight_one : ∑ i, μ i = 1 := by
  norm_num [μ,Fintype.sum_prod_type,Fintype.sum_option,dW,cW,five,four]

end
end RenewalQEC.Distance.OneRecord.Paired
