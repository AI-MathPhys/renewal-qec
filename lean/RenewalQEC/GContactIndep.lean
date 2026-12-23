import RenewalQEC.GContactPins

/-! # G.5. Independence of the contact pairs after prescribing exterior terminal bits -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

abbrev RawSpokes (m : ℕ) := Fin (2*m) × Bool → Site 2
abbrev RawPair (m : ℕ) := Fin (2*m) → Site 2 × Site 2
abbrev BulkData (m : ℕ) := Outer m → Site 2
abbrev ContactBits (m : ℕ) := Fin (2*m) → Mask 2

def rePair (m : ℕ) : RawPair m ≃ RawSpokes m where
  toFun x j := if j.2 then (x j.1).2 else (x j.1).1
  invFun z i := (z (i,false),z (i,true))
  left_inv _ := rfl
  right_inv z := by funext i; rcases i with ⟨i,_|_⟩ <;> rfl

def contactBits (x : BulkData m) : ContactBits m :=
  fun i => (x (spoke (i,false))).1 + (x (spoke (i,true))).1

theorem delta_eq (z : Ext m) : (delta z).2 = contactBits z.1.1 := funext (delta_mask z)

theorem pair_indicator (s : ContactBits m) (x : RawPair m) :
    (if (fun i => (x i).1.1 + (x i).2.1) = s then (1:ℝ) else 0) =
      ∏ i, if (x i).1.1 + (x i).2.1 = s i then 1 else 0 := by
  split
  · rename_i h
    exact (prod_eq_one fun i _ => if_pos (congrFun h i)).symm
  rename_i h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

theorem spoke_law (p r : ℝ) (a : Pins m) (s : ContactBits m) :
    (∑ z : RawSpokes m, (∏ j, fixedSite p r (a (spoke j)) (z j))*
      (if (fun i => (z (i,false)).1 + (z (i,true)).1) = s then 1 else 0)) =
      ∏ i, pairLaw p r a i (s i) := by
  rw [← (rePair m).sum_comp (fun z => (∏ j, fixedSite p r (a (spoke j)) (z j))*
    (if (fun i => (z (i,false)).1 + (z (i,true)).1) = s then 1 else 0))]
  unfold pairLaw
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  change (∏ j, fixedSite p r (a (spoke j)) (rePair m x j))*
    (if (fun i => (x i).1.1 + (x i).2.1) = s then 1 else 0) = _
  rw [pair_indicator,Fintype.prod_prod_type,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  simp only [rePair,Equiv.coe_fn_mk,ite_true,Bool.false_eq_true,ite_false,
    mul_ite,one_mul,zero_mul,mul_comm]

theorem independent (h : Params p v q r) (a : Pins m) (s : ContactBits m) :
    (∑ z : BulkData m, (∏ i, fixedSite p r (a i) (z i))*
      (if contactBits z = s then 1 else 0)) = ∏ i, pairLaw p r a i (s i) := by
  rw [separate spoke spoke_inj (fun i => fixedSite p r (a i))
    (fun z => if contactBits z = s then 1 else 0),← spoke_law]
  refine sum_congr rfl fun x _ => ?_
  have he (y : Outside (@spoke m) → Site 2) :
      contactBits (fill spoke spoke_inj (x,y)) =
        (fun i => (x (i,false)).1 + (x (i,true)).1) := by
    funext i
    simp only [contactBits,fill_in]
  simp only [he,← sum_mul,← mul_sum]
  rw [← Fintype.prod_sum (fun i : Outside (@spoke m) => fixedSite p r (a i.val))]
  simp only [(fixedSite_prob h _).total,prod_const_one,mul_one]

end
end RenewalQEC.Distance.Surface.Square.Column
