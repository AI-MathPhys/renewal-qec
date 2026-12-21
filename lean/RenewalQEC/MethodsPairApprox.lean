import RenewalQEC.MethodsPairStrict

/-! # A.6. Global control of discarded paths along p = u², q = u

In the conflicting terminal sector keep only one elementary event
and its limiting normalized weight, retaining the noisy checks exactly.
In every other sector retain only the class forced by the terminal bits.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance Distance.LinearPair
namespace PairFloors


def normTable (b : Bool) (u : ℝ) (y : Rec 2) (d : Bool) :=
  pathTable b u y d / u^2

def one (b : Bool) (u : ℝ) (x : Hist 2) (y : Rec 2) (d : Bool) :=
  if degree x = 1 then amplitude 0 (recur b 0) x * emission u x y d else 0

def approxTable (b : Bool) (u : ℝ) (y : Rec 2) (d : Bool) :=
  if y.1 = (false,true) ∨ d = canLose y then ∑ x, one b u x y d else normTable b u y d

theorem path_error (b : Bool) (x : Hist 2) (y : Rec 2) (d : Bool) (hr : regular y d) :
    Tendsto (fun u => (joint (u^2) (recur b u) x * emission u x y d / u^2 -
      one b u x y d) / u) (𝓝[>] 0) (𝓝 0) := by
  have he := emission_limit Expansion.to_zero x y d
  by_cases h : degree x = 0
  · rcases x with ⟨a,b',c,F⟩
    have ha : a = none ∧ b' = none ∧ c = none ∧ F = ∅ := by
      cases a <;> cases b' <;> cases c <;> simp [degree] at h ⊢; tauto
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ha
    have hn : ¬(d = false ∧ (false,false) = y.1) := by unfold regular at hr; grind
    simp [emission,observe,state,pair_empty (by decide : 0 < 2),hn,one,h]
  have hd := amp_diff b x
  by_cases h1 : degree x = 1
  · have ht := (slope_right (hd.sub_const (amplitude 0 (recur b 0) x))
        (by simp)).mul he
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hp : 0 < u := hu
    simp only [one,h1,if_true,factorized,pow_one]
    field_simp
  · have ha := hd.continuousAt.tendsto.comp Expansion.to_zero
    have h0 := Expansion.to_zero.pow (2 * degree x - 3)
    rw [zero_pow (by omega : 2 * degree x - 3 ≠ 0)] at h0
    have ht := (h0.mul ha).mul he
    rw [zero_mul,zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hp : 0 < u := hu
    simp only [Function.comp_apply,one,if_neg h1,sub_zero,factorized,
      pow_sub₀ _ hp.ne' (by omega : 3 ≤ 2*degree x),pow_mul]
    ring

theorem table_error (b : Bool) (y : Rec 2) (d : Bool) :
    Tendsto (fun u => (normTable b u y d - approxTable b u y d)/u)
      (𝓝[>] 0) (𝓝 0) := by
  unfold approxTable
  by_cases h : y.1 = (false,true) ∨ d = canLose y
  · have hr : regular y d := by
      rcases h with h|rfl
      · exact Or.inl (by simp [h])
      · exact regular_choice y
    simp only [if_pos h,normTable,pathTable,table,Finset.sum_div,← Finset.sum_sub_distrib]
    simpa using tendsto_finsetSum (s := Finset.univ) (fun x _ => path_error b x y d hr)
  · simp [h]

def wt (b d : Bool) (i : Time 2) := if d then (1/2:ℝ) else rate (recur b 0) i

theorem one_sum (b : Bool) (u : ℝ) (y : Rec 2) (d : Bool)
    (h : y.1 = (false,true) ∨ d = canLose y) :
    approxTable b u y d =
      ∑ i : Time 2, wt b d i * emission u (selected i d) y d := by
  classical
  rw [approxTable,if_pos h]
  let S := Finset.univ.image (fun i : Time 2 => selected i d)
  have hi : Function.Injective (fun i : Time 2 => selected i d) := by
    intro i j he
    have hy := congrArg observe he
    simp only [(selected_record (by decide : 0 < 2) _ _).1,Prod.mk.injEq,and_true] at hy
    exact distinct 2 hy
  have hz : ∑ x ∈ S, one b u x y d = ∑ x, one b u x y d := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    unfold one
    split
    · rename_i he
      have hn : ¬ ((observe x).2 = d ∧ (observe x).1.1 = y.1) := by
        intro hf
        have hc : d = canLose (observe x).1 ∨ (observe x).1.1 = (false,true) := by
          simp only [canLose,hf.2]
          exact h.symm
        obtain ⟨i,_,hsel⟩ := competitor (by decide : 0 < 2) he (observe x).1 d
          (Prod.ext rfl hf.1) hc
        exact hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hsel.symm⟩)
      simp [emission,hn]
    · rfl
  unfold S at hz
  rw [Finset.sum_image hi.injOn] at hz
  rw [← hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one,if_pos (selected_record (by decide : 0 < 2) i d).2]
  cases d <;> simp [wt,amplitude,selected,siteOnly,pairOnly,factor,quietMass]

end PairFloors
end
end RenewalQEC.Methods
