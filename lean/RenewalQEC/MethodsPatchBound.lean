import RenewalQEC.MethodsPatchRecord
import RenewalQEC.DistancePatch

/-! # F.2. Disjoint checks and the logical pulse on the actual odd patch -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance
namespace Patch

variable {m K : ℕ}

abbrev OutsideRow (m K : ℕ) := Outside (row m) → Site K

def data (a : Site K) (x : OutsideRow m K) :=
  joinData (support m) (fun _ => a) x

theorem change (x : OutsideRow m K) (t : Option (Fin K)) :
    (fun i => cumulative (data (pulse K) x i) t) =
    toggle (fun i => cumulative (data (quiet K) x i) t) (cumulative (pulse K) t) := by
  funext i
  obtain ⟨j,rfl⟩ := (support m).surjective i
  cases j with
  | inl j =>
    simp only [toggle,data,join_left]
    have hj : (support m (.inl j)).1 = 0 := rfl
    rw [if_pos hj]
    cases t <;> simp [cumulative,quiet,flat]
  | inr j =>
    have hn : (support m (.inr j)).1 ≠ 0 := by
      intro h
      have hj : (j.val).1 = 0 := h
      exact j.property ⟨j.val.2,Prod.ext hj.symm rfl⟩
    simp only [toggle,data,join_right,if_neg hn,Bool.xor_false]

theorem same (x : OutsideRow m K) (y : (Selected m → Boundary) × Remainder m K) :
    observed (data (quiet K) x,y) = observed (data (pulse K) x,y) := by
  funext t j
  have hn : noise (data (quiet K) x,y) t j = noise (data (pulse K) x,y) t j := by
    cases t <;> cases j <;> rfl
  simp only [observed,change x t,hn]
  cases j with
  | inl j => simp only [parity,Sum.elim_inl,selected_toggle]
  | inr j => simp only [parity,Sum.elim_inr,other_toggle]

theorem opposite (x : OutsideRow m K) (y : (Selected m → Boundary) × Remainder m K) :
    label (data (quiet K) x,y) ≠ label (data (pulse K) x,y) := by
  let X := fun i => cumulative (data (quiet K) x i) none
  change encode (logical X) ≠ encode (logical (fun i => cumulative (data (pulse K) x i) none))
  rw [change x none,logical_toggle]
  have h : logical X ^ 2 = 1 := norm (fun i => X (i,0))
  change encode (logical X) ≠ encode (logical X * paritySign true)
  rcases sq_eq_one_iff.mp h with he | he <;> norm_num [he,encode,paritySign]

def penalty (K m : ℕ) (p q : ℝ) :=
  minimax (joint (rawMass (source K p p) q (weight (m := m) (K := K) q)) observed label)
    (joint (rawMass (source K p (3/4)) q (weight (m := m) (K := K) q)) observed label)

theorem bound (hk : 2 ≤ K) (m : ℕ) {p q : ℝ} (hp : 0 < p) (hr : p < 1/((K:ℝ)+1))
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ penalty K m p q ∧ penalty K m p q ≤
      affinity (endpoint 4 p q p) (endpoint 4 p q (3/4)) ^ (m*m) / floorBase K p ^ (2*m+1) := by
  classical
  exact spatial_bound hk (by omega : 0 < 2*m+1) hp hr hq (nonneg hq) (normalized q)
    (patchSites m) (support m) observed label (detect hk) (view hk) same opposite

end Patch

end
end RenewalQEC.Methods
