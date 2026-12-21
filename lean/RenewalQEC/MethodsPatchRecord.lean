import RenewalQEC.MethodsPatchChecks

/-! # F.2. Independent flips and the observed endpoints on a rotated patch -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance
namespace Patch

variable {m K : ℕ}

abbrev Check (m : ℕ) := Selected m ⊕ Rest m
abbrev Remainder (m K : ℕ) := (Check m × Fin K) → Bool
abbrev Sample (m K : ℕ) := Raw K (m*m) (Point m) (Remainder m K)
abbrev RecordBits (m K : ℕ) := (Option (Fin K)) → Check m → Bool

/-- The selected checks use two separate readout bits for the first and
last intermediate rounds. Their unused copies in the product law sum out. -/
def weight (q : ℝ) (z : Remainder m K) := ∏ a, bern q (z a)

theorem normalized (q : ℝ) : ∑ z : Remainder m K, weight q z = 1 := by
  have h : ∑ b, bern q b = 1 := by simp [bern]
  unfold weight
  rw [← Fintype.prod_sum (fun _ => bern q)]
  simp only [h,Finset.prod_const_one]

theorem nonneg {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (z : Remainder m K) :
    0 ≤ weight q z := by
  apply Finset.prod_nonneg
  intro a _
  unfold bern
  split
  · exact hq.1
  · exact sub_nonneg.mpr hq.2

def noise (z : Sample m K) : Option (Fin K) → Check m → Bool
  | none, _ => false
  | some t, .inl j =>
    if t.val = 0 then (z.2.1 j).1 else
    if t.val = K-1 then (z.2.1 j).2 else z.2.2 (.inl j,t)
  | some t, .inr j => z.2.2 (.inr j,t)

def cumulative (z : Site K) : Option (Fin K) → Bool
  | none => z.2
  | some t => z.1 t

def parity (x : Point m → Bool) : Check m → ℝ := Sum.elim (selected x) (other x)
def encode (s : ℝ) := decide (s = -1)

theorem decode {s : ℝ} (h : s ^ 2 = 1) : paritySign (encode s) = s := by
  rcases sq_eq_one_iff.mp h with hs | hs <;> norm_num [hs,paritySign,encode]

theorem norm {A : Type} [Fintype A] (x : A → Bool) :
    (∏ i, paritySign (x i)) ^ 2 = 1 := by
  rw [← Finset.prod_pow]
  simp [unit]

def observed (z : Sample m K) : RecordBits m K := fun t j =>
  encode (parity (fun i => cumulative (z.1 i) t) j * paritySign (noise z t j))

def label (z : Sample m K) := encode (logical (fun i => (z.1 i).2))

def detect (hk : 2 ≤ K) (y : RecordBits m K) (j : Selected m) : Bool :=
  decide (paritySign (y (some ⟨0,by omega⟩) (.inl j)) = -1 ∧
    paritySign (y (some ⟨K-1,by omega⟩) (.inl j)) * paritySign (y none (.inl j)) = -1)

theorem selected_obs (z : Sample m K) (t : Option (Fin K)) (j : Selected m) :
    paritySign (observed z t (.inl j)) =
      (∏ i : Fin 4, paritySign (cumulative (z.1 (tile m (j,i))) t)) * paritySign (noise z t (.inl j)) := by
  apply decode
  rw [mul_pow,unit,mul_one]
  exact norm (fun i : Fin 4 => cumulative (z.1 (tile m (j,i))) t)

theorem view (hk : 2 ≤ K) (z : Sample m K) (j : Selected m) :
    detect hk (observed z) j =
      hit (by omega : 0 < K) (fun i => z.1 (patchSites m (.inl (j,i))),z.2.1 j) := by
  have ht : K-1 ≠ 0 := by omega
  simp only [detect,selected_obs,hit,blockSign,ends,patchSites,left,noise,if_true,
    if_neg ht,cumulative,paritySign_xor,Finset.prod_mul_distrib]
  have h : paritySign false = 1 := rfl
  rw [h,mul_one]
  rw [mul_right_comm _ (paritySign (z.2.1 j).2)]

end Patch

end
end RenewalQEC.Methods
