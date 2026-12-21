import RenewalQEC.SequentialHistory
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Supplement B.4. One-step change of measure

We use the variational form of the binary information inequality. Its
continuation parameter is multiplied by the conditional likelihood ratio
B/A. Zero-probability observations under A can only lower the test payoff.
-/
namespace RenewalQEC.Sequential
noncomputable section
open Filter Topology Real

variable {A S Z D : Type}

structure Channel (A Z : Type) where
  mass : A → Z → ℝ
  nonneg : ∀ a z, 0 ≤ mass a z
  total : ∀ a, HasSum (mass a) 1

structure Comparison (P Q : Channel A Z) : Prop where
  ac : ∀ a z, 0 < P.mass a z → 0 < Q.mass a z
  finite : ∀ a, Summable fun z => P.mass a z * log (P.mass a z / Q.mass a z)

def information (P Q : Channel A Z) (a : A) :=
  ∑' z, P.mass a z * log (P.mass a z / Q.mass a z)

def mean (P : Channel A Z) (a : A) (f : Z → ℝ) := ∑' z, P.mass a z * f z

theorem mean_hasSum (P : Channel A Z) (a : A) {f : Z → ℝ} {b : ℝ}
    (h : ∀ z, 0 ≤ f z ∧ f z ≤ b) :
    HasSum (fun z => P.mass a z * f z) (mean P a f) :=
  (Summable.of_nonneg_of_le (fun z => mul_nonneg (P.nonneg _ _) (h z).1)
    (fun z => mul_le_mul_of_nonneg_left (h z).2 (P.nonneg a z))
    ((P.total a).mul_right b).summable).hasSum

theorem mean_range (P : Channel A Z) (a : A) {f : Z → ℝ} {b : ℝ}
    (h : ∀ z, 0 ≤ f z ∧ f z ≤ b) : 0 ≤ mean P a f ∧ mean P a f ≤ b := by
  refine ⟨tsum_nonneg fun z => mul_nonneg (P.nonneg _ _) (h z).1,?_⟩
  simpa using hasSum_le (fun z => mul_le_mul_of_nonneg_left (h z).2 (P.nonneg a z))
    (mean_hasSum P a h) ((P.total a).mul_right b)

def payoff (r s u x y : ℝ) :=
  x*log r + (1-x)*log s + 1 + log u - u*(y*r+(1-y)*s)

theorem constant_test {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    log r + 1 + log u - u*r ≤ 0 := by
  have h := log_le_sub_one_of_pos (mul_pos hu hr)
  rw [log_mul hu.ne' hr.ne'] at h
  linarith

theorem conditional_test {p q r s u x y c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hac : 0 < p → 0 < q) (hr : 0 < r) (hs : 0 < s) (hu : 0 < u)
    (hy : 0 ≤ y ∧ y ≤ 1) (he : ∀ v : ℝ, 0 < v → payoff r s v x y ≤ c) :
    p*(x*log r + (1-x)*log s + 1 + log u) - q*(u*(y*r+(1-y)*s)) ≤
      p*log (p/q) + p*c := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,zero_mul,add_zero]
    exact sub_nonpos.mpr (mul_nonneg hq (mul_nonneg hu.le
      (add_nonneg (mul_nonneg hy.1 hr.le) (mul_nonneg (sub_nonneg.mpr hy.2) hs.le))))
  have hq' := hac h
  have ht := mul_le_mul_of_nonneg_left (he (u*(q/p)) (mul_pos hu (div_pos hq' h))) h.le
  rw [payoff,log_mul hu.ne' (div_pos hq' h).ne',log_div hq'.ne' h.ne'] at ht
  rw [log_div h.ne' hq'.ne']
  have hw : p * (u * (q/p) * (y*r+(1-y)*s)) = q*(u*(y*r+(1-y)*s)) := by field_simp
  rw [← hw]
  linarith only [ht]

theorem one_step {P Q : Channel A Z} (H : Comparison P Q) (a : A)
    {r s u b : ℝ} (hr : 0 < r) (hs : 0 < s) (hu : 0 < u)
    {x y c : Z → ℝ} (hx : ∀ z, 0 ≤ x z ∧ x z ≤ 1)
    (hy : ∀ z, 0 ≤ y z ∧ y z ≤ 1) (hc : ∀ z, 0 ≤ c z ∧ c z ≤ b)
    (he : ∀ z v, 0 < v → payoff r s v (x z) (y z) ≤ c z) :
    payoff r s u (mean P a x) (mean Q a y) ≤ information P Q a + mean P a c := by
  have X := mean_hasSum P a hx
  have Y := mean_hasSum Q a hy
  have L := ((X.mul_right (log r)).add (((P.total a).sub X).mul_right (log s))).add
    ((P.total a).mul_right (1+log u))
  have M := ((Y.mul_right r).add (((Q.total a).sub Y).mul_right s)).mul_left u
  have ht := (H.finite a).hasSum.add (mean_hasSum P a hc)
  have he' := hasSum_le (hf := L.sub M) (hg := ht) (fun z => by
    simpa only [Pi.sub_apply,Pi.add_apply] using
      (show P.mass a z*x z*log r+(P.mass a z-P.mass a z*x z)*log s+P.mass a z*(1+log u) -
          u*(Q.mass a z*y z*r+(Q.mass a z-Q.mass a z*y z)*s) ≤
          P.mass a z*log (P.mass a z/Q.mass a z)+P.mass a z*c z from by
        linarith only [conditional_test (P.nonneg a z) (Q.nonneg a z)
          (H.ac a z) hr hs hu (hy z) (he z)]))
  unfold payoff information mean at *
  linarith only [he']

theorem info_nonnegative {P Q : Channel A Z} (H : Comparison P Q) (a : A) :
    0 ≤ information P Q a := by
  have hh (z : Z) : 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1 := ⟨le_rfl,zero_le_one⟩
  have he := one_step H a zero_lt_one zero_lt_one zero_lt_one
    (x := fun _ => 0) (y := fun _ => 0) (c := fun _ => 0) hh hh hh
    (fun _ v hv => by simpa [payoff] using constant_test zero_lt_one hv)
  simpa [payoff,mean] using he

end
end RenewalQEC.Sequential
