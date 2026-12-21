import Mathlib.Algebra.BigOperators.Field
import RenewalQEC.SequentialCoverage

/-! # B.4. Exact conditional likelihood updates, including lost support -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Sequential
namespace Update

variable {Θ A Z : Type} [Fintype Θ]

def supported (p f : Z → ℝ) (z : Z) := if 0 < p z then f z else 0

theorem partial_mass {p f : Z → ℝ} (hn : ∀ z, 0 ≤ f z) {s : ℝ} (hs : HasSum f s) :
    Summable (supported p f) ∧ (∑' z, supported p f z) ≤ s := by
  have hl (z) : supported p f z ≤ f z := by
    unfold supported
    split
    · exact le_rfl
    · exact hn _
  have h := hs.summable.of_nonneg_of_le (fun z => by
    unfold supported
    split
    · exact hn _
    · exact le_rfl) hl
  exact ⟨h,(h.tsum_le_tsum hl hs.summable).trans_eq hs.tsum_eq⟩

variable (B : Library Θ A Z) (j i : Θ) (l : List Z)

def ratio (z : Z) := B.observe j (B.action l) z * (B.like i (z::l) / B.like j (z::l))

theorem candidate (h : 0 < B.like j l) :
    let a := B.action l
    let r := B.like i l / B.like j l
    let s := ∑' z, supported (B.observe j a) (B.observe i a) z
    HasSum (ratio B j i l) (r * s) ∧ r * s ≤ r ∧
    ((∀ z, B.observe j a z = 0 → B.observe i a z = 0) → r * s = r) ∧
    (0 < r → (r * s = r ↔ ∀ z, B.observe j a z = 0 → B.observe i a z = 0)) := by
  intro a r s
  have h0 : 0 ≤ r := div_nonneg (B.like_nn i l) h.le
  obtain ⟨hs,hle⟩ := partial_mass (p := B.observe j a) (B.nn i a) (B.prob i a)
  have ha (hc : ∀ z, B.observe j a z = 0 → B.observe i a z = 0) : r * s = r := by
    have e : supported (B.observe j a) (B.observe i a) = B.observe i a := by
      funext z
      unfold supported
      split
      · rfl
      · rename_i hz
        exact (hc z (le_antisymm (le_of_not_gt hz) (B.nn _ _ _))).symm
    unfold s
    rw [e,(B.prob i a).tsum_eq,mul_one]
  refine ⟨?_,mul_le_of_le_one_right h0 hle,ha,fun hr => ⟨?_,ha⟩⟩
  · have he (z : Z) : ratio B j i l z =
        r * supported (B.observe j a) (B.observe i a) z := by
      unfold ratio r supported
      rw [Library.like,Library.like]
      change B.observe j a z * (B.like i l * B.observe i a z / (B.like j l * B.observe j a z)) = _
      split
      · rename_i hz
        field_simp
      · rename_i hz
        rw [le_antisymm (le_of_not_gt hz) (B.nn _ _ _),zero_mul,mul_zero]
    rw [show ratio B j i l = _ from funext he]
    exact hs.hasSum.mul_left r
  · intro he z hz
    have hs1 : s = 1 := mul_left_cancel₀ hr.ne' (he.trans (mul_one _).symm)
    have hd := (B.prob i a).sub hs.hasSum
    have hd0 (x : Z) : 0 ≤ B.observe i a x - supported (B.observe j a) (B.observe i a) x := by
      unfold supported
      split <;> simp [B.nn]
    have hl := hd.summable.le_tsum z (fun x _ => hd0 x)
    rw [hd.tsum_eq,show (∑' x, supported (B.observe j a) (B.observe i a) x) = 1 from hs1] at hl
    simp only [supported,hz,lt_self_iff_false,if_false,sub_zero,sub_self] at hl
    exact le_antisymm hl (B.nn _ _ _)

def increment (z : Z) := B.observe j (B.action l) z * (B.mix (z::l) / B.like j (z::l))

theorem mixture (h : 0 < B.like j l) :
    B.mix [] / B.like j [] = 1 ∧ 0 ≤ B.mix l / B.like j l ∧
    Summable (increment B j l) ∧ (∑' z, increment B j l z) ≤ B.mix l / B.like j l ∧
    ((∀ i z, B.observe j (B.action l) z = 0 → B.observe i (B.action l) z = 0) →
      (∑' z, increment B j l z) = B.mix l / B.like j l) := by
  let S := fun i => B.like i l / B.like j l *
    ∑' z, supported (B.observe j (B.action l)) (B.observe i (B.action l)) z
  have H : HasSum (increment B j l) (∑ i, B.prior i * S i) := by
    have e : increment B j l = fun z => ∑ i, B.prior i * ratio B j i l z := by
      funext z
      rw [increment,Library.mix,Finset.sum_div,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by unfold ratio; ring
    rw [e]
    exact hasSum_sum fun i _ => ((candidate B j i l h).1).mul_left (B.prior i)
  refine ⟨by simp [B.mix_nil,Library.like],div_nonneg (B.mix_nn _) h.le,H.summable,?_⟩
  rw [H.tsum_eq,Library.mix,Finset.sum_div]
  simp_rw [mul_div_assoc]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (candidate B j i l h).2.1 (B.positive i).le,fun hc => Finset.sum_congr rfl fun i _ =>
      congrArg (B.prior i * ·) ((candidate B j i l h).2.2.1 (hc i))⟩

end Update
end
end RenewalQEC.Methods
