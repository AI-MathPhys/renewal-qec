import RenewalQEC.DistancePairLimit
import RenewalQEC.MethodsLP

/-! # A.6. The absolute single- and two-record minimax floors

The floors are first-order coefficients. For each fixed positive slack the
inequalities hold simultaneously for all rules at sufficiently small rates.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance Distance.LinearPair
namespace PairFloors

variable {K : ℕ} {ι : Type} {l : Filter ι} {p q : ι → ℝ}

def gap (A : Rec K → Bool → ℝ) (t : Time K) :=
  A (conflict t) false - A (conflict t) true

theorem leading_gap (hk : 0 < K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0))
    {t : Time K} (ht : t = 0 ∨ t = Fin.last K) :
    Tendsto (fun i => gap (lawA K (p i) (q i)) t) l (𝓝 (1/2)) ∧
    Tendsto (fun i => -gap (lawB K (p i) (q i)) t) l (𝓝 (1/4)) := by
  have aux {v : ι → ℝ} {w : ℝ} (hv : Tendsto v l (𝓝 w)) :
      Tendsto (fun i => gap (fun y d => table K (p i) (v i) (q i) y d / p i) t)
        l (𝓝 (1-w-1/2)) := by
    have h (d : Bool) := leading hk hp hv (hq.mono_right nhdsWithin_le_nhds)
      (conflict t) d (Or.inl (by simp [conflict]))
    have he := (h false).sub (h true)
    simp only [conflict_sum hk,rate,if_pos ht,Bool.false_eq_true,↓reduceIte] at he
    exact he
  constructor
  · simpa only [sub_zero,show (1:ℝ)-1/2=1/2 by norm_num] using aux (hp.mono_right nhdsWithin_le_nhds)
  · simpa only [show -((1:ℝ)-3/4-1/2)=1/4 by norm_num] using
      (aux (tendsto_const_nhds (x := (3/4:ℝ)))).neg

theorem row_charge (A B : Rec K → Bool → ℝ) (δ : RandomizedDecoder (Rec K) Bool)
    (t : Time K) {r : ℝ} (ha : 3*r ≤ gap A t) (hb : 3*r ≤ 2 * -gap B t) :
    3*r ≤ recordExcessRisk A δ (conflict t) + 2*recordExcessRisk B δ (conflict t) := by
  let y := conflict t
  have h₁ := mul_le_mul_of_nonneg_right ha (δ.nonneg y true)
  have h₂ := mul_le_mul_of_nonneg_right hb (δ.nonneg y false)
  have h₃ := le_maxClassMass A y false
  have h₄ := le_maxClassMass B y true
  unfold gap at h₁ h₂
  rw [LP.binary_loss,LP.binary_loss,LP.loss,LP.loss,← maxClassMass_bool,← maxClassMass_bool]
  change 3*r ≤ maxClassMass A y - _ + 2*(maxClassMass B y - _)
  rw [LP.complement] at h₂
  dsimp only [y] at *
  linarith

theorem rescale (A : Rec K → Bool → ℝ) (δ : RandomizedDecoder (Rec K) Bool)
    (y : Rec K) {u : ℝ} (hu : 0 < u) :
    recordExcessRisk (fun z d => A z d / u) δ y = recordExcessRisk A δ y / u := by
  rw [LP.binary_loss,LP.binary_loss,LP.loss,LP.loss,max_div_div_right hu.le]
  ring

theorem one_record (hk : 2 ≤ K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0))
    {t : Time K} (ht : t = 0 ∨ t = Fin.last K) {r : ℝ} (hr : r < 1/6) :
    ∀ᶠ i in l, ∀ δ : RandomizedDecoder (Rec K) Bool,
      3*r*p i ≤ recordExcessRisk (table K (p i) (p i) (q i)) δ (conflict t) +
        2*recordExcessRisk (table K (p i) (3/4) (q i)) δ (conflict t) := by
  obtain ⟨ha,hb⟩ := leading_gap (by omega : 0 < K) hp hq ht
  filter_upwards [hp.eventually self_mem_nhdsWithin,ha.eventually_const_lt (by linarith : 3*r < 1/2),
    hb.eventually_const_lt (by linarith : 3*r/2 < 1/4)] with i hi h₁ h₂ δ
  have hu : 0 < p i := hi
  have h := row_charge _ _ δ t h₁.le (by linarith : 3*r ≤ 2 * -gap (lawB K (p i) (q i)) t)
  unfold lawA lawB at h
  rw [rescale _ _ _ hu,rescale _ _ _ hu,← mul_div_assoc,← add_div] at h
  exact (le_div_iff₀ hu).mp h

theorem single (hk : 2 ≤ K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0))
    {t : Time K} (ht : t = 0 ∨ t = Fin.last K) {r : ℝ} (hr : r < 1/6) :
    ∀ᶠ i in l, ∀ δ : RandomizedDecoder (Rec K) Bool,
      r*p i ≤ max (recordExcessRisk (table K (p i) (p i) (q i)) δ (conflict t))
        (recordExcessRisk (table K (p i) (3/4) (q i)) δ (conflict t)) := by
  filter_upwards [one_record hk hp hq ht hr] with i hi δ
  have aux (a b : ℝ) (h : 3*r*p i ≤ a + 2*b) : r*p i ≤ max a b := by
    linarith [le_max_left a b,le_max_right a b]
  exact aux _ _ (hi δ)

theorem both (hk : 2 ≤ K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0))
    {r : ℝ} (hr : r < 1/3) : ∀ᶠ i in l, ∀ δ : RandomizedDecoder (Rec K) Bool,
      r*p i ≤ max (reg (table K (p i) (p i) (q i)) δ) (reg (table K (p i) (3/4) (q i)) δ) := by
  have h : r/2 < 1/6 := by linarith
  filter_upwards [one_record hk hp hq (Or.inl rfl) h, one_record hk hp hq (Or.inr rfl) h]
    with i h₁ h₂ δ
  have sum (A : Rec K → Bool → ℝ) :
      recordExcessRisk A δ (conflict 0) + recordExcessRisk A δ (conflict (Fin.last K)) ≤ reg A δ := by
    have he : conflict (0 : Time K) ≠ conflict (Fin.last K) :=
      (distinct K).ne (by simp [Fin.ext_iff,show 0 ≠ K by omega])
    rw [reg,excessRisk_eq_sum,← Finset.sum_pair he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => recordExcessRisk_nonneg A δ z
  let A := table K (p i) (p i) (q i)
  let B := table K (p i) (3/4) (q i)
  linarith only [sum A,sum B,h₁ δ,h₂ δ,le_max_left (reg A δ) (reg B δ),
    le_max_right (reg A δ) (reg B δ)]

end PairFloors

end
end RenewalQEC.Methods
