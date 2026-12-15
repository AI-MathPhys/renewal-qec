import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import RenewalQEC.MathlibExt.FiniteHoeffding
import RenewalQEC.SyndromeIdentification

/-!
# Finite-Sample Certified Decision Intervals (Theorem S5 & SI Section B.2)

This file formalizes **Theorem S5** (`thm:supp_interval`, SI Section B.3 `supp:certification`) and
the **noiseless Hoeffding calibration budget** (`N ≥ 22,112` at 5% error, SI Section B.2) from
*Temporal fault memory and the limits of local noise calibration in quantum error correction*.

## Main results

* `CertParam`, `paramBox`, `forwardMoments`, `feasibleSet`: the compact parameter box
  `[0, 1/2] × [0, 1]^{T-1} × [0, 1/2]^2`, the `J = T + 2` interior parity moments
  `(M_L, M_R, C_0, …, C_{T-1})`, and the compact moment-and-nonnegativity feasible set `𝒞`.
* `forwardMoments_eq_noisyMoments`: exact agreement between `forwardMoments` and the microscopic
  noisy check-change moments `noisyMomentL`, `noisyMomentR`, `noisyCrossMoment`.
* `isCompact_feasibleSet` & `certBounds_attained`: compactness of `𝒞` and attainment of the
  certified lower/upper margin bounds `L_y = min_{θ ∈ 𝒞} G_y(θ)` and `H_y = max_{θ ∈ 𝒞} G_y(θ)`.
* `finite_sample_certified_decision_interval` (**Theorem S5**, `thm:supp_interval`):
  with probability at least `1 - α` over `N ≥ 1` independent calibration shots at Hoeffding radius
  `ε_N = √(2 log (2(T + 2)/α) / N)`, the feasible set `𝒞` contains `θ*` and simultaneously for
  every syndrome record `y`, `L_y ≤ G_y(θ*) ≤ H_y`, so `L_y > 0` certifies class 0 and `H_y < 0`
  certifies class 1.
* `finite_sample_certified_ideal_margin` & `finite_sample_certified_noisy_margin`: direct
  instantiations of Theorem S2 for the ideal-readout and noisy-interior-readout three-qubit
  logical decision margins `W_0(y; θ) - W_1(y; θ)`.
* `hoeffding_threshold_22112` & `noiseless_hoeffding_budget_22112` (**SI Section B.1**):
  exact proof that `N = 22,112` is the sharp integer Hoeffding threshold for separating Witness
  Laws A and B at midpoint `19/243` with misclassification probability at most `0.05`.
-/

namespace RenewalQEC

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### 1. Parameter box, forward moments, and feasible set -/

/-- Parameter tuple `θ = (p, (r_1, …, r_{T-1}), q_L, q_R)` for `T`-round calibration. -/
abbrev CertParam (T : ℕ) : Type := ℝ × (Fin (T - 1) → ℝ) × ℝ × ℝ

/-- Marginal fault probability `p`. -/
def CertParam.p {T : ℕ} (θ : CertParam T) : ℝ := θ.1

/-- Return-probability vector `(r_1, …, r_{T-1})`. -/
def CertParam.rVec {T : ℕ} (θ : CertParam T) : Fin (T - 1) → ℝ := θ.2.1

/-- Left check raw readout flip probability `q_L`. -/
def CertParam.qL {T : ℕ} (θ : CertParam T) : ℝ := θ.2.2.1

/-- Right check raw readout flip probability `q_R`. -/
def CertParam.qR {T : ℕ} (θ : CertParam T) : ℝ := θ.2.2.2

/-- Return-probability function `ℕ → ℝ` extracted from `θ : CertParam T` on lags `1 ≤ k < T`. -/
def CertParam.ret {T : ℕ} (θ : CertParam T) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k < T then θ.rVec ⟨k - 1, by omega⟩ else 0

/-- Construct a `CertParam T` from `(p, r, qL, qR)`. -/
def mkCertParam (T : ℕ) (p : ℝ) (r : ℕ → ℝ) (qL qR : ℝ) : CertParam T :=
  (p, fun i : Fin (T - 1) => r (i.val + 1), qL, qR)

lemma mkCertParam_ret {T : ℕ} (p : ℝ) (r : ℕ → ℝ) (qL qR : ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkT : k < T) :
    (mkCertParam T p r qL qR).ret k = r k := by
  simp only [CertParam.ret, CertParam.rVec, mkCertParam, hk1, hkT, and_self, ↓reduceDIte]
  congr 1
  omega

/-- The compact parameter domain `[0, 1/2] × [0, 1]^{T-1} × [0, 1/2]^2` (SI Section B.4). -/
def paramBox (T : ℕ) : Set (CertParam T) :=
  Set.Icc (0 : ℝ) (1 / 2) ×ˢ
    (Set.univ.pi (fun _ : Fin (T - 1) => Set.Icc (0 : ℝ) 1)) ×ˢ
    Set.Icc (0 : ℝ) (1 / 2) ×ˢ
    Set.Icc (0 : ℝ) (1 / 2)

lemma isCompact_paramBox (T : ℕ) : IsCompact (paramBox T) := by
  unfold paramBox
  exact isCompact_Icc.prod
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))

/-- Forward moment vector `μ(θ) = (M_L, M_R, C_0, C_1, …, C_{T-1}) ∈ ℝ^{T+2}`
(SI Sections B.2 & B.4). -/
def forwardMoments (T : ℕ) (θ : CertParam T) (j : Fin (T + 2)) : ℝ :=
  let mSq := (1 - 2 * θ.p) ^ 2
  let aL := (1 - 2 * θ.qL) ^ 2
  let aR := (1 - 2 * θ.qR) ^ 2
  if j.val = 0 then mSq * aL
  else if j.val = 1 then mSq * aR
  else if j.val = 2 then mSq * aL * aR
  else mSq * aL * aR * (1 - 4 * θ.p + 4 * θ.p * θ.ret (j.val - 2))

/-- Exact agreement between `forwardMoments` and the microscopic noisy interior check-change
moments of `SyndromeIdentification.lean` (Proposition S2). -/
theorem forwardMoments_eq_noisyMoments {T : ℕ} (hT : 1 ≤ T) (θ : CertParam T) :
    let t0 : Fin T := ⟨0, by omega⟩
    forwardMoments T θ ⟨0, by omega⟩ = noisyMomentL θ.p θ.ret θ.qL θ.qR t0 ∧
    forwardMoments T θ ⟨1, by omega⟩ = noisyMomentR θ.p θ.ret θ.qL θ.qR t0 ∧
    forwardMoments T θ ⟨2, by omega⟩ = noisyCrossMoment θ.p θ.ret θ.qL θ.qR t0 t0 ∧
    ∀ k : ℕ, 1 ≤ k → ∀ hkT : k < T,
      forwardMoments T θ ⟨k + 2, by omega⟩ =
        noisyCrossMoment θ.p θ.ret θ.qL θ.qR t0 ⟨k, hkT⟩ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [forwardMoments, ↓reduceIte]
    rw [noisyMomentL_eq]
  · simp only [forwardMoments, one_ne_zero, ↓reduceIte]
    rw [noisyMomentR_eq]
  · simp only [forwardMoments, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
    rw [noisyCrossMoment_factor, idealCrossCheckMoment_eq_zero]
  · intro k hk1 hkT
    have h0 : k + 2 ≠ 0 := by omega
    have h1 : k + 2 ≠ 1 := by omega
    have h2 : k + 2 ≠ 2 := by omega
    simp only [forwardMoments, h0, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
    have hlt : (⟨0, by omega⟩ : Fin T) < ⟨k, hkT⟩ := by
      change 0 < k; omega
    rw [noisyCrossMoment_factor, idealCrossCheckMoment_eq_pos θ.p θ.ret hlt]
    simp only [Nat.sub_zero]
    ring

/-! ### 1b. Nonnegativity of finite-horizon word probabilities for any `WaitingTimeLaw` -/

/-- Waiting-time tail survival probability `S_k = 1 - ∑_{w=0}^k f_w = ℙ(W > k)`. -/
def tailSurvival (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 - ∑ w ∈ Finset.range (k + 1), f w

lemma tailSurvival_zero {f : ℕ → ℝ} (hf0 : f 0 = 0) : tailSurvival f 0 = 1 := by
  simp [tailSurvival, hf0]

lemma tailSurvival_succ (f : ℕ → ℝ) (k : ℕ) :
    tailSurvival f (k + 1) = tailSurvival f k - f (k + 1) := by
  unfold tailSurvival
  rw [Finset.sum_range_succ]
  ring

lemma tailSurvival_nonneg (L : WaitingTimeLaw) (k : ℕ) : 0 ≤ tailSurvival L.pmf k := by
  unfold tailSurvival
  linarith [L.sum_pmf_le_one (Finset.range (k + 1))]

/-- Discrete renewal-survival convolution identity `∑_{j=0}^k S_{k-j} r_j = 1`. -/
lemma sum_tailSurvival_mul_returnProb {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), tailSurvival f (k - j) * returnProb f j = 1
  | 0 => by simp [tailSurvival_zero hf0]
  | k + 1 => by
    rw [Finset.sum_range_succ, Nat.sub_self, tailSurvival_zero hf0, one_mul]
    have hstep : ∀ j ∈ Finset.range (k + 1),
        tailSurvival f (k + 1 - j) * returnProb f j =
          tailSurvival f (k - j) * returnProb f j - f (k + 1 - j) * returnProb f j := by
      intro j hj
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, tailSurvival_succ, sub_mul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib,
      sum_tailSurvival_mul_returnProb hf0 k]
    have hrefl : ∑ j ∈ Finset.range (k + 1), f (k + 1 - j) * returnProb f j =
        returnProb f (k + 1) := by
      rw [returnProb]
      have h := Finset.sum_range_reflect (fun i => f (i + 1) * returnProb f (k - i)) (k + 1)
      rw [← h]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < k + 1 := Finset.mem_range.mp hj
      have h1 : k + 1 - 1 - j + 1 = k + 1 - j := by omega
      have h2 : k - (k + 1 - 1 - j) = j := by omega
      rw [h1, h2]
    rw [hrefl]
    ring

/-- Sum of the first `T` waiting-time tail probabilities is bounded by the mean waiting time. -/
lemma sum_tailSurvival_le_mean (L : WaitingTimeLaw) (T : ℕ) :
    ∑ a ∈ Finset.range T, tailSurvival L.pmf a ≤ L.mean := by
  have htsum_tail : ∀ a : ℕ,
      tailSurvival L.pmf a = ∑' w : ℕ, if a < w then L.pmf w else 0 := by
    intro a
    have hs_gt : Summable (fun w : ℕ => if a < w then L.pmf w else 0) :=
      L.pmf_summable.of_nonneg_of_le
        (fun w => by split_ifs <;> [exact L.pmf_nonneg w; exact le_rfl])
        (fun w => by split_ifs <;> [exact le_rfl; exact L.pmf_nonneg w])
    have hs_le : Summable (fun w : ℕ => if w ≤ a then L.pmf w else 0) :=
      L.pmf_summable.of_nonneg_of_le
        (fun w => by split_ifs <;> [exact L.pmf_nonneg w; exact le_rfl])
        (fun w => by split_ifs <;> [exact le_rfl; exact L.pmf_nonneg w])
    have hfin : ∑ w ∈ Finset.range (a + 1), L.pmf w =
        ∑' w : ℕ, if w ≤ a then L.pmf w else 0 := by
      symm
      rw [tsum_eq_sum (s := Finset.range (a + 1))]
      · refine Finset.sum_congr rfl fun w hw => ?_
        have hwa : w ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
        rw [if_pos hwa]
      · intro w hw
        have hwa : ¬ w ≤ a := by simp only [Finset.mem_range] at hw; omega
        rw [if_neg hwa]
    have hadd : (∑' w : ℕ, if w ≤ a then L.pmf w else 0) +
        (∑' w : ℕ, if a < w then L.pmf w else 0) = 1 := by
      rw [← hs_le.tsum_add hs_gt]
      have hpt : ∀ w : ℕ, (if w ≤ a then L.pmf w else 0) + (if a < w then L.pmf w else 0) =
          L.pmf w := by
        intro w
        by_cases hw : w ≤ a
        · rw [if_pos hw, if_neg (by omega), add_zero]
        · rw [if_neg hw, if_pos (by omega), zero_add]
      simp_rw [hpt]
      exact L.tsum_pmf
    unfold tailSurvival
    rw [hfin]
    linarith
  have hs_gt : ∀ a ∈ Finset.range T, Summable (fun w : ℕ => if a < w then L.pmf w else 0) :=
    fun a _ => L.pmf_summable.of_nonneg_of_le
      (fun w => by split_ifs <;> [exact L.pmf_nonneg w; exact le_rfl])
      (fun w => by split_ifs <;> [exact le_rfl; exact L.pmf_nonneg w])
  simp_rw [htsum_tail]
  rw [← Summable.tsum_finsetSum hs_gt]
  have hs_sum : Summable (fun w : ℕ => ∑ a ∈ Finset.range T, if a < w then L.pmf w else 0) :=
    summable_sum hs_gt
  refine hs_sum.tsum_le_tsum (fun w => ?_) L.mean_summable
  have hcard : ∑ a ∈ Finset.range T, (if a < w then L.pmf w else 0) =
      (((Finset.range T).filter (· < w)).card : ℝ) * L.pmf w := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  have hsub : (Finset.range T).filter (· < w) ⊆ Finset.range w := fun a ha =>
    Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
  have hcle : (((Finset.range T).filter (· < w)).card : ℝ) ≤ (w : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range w)
  exact mul_le_mul_of_nonneg_right hcle (L.pmf_nonneg w)

/-- Consecutive-gap product along a list of natural numbers. -/
def chainProdNat (f : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | [_] => 1
  | a :: b :: tl => f (b - a) * chainProdNat f (b :: tl)

lemma chainProdNat_nonneg {f : ℕ → ℝ} (hf : ∀ w, 0 ≤ f w) :
    ∀ l : List ℕ, 0 ≤ chainProdNat f l
  | [] => by simp [chainProdNat]
  | [_] => by simp [chainProdNat]
  | a :: b :: tl => mul_nonneg (hf _) (chainProdNat_nonneg hf (b :: tl))

lemma chainProdNat_append_cons (f : ℕ → ℝ) (x : ℕ) (l₂ : List ℕ) :
    ∀ l₁ : List ℕ,
      chainProdNat f (l₁ ++ x :: l₂) = chainProdNat f (l₁ ++ [x]) * chainProdNat f (x :: l₂)
  | [] => by simp [chainProdNat]
  | [a] => by simp [chainProdNat]
  | a :: b :: tl => by
    show f (b - a) * chainProdNat f ((b :: tl) ++ x :: l₂) =
      (f (b - a) * chainProdNat f ((b :: tl) ++ [x])) * chainProdNat f (x :: l₂)
    rw [chainProdNat_append_cons f x l₂ (b :: tl), mul_assoc]

lemma chainProdNat_map_val {T : ℕ} (r : ℕ → ℝ) :
    ∀ l : List (Fin T), chainProdNat r (l.map Fin.val) = chainProd r l
  | [] => rfl
  | [_] => rfl
  | a :: b :: tl => by
    show r (b.val - a.val) * chainProdNat r ((b :: tl).map Fin.val) =
      r (b.val - a.val) * chainProd r (b :: tl)
    rw [chainProdNat_map_val r (b :: tl)]

lemma sort_split_at_pivot {U V : Finset ℕ} {x : ℕ}
    (hU : ∀ u ∈ U, u < x) (hV : ∀ v ∈ V, x < v) :
    (U ∪ insert x V).sort (· ≤ ·) = U.sort (· ≤ ·) ++ x :: V.sort (· ≤ ·) := by
  have hndU : (U.sort (· ≤ ·)).Nodup := U.sort_nodup _
  have hndV : (V.sort (· ≤ ·)).Nodup := V.sort_nodup _
  have hnd_rhs : (U.sort (· ≤ ·) ++ x :: V.sort (· ≤ ·)).Nodup := by
    rw [List.nodup_append, List.nodup_cons]
    refine ⟨hndU, ⟨fun hxV => lt_irrefl x (hV x ((Finset.mem_sort _).mp hxV)), hndV⟩, ?_⟩
    intro u hu y hy
    have hu' := hU u ((Finset.mem_sort _).mp hu)
    rcases List.mem_cons.mp hy with rfl | hyV
    · exact ne_of_lt hu'
    · exact ne_of_lt (lt_trans hu' (hV y ((Finset.mem_sort _).mp hyV)))
  have hsort_rhs : (U.sort (· ≤ ·) ++ x :: V.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨U.pairwise_sort _, ⟨fun v hv => le_of_lt (hV v ((Finset.mem_sort _).mp hv)),
      V.pairwise_sort _⟩, ?_⟩
    intro u hu y hy
    have hu' := hU u ((Finset.mem_sort _).mp hu)
    rcases List.mem_cons.mp hy with rfl | hyV
    · exact le_of_lt hu'
    · exact le_of_lt (lt_trans hu' (hV y ((Finset.mem_sort _).mp hyV)))
  have hperm : ((U ∪ insert x V).sort (· ≤ ·)).Perm (U.sort (· ≤ ·) ++ x :: V.sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd_rhs]
    intro a
    simp [Finset.mem_sort, List.mem_append, List.mem_cons]
    tauto
  exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _) hsort_rhs

lemma chainProdNat_split_at_pivot (f : ℕ → ℝ) {U V : Finset ℕ} {x : ℕ}
    (hU : ∀ u ∈ U, u < x) (hV : ∀ v ∈ V, x < v) :
    chainProdNat f ((U ∪ insert x V).sort (· ≤ ·)) =
      chainProdNat f ((insert x U).sort (· ≤ ·)) * chainProdNat f ((insert x V).sort (· ≤ ·)) := by
  have h1 := sort_split_at_pivot hU hV
  have h2 : (insert x U).sort (· ≤ ·) = U.sort (· ≤ ·) ++ [x] := by
    have h := sort_split_at_pivot (U := U) (V := ∅) (x := x) hU (fun _ hv => by simp at hv)
    simpa [Finset.union_singleton] using h
  have h3 : (insert x V).sort (· ≤ ·) = x :: V.sort (· ≤ ·) := by
    have h := sort_split_at_pivot (U := ∅) (V := V) (x := x) (fun _ hu => by simp at hu) hV
    simpa using h
  rw [h1, h2, h3, chainProdNat_append_cons]

lemma chainProdNat_sort_pair (f : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    chainProdNat f (({a, b} : Finset ℕ).sort (· ≤ ·)) = f (b - a) := by
  have h := sort_split_at_pivot (U := {a}) (V := ∅) (x := b)
    (fun u hu => (Finset.mem_singleton.mp hu) ▸ hab) (fun _ hv => by simp at hv)
  have heq : ({a} ∪ insert b ∅ : Finset ℕ) = {a, b} := by ext x; simp
  rw [heq] at h
  simp [h, chainProdNat]

/-- Sum of `chainProdNat f` over all subsets of the open interval `(a, b)` equals `returnProb f (b - a)`. -/
lemma sum_chainProdNat_Ioo (f : ℕ → ℝ) :
    ∀ d a b : ℕ, b - a = d → a < b →
      ∑ S ∈ (Finset.Ioo a b).powerset,
        chainProdNat f ((insert a (insert b S)).sort (· ≤ ·)) = returnProb f (b - a) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b hd hab
    have hdpos : 0 < d := by omega
    -- Split `S = ∅` from nonempty `S ⊆ Ioo a b`, grouped by `c = S.min' hS`.
    have hpow : (Finset.Ioo a b).powerset =
        insert ∅ ((Finset.Ioo a b).biUnion fun c =>
          ((Finset.Ioo c b).powerset).image (insert c)) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Ioo,
        Finset.mem_image]
      constructor
      · intro hS
        by_cases hne : S.Nonempty
        · right
          let c := S.min' hne
          have hcS : c ∈ S := Finset.min'_mem S hne
          have hcI : a < c ∧ c < b := Finset.mem_Ioo.mp (hS hcS)
          refine ⟨c, hcI, S.erase c, ?_, Finset.insert_erase hcS⟩
          intro x hx
          have hxS := Finset.mem_of_mem_erase hx
          have hxc : x ≠ c := (Finset.mem_erase.mp hx).1
          have hcx : c ≤ x := Finset.min'_le S x hxS
          exact Finset.mem_Ioo.mpr ⟨lt_of_le_of_ne hcx hxc.symm, (Finset.mem_Ioo.mp (hS hxS)).2⟩
        · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
      · rintro (rfl | ⟨c, ⟨hac, hcb⟩, S', hS', rfl⟩)
        · exact Finset.empty_subset _
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_Ioo.mpr ⟨hac, hcb⟩
          · have hxI := Finset.mem_Ioo.mp (hS' hx')
            exact Finset.mem_Ioo.mpr ⟨lt_trans hac hxI.1, hxI.2⟩
    have hempty_not : (∅ : Finset ℕ) ∉ (Finset.Ioo a b).biUnion (fun c =>
        ((Finset.Ioo c b).powerset).image (insert c)) := by
      simp
    have hdisj : ((Finset.Ioo a b : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun c => ((Finset.Ioo c b).powerset).image (insert c)) := by
      intro c₁ _ c₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_powerset]
      rintro S ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, heq⟩
      have hmin1 : ∀ x ∈ insert c₁ S₁, c₁ ≤ x := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact le_rfl
        · exact le_of_lt (Finset.mem_Ioo.mp (hS₁ hx1)).1
      have hmin2 : ∀ x ∈ insert c₂ S₂, c₂ ≤ x := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact le_rfl
        · exact le_of_lt (Finset.mem_Ioo.mp (hS₂ hx2)).1
      have hc1_le : c₁ ≤ c₂ := hmin1 c₂ (heq ▸ Finset.mem_insert_self c₂ S₂)
      have hc2_le : c₂ ≤ c₁ := hmin2 c₁ (heq.symm ▸ Finset.mem_insert_self c₁ S₁)
      exact hne (le_antisymm hc1_le hc2_le)
    rw [hpow, Finset.sum_insert hempty_not, Finset.sum_biUnion hdisj]
    have h0 : chainProdNat f ((insert a (insert b (∅ : Finset ℕ))).sort (· ≤ ·)) = f (b - a) :=
      chainProdNat_sort_pair f hab
    rw [h0]
    have hinner : ∀ c ∈ Finset.Ioo a b,
        ∑ S ∈ ((Finset.Ioo c b).powerset).image (insert c),
          chainProdNat f ((insert a (insert b S)).sort (· ≤ ·)) =
        f (c - a) * returnProb f (b - c) := by
      intro c hc
      have hcI := Finset.mem_Ioo.mp hc
      rw [Finset.sum_image]
      · have hsplit : ∀ S' ∈ (Finset.Ioo c b).powerset,
            chainProdNat f ((insert a (insert b (insert c S'))).sort (· ≤ ·)) =
              f (c - a) * chainProdNat f ((insert c (insert b S')).sort (· ≤ ·)) := by
          intro S' hS'
          have hS'sub := Finset.mem_powerset.mp hS'
          have hset : insert a (insert b (insert c S')) = {a} ∪ insert c (insert b S') := by
            ext x; simp; tauto
          rw [hset]
          have hU : ∀ u ∈ ({a} : Finset ℕ), u < c := fun u hu =>
            (Finset.mem_singleton.mp hu) ▸ hcI.1
          have hV : ∀ v ∈ insert b S', c < v := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact hcI.2
            · exact (Finset.mem_Ioo.mp (hS'sub hv')).1
          rw [chainProdNat_split_at_pivot f hU hV]
          have hpair : insert c ({a} : Finset ℕ) = {a, c} := by ext x; simp [or_comm]
          rw [hpair, chainProdNat_sort_pair f hcI.1]
        rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum,
          ih (b - c) (by omega) c b rfl hcI.2]
      · intro S₁ hS₁ S₂ hS₂ heq
        have hc1 : c ∉ S₁ := fun h => lt_irrefl c (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hS₁ h)).1
        have hc2 : c ∉ S₂ := fun h => lt_irrefl c (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hS₂ h)).1
        have := congrArg (fun s => Finset.erase s c) heq
        simpa [Finset.erase_insert hc1, Finset.erase_insert hc2] using this
    rw [Finset.sum_congr rfl hinner]
    -- Match with `returnProb f (b - a)` using `b - a = (d - 1) + 1`.
    obtain ⟨m, hm⟩ : ∃ m, b - a = m + 1 := ⟨d - 1, by omega⟩
    rw [hm, returnProb, Finset.sum_range_succ]
    simp only [Nat.sub_self, returnProb_zero, mul_one]
    have hsum_eq : ∑ c ∈ Finset.Ioo a b, f (c - a) * returnProb f (b - c) =
        ∑ j ∈ Finset.range m, f (j + 1) * returnProb f (m - j) := by
      refine Finset.sum_bij (fun c _ => c - a - 1) ?_ ?_ ?_ ?_
      · intro c hc; dsimp only; have := Finset.mem_Ioo.mp hc; exact Finset.mem_range.mpr (by omega)
      · intro c₁ hc₁ c₂ hc₂ heq; dsimp only at heq
        have h1 := Finset.mem_Ioo.mp hc₁; have h2 := Finset.mem_Ioo.mp hc₂; omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨a + j + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro c hc
        have hc' := Finset.mem_Ioo.mp hc
        have h1 : c - a - 1 + 1 = c - a := by omega
        have h2 : m - (c - a - 1) = b - c := by omega
        rw [h1, h2]
    rw [hsum_eq, add_comm]

/-- Prefix marginalization before the first required fault `a`: sums to `1`. -/
lemma sum_prefix_tailSurvival {f : ℕ → ℝ} (hf0 : f 0 = 0) (a : ℕ) :
    ∑ S ∈ (Finset.range a).powerset,
      tailSurvival f ((insert a S).min' (Finset.insert_nonempty a S)) *
        chainProdNat f ((insert a S).sort (· ≤ ·)) = 1 := by
  have hpow : (Finset.range a).powerset =
      insert ∅ ((Finset.range a).biUnion fun c =>
        ((Finset.Ioo c a).powerset).image (insert c)) := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image]
    constructor
    · intro hS
      by_cases hne : S.Nonempty
      · right
        let c := S.min' hne
        have hcS : c ∈ S := Finset.min'_mem S hne
        have hca : c < a := Finset.mem_range.mp (hS hcS)
        refine ⟨c, hca, S.erase c, ?_, Finset.insert_erase hcS⟩
        intro x hx
        have hxS := Finset.mem_of_mem_erase hx
        have hxc : x ≠ c := (Finset.mem_erase.mp hx).1
        have hcx : c ≤ x := Finset.min'_le S x hxS
        exact Finset.mem_Ioo.mpr ⟨lt_of_le_of_ne hcx hxc.symm, Finset.mem_range.mp (hS hxS)⟩
      · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
    · rintro (rfl | ⟨c, hca, S', hS', rfl⟩)
      · exact Finset.empty_subset _
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_range.mpr hca
        · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hS' hx')).2
  have hempty_not : (∅ : Finset ℕ) ∉ (Finset.range a).biUnion (fun c =>
      ((Finset.Ioo c a).powerset).image (insert c)) := by simp
  have hdisj : ((Finset.range a : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun c => ((Finset.Ioo c a).powerset).image (insert c)) := by
    intro c₁ _ c₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_powerset]
    rintro S ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, heq⟩
    have hmin1 : ∀ x ∈ insert c₁ S₁, c₁ ≤ x := fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun h => h ▸ le_rfl)
        (fun h => le_of_lt (Finset.mem_Ioo.mp (hS₁ h)).1)
    have hmin2 : ∀ x ∈ insert c₂ S₂, c₂ ≤ x := fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun h => h ▸ le_rfl)
        (fun h => le_of_lt (Finset.mem_Ioo.mp (hS₂ h)).1)
    exact hne (le_antisymm (hmin1 c₂ (heq ▸ Finset.mem_insert_self c₂ S₂))
      (hmin2 c₁ (heq.symm ▸ Finset.mem_insert_self c₁ S₁)))
  rw [hpow, Finset.sum_insert hempty_not, Finset.sum_biUnion hdisj]
  have h0 : tailSurvival f ((insert a (∅ : Finset ℕ)).min' (Finset.insert_nonempty a ∅)) *
      chainProdNat f ((insert a (∅ : Finset ℕ)).sort (· ≤ ·)) = tailSurvival f a := by
    simp [chainProdNat]
  rw [h0]
  have hinner : ∀ c ∈ Finset.range a,
      ∑ S ∈ ((Finset.Ioo c a).powerset).image (insert c),
        tailSurvival f ((insert a S).min' (Finset.insert_nonempty a S)) *
          chainProdNat f ((insert a S).sort (· ≤ ·)) =
      tailSurvival f c * returnProb f (a - c) := by
    intro c hc
    have hca : c < a := Finset.mem_range.mp hc
    rw [Finset.sum_image]
    · have hterm : ∀ S' ∈ (Finset.Ioo c a).powerset,
          tailSurvival f ((insert a (insert c S')).min' (Finset.insert_nonempty a _)) *
            chainProdNat f ((insert a (insert c S')).sort (· ≤ ·)) =
          tailSurvival f c * chainProdNat f ((insert c (insert a S')).sort (· ≤ ·)) := by
        intro S' hS'
        have hS'sub := Finset.mem_powerset.mp hS'
        have hmin : (insert a (insert c S')).min' (Finset.insert_nonempty a _) = c := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self c S'))
          · refine Finset.le_min' _ _ _ fun x hx => ?_
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact le_of_lt hca
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact le_rfl
              · exact le_of_lt (Finset.mem_Ioo.mp (hS'sub hx2)).1
        have hcomm : insert a (insert c S') = insert c (insert a S') := Finset.insert_comm a c S'
        rw [hmin, hcomm]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_chainProdNat_Ioo f (a - c) c a rfl hca]
    · intro S₁ hS₁ S₂ hS₂ heq
      have hc1 : c ∉ S₁ := fun h => lt_irrefl c (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hS₁ h)).1
      have hc2 : c ∉ S₂ := fun h => lt_irrefl c (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hS₂ h)).1
      have := congrArg (fun s => Finset.erase s c) heq
      simpa [Finset.erase_insert hc1, Finset.erase_insert hc2] using this
  rw [Finset.sum_congr rfl hinner]
  rw [← sum_tailSurvival_mul_returnProb hf0 a, Finset.sum_range_succ']
  simp only [Nat.sub_zero, returnProb_zero, mul_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_bij (fun c _ => a - c - 1) ?_ ?_ ?_ ?_
  · intro c hc; dsimp only; have := Finset.mem_range.mp hc; exact Finset.mem_range.mpr (by omega)
  · intro c₁ hc₁ c₂ hc₂ heq; dsimp only at heq
    have h1 := Finset.mem_range.mp hc₁; have h2 := Finset.mem_range.mp hc₂; omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ⟨a - 1 - j, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro c hc
    have hc' := Finset.mem_range.mp hc
    have h1 : a - (a - c - 1 + 1) = c := by omega
    have h2 : a - c - 1 + 1 = a - c := by omega
    rw [h1, h2]

/-- Suffix marginalization after the last required fault `b < T`: sums to `1`. -/
lemma sum_suffix_tailSurvival {f : ℕ → ℝ} (hf0 : f 0 = 0) {T b : ℕ} (hb : b < T) :
    ∑ S ∈ (Finset.Ioo b T).powerset,
      chainProdNat f ((insert b S).sort (· ≤ ·)) *
        tailSurvival f (T - 1 - (insert b S).max' (Finset.insert_nonempty b S)) = 1 := by
  have hpow : (Finset.Ioo b T).powerset =
      insert ∅ ((Finset.Ioo b T).biUnion fun c =>
        ((Finset.Ioo b c).powerset).image (insert c)) := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Ioo,
      Finset.mem_image]
    constructor
    · intro hS
      by_cases hne : S.Nonempty
      · right
        let c := S.max' hne
        have hcS : c ∈ S := Finset.max'_mem S hne
        have hcI := Finset.mem_Ioo.mp (hS hcS)
        refine ⟨c, hcI, S.erase c, ?_, Finset.insert_erase hcS⟩
        intro x hx
        have hxS := Finset.mem_of_mem_erase hx
        have hxc : x ≠ c := (Finset.mem_erase.mp hx).1
        have hxc' : x ≤ c := Finset.le_max' S x hxS
        exact Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp (hS hxS)).1, lt_of_le_of_ne hxc' hxc⟩
      · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
    · rintro (rfl | ⟨c, ⟨hbc, hcT⟩, S', hS', rfl⟩)
      · exact Finset.empty_subset _
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_Ioo.mpr ⟨hbc, hcT⟩
        · have hxI := Finset.mem_Ioo.mp (hS' hx')
          exact Finset.mem_Ioo.mpr ⟨hxI.1, lt_trans hxI.2 hcT⟩
  have hempty_not : (∅ : Finset ℕ) ∉ (Finset.Ioo b T).biUnion (fun c =>
      ((Finset.Ioo b c).powerset).image (insert c)) := by simp
  have hdisj : ((Finset.Ioo b T : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun c => ((Finset.Ioo b c).powerset).image (insert c)) := by
    intro c₁ _ c₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_powerset]
    rintro S ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, heq⟩
    have hmax1 : ∀ x ∈ insert c₁ S₁, x ≤ c₁ := fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun h => h ▸ le_rfl)
        (fun h => le_of_lt (Finset.mem_Ioo.mp (hS₁ h)).2)
    have hmax2 : ∀ x ∈ insert c₂ S₂, x ≤ c₂ := fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun h => h ▸ le_rfl)
        (fun h => le_of_lt (Finset.mem_Ioo.mp (hS₂ h)).2)
    exact hne (le_antisymm (hmax2 c₁ (heq.symm ▸ Finset.mem_insert_self c₁ S₁))
      (hmax1 c₂ (heq ▸ Finset.mem_insert_self c₂ S₂)))
  rw [hpow, Finset.sum_insert hempty_not, Finset.sum_biUnion hdisj]
  have h0 : chainProdNat f ((insert b (∅ : Finset ℕ)).sort (· ≤ ·)) *
      tailSurvival f (T - 1 - (insert b (∅ : Finset ℕ)).max' (Finset.insert_nonempty b ∅)) =
      tailSurvival f (T - 1 - b) := by
    simp [chainProdNat]
  rw [h0]
  have hinner : ∀ c ∈ Finset.Ioo b T,
      ∑ S ∈ ((Finset.Ioo b c).powerset).image (insert c),
        chainProdNat f ((insert b S).sort (· ≤ ·)) *
          tailSurvival f (T - 1 - (insert b S).max' (Finset.insert_nonempty b S)) =
      returnProb f (c - b) * tailSurvival f (T - 1 - c) := by
    intro c hc
    have hcI := Finset.mem_Ioo.mp hc
    rw [Finset.sum_image]
    · have hterm : ∀ S' ∈ (Finset.Ioo b c).powerset,
          chainProdNat f ((insert b (insert c S')).sort (· ≤ ·)) *
            tailSurvival f (T - 1 - (insert b (insert c S')).max' (Finset.insert_nonempty b _)) =
          chainProdNat f ((insert b (insert c S')).sort (· ≤ ·)) * tailSurvival f (T - 1 - c) := by
        intro S' hS'
        have hS'sub := Finset.mem_powerset.mp hS'
        have hmax : (insert b (insert c S')).max' (Finset.insert_nonempty b _) = c := by
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun x hx => ?_
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact le_of_lt hcI.1
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact le_rfl
              · exact le_of_lt (Finset.mem_Ioo.mp (hS'sub hx2)).2
          · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self c S'))
        rw [hmax]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
        sum_chainProdNat_Ioo f (c - b) b c rfl hcI.1]
    · intro S₁ hS₁ S₂ hS₂ heq
      have hc1 : c ∉ S₁ := fun h => lt_irrefl c (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hS₁ h)).2
      have hc2 : c ∉ S₂ := fun h => lt_irrefl c (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hS₂ h)).2
      have := congrArg (fun s => Finset.erase s c) heq
      simpa [Finset.erase_insert hc1, Finset.erase_insert hc2] using this
  rw [Finset.sum_congr rfl hinner]
  rw [← sum_tailSurvival_mul_returnProb hf0 (T - 1 - b), Finset.sum_range_succ']
  simp only [Nat.sub_zero, returnProb_zero, mul_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_bij (fun c _ => c - b - 1) ?_ ?_ ?_ ?_
  · intro c hc; dsimp only; have := Finset.mem_Ioo.mp hc; exact Finset.mem_range.mpr (by omega)
  · intro c₁ hc₁ c₂ hc₂ heq; dsimp only at heq
    have h1 := Finset.mem_Ioo.mp hc₁; have h2 := Finset.mem_Ioo.mp hc₂; omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ⟨b + j + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
  · intro c hc
    have hc' := Finset.mem_Ioo.mp hc
    have h1 : T - 1 - b - (c - b - 1 + 1) = T - 1 - c := by omega
    have h2 : c - b - 1 + 1 = c - b := by omega
    rw [h1, h2, mul_comm]

/-- Helper: non-dependent suffix weight `chainProdNat f (B.sort) * tailSurvival f (T - 1 - max B)`. -/
def suffixWeight (f : ℕ → ℝ) (T : ℕ) (B : Finset ℕ) : ℝ :=
  if hB : B.Nonempty then
    chainProdNat f (B.sort (· ≤ ·)) * tailSurvival f (T - 1 - B.max' hB)
  else 0

/-- Suffix-chain marginalization from `a = A.min'` through `T - 1`. -/
lemma sum_suffixWeight_filter {f : ℕ → ℝ} (hf0 : f 0 = 0) (T : ℕ) :
    ∀ k : ℕ, ∀ A : Finset ℕ, A.card = k → ∀ hA : A.Nonempty, A ⊆ Finset.range T →
      ∑ B ∈ (Finset.Ico (A.min' hA) T).powerset.filter (fun B => A ⊆ B),
        suffixWeight f T B = chainProdNat (returnProb f) (A.sort (· ≤ ·)) := by
  intro k
  induction k with
  | zero =>
    intro A hcard hA _
    exact absurd (Finset.card_eq_zero.mp hcard) hA.ne_empty
  | succ k ih =>
    intro A hcard hA hAT
    let a := A.min' hA
    have haA : a ∈ A := Finset.min'_mem A hA
    have haT : a < T := Finset.mem_range.mp (hAT haA)
    let A' := A.erase a
    have hA'_card : A'.card = k := by rw [Finset.card_erase_of_mem haA, hcard]; omega
    by_cases hA'_ne : A'.Nonempty
    · -- Inductive case `|A| ≥ 2`: peel off `a` and split at `b = A'.min'`.
      let b := A'.min' hA'_ne
      have hbA' : b ∈ A' := Finset.min'_mem A' hA'_ne
      have hbA : b ∈ A := Finset.mem_of_mem_erase hbA'
      have hab : a < b := lt_of_le_of_ne (Finset.min'_le A b hbA) (Finset.mem_erase.mp hbA').1.symm
      have hbT : b < T := Finset.mem_range.mp (hAT hbA)
      have hA'sub : A' ⊆ Finset.range T := Finset.Subset.trans (Finset.erase_subset _ _) hAT
      have hA_eq : A = insert a A' := (Finset.insert_erase haA).symm
      -- Bijection between `(Ioo a b).powerset ×ˢ ((Ico b T).powerset.filter (A' ⊆ ·))`
      -- and `(Ico a T).powerset.filter (A ⊆ ·)` via `(S, Bhi) ↦ insert a (S ∪ Bhi)`.
      have hbij :
          ∑ B ∈ (Finset.Ico a T).powerset.filter (fun B => A ⊆ B), suffixWeight f T B =
          ∑ p ∈ (Finset.Ioo a b).powerset ×ˢ
              ((Finset.Ico b T).powerset.filter (fun B => A' ⊆ B)),
            suffixWeight f T (insert a (p.1 ∪ p.2)) := by
        symm
        refine Finset.sum_bij (fun p _ => insert a (p.1 ∪ p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
        · rintro ⟨S, Bhi⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hS, hBhi⟩
          have hSsub := Finset.mem_powerset.mp hS
          rcases Finset.mem_filter.mp hBhi with ⟨hBhiP, hA'Bhi⟩
          have hBhisub := Finset.mem_powerset.mp hBhiP
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact Finset.mem_Ico.mpr ⟨le_rfl, haT⟩
            · rcases Finset.mem_union.mp hx1 with hxS | hxB
              · have h := Finset.mem_Ioo.mp (hSsub hxS)
                exact Finset.mem_Ico.mpr ⟨le_of_lt h.1, lt_trans h.2 hbT⟩
              · have h := Finset.mem_Ico.mp (hBhisub hxB)
                exact Finset.mem_Ico.mpr ⟨le_trans (le_of_lt hab) h.1, h.2⟩
          · rw [hA_eq]
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hA'Bhi hx'))
        · rintro ⟨S₁, B₁⟩ hp₁ ⟨S₂, B₂⟩ hp₂ heq
          dsimp only at heq
          rcases Finset.mem_product.mp hp₁ with ⟨hS₁, hB₁⟩
          rcases Finset.mem_product.mp hp₂ with ⟨hS₂, hB₂⟩
          have hS₁s := Finset.mem_powerset.mp hS₁
          have hS₂s := Finset.mem_powerset.mp hS₂
          have hB₁s := Finset.mem_powerset.mp (Finset.mem_filter.mp hB₁).1
          have hB₂s := Finset.mem_powerset.mp (Finset.mem_filter.mp hB₂).1
          ext x
          · constructor
            · intro hx
              have hxI := Finset.mem_Ioo.mp (hS₁s hx)
              have hmem : x ∈ insert a (S₂ ∪ B₂) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
              rcases Finset.mem_insert.mp hmem with rfl | hx1
              · exact absurd hxI.1 (lt_irrefl _)
              · rcases Finset.mem_union.mp hx1 with hx2 | hx2
                · exact hx2
                · exact absurd (Finset.mem_Ico.mp (hB₂s hx2)).1 (not_le_of_gt hxI.2)
            · intro hx
              have hxI := Finset.mem_Ioo.mp (hS₂s hx)
              have hmem : x ∈ insert a (S₁ ∪ B₁) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
              rcases Finset.mem_insert.mp hmem with rfl | hx1
              · exact absurd hxI.1 (lt_irrefl _)
              · rcases Finset.mem_union.mp hx1 with hx2 | hx2
                · exact hx2
                · exact absurd (Finset.mem_Ico.mp (hB₁s hx2)).1 (not_le_of_gt hxI.2)
          · constructor
            · intro hx
              have hxI := Finset.mem_Ico.mp (hB₁s hx)
              have hmem : x ∈ insert a (S₂ ∪ B₂) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
              rcases Finset.mem_insert.mp hmem with rfl | hx1
              · exact absurd hxI.1 (not_le_of_gt hab)
              · rcases Finset.mem_union.mp hx1 with hx2 | hx2
                · exact absurd (Finset.mem_Ioo.mp (hS₂s hx2)).2 (not_lt_of_ge hxI.1)
                · exact hx2
            · intro hx
              have hxI := Finset.mem_Ico.mp (hB₂s hx)
              have hmem : x ∈ insert a (S₁ ∪ B₁) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
              rcases Finset.mem_insert.mp hmem with rfl | hx1
              · exact absurd hxI.1 (not_le_of_gt hab)
              · rcases Finset.mem_union.mp hx1 with hx2 | hx2
                · exact absurd (Finset.mem_Ioo.mp (hS₁s hx2)).2 (not_lt_of_ge hxI.1)
                · exact hx2
        · intro B hB
          rcases Finset.mem_filter.mp hB with ⟨hBP, hAB⟩
          have hBsub := Finset.mem_powerset.mp hBP
          refine ⟨(B.filter (fun x => a < x ∧ x < b), B.filter (fun x => b ≤ x)), ?_, ?_⟩
          · refine Finset.mem_product.mpr ⟨?_, ?_⟩
            · rw [Finset.mem_powerset]
              intro x hx; exact Finset.mem_Ioo.mpr (Finset.mem_filter.mp hx).2
            · rw [Finset.mem_filter, Finset.mem_powerset]
              refine ⟨fun x hx => ?_, fun x hx => ?_⟩
              · have h := Finset.mem_filter.mp hx
                exact Finset.mem_Ico.mpr ⟨h.2, (Finset.mem_Ico.mp (hBsub h.1)).2⟩
              · exact Finset.mem_filter.mpr
                  ⟨hAB (Finset.mem_of_mem_erase hx), Finset.min'_le A' x hx⟩
          · ext x
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (rfl | ⟨hxB, _⟩ | ⟨hxB, _⟩)
              · exact hAB haA
              · exact hxB
              · exact hxB
            · intro hxB
              have hxge := (Finset.mem_Ico.mp (hBsub hxB)).1
              by_cases hxa : x = a
              · left; exact hxa
              · by_cases hxb : x < b
                · right; left; exact ⟨hxB, lt_of_le_of_ne hxge (Ne.symm hxa), hxb⟩
                · right; right; exact ⟨hxB, le_of_not_gt hxb⟩
      rw [hbij, Finset.sum_product]
      -- Factor `suffixWeight f T (insert a (S ∪ Bhi))` at pivot `b`!
      have hfac : ∀ S ∈ (Finset.Ioo a b).powerset,
          ∀ Bhi ∈ (Finset.Ico b T).powerset.filter (fun B => A' ⊆ B),
            suffixWeight f T (insert a (S ∪ Bhi)) =
              chainProdNat f ((insert a (insert b S)).sort (· ≤ ·)) * suffixWeight f T Bhi := by
        intro S hS Bhi hBhi
        have hSsub := Finset.mem_powerset.mp hS
        rcases Finset.mem_filter.mp hBhi with ⟨hBhiP, hA'Bhi⟩
        have hBhisub := Finset.mem_powerset.mp hBhiP
        have hbBhi : b ∈ Bhi := hA'Bhi hbA'
        have hBhi_ne : Bhi.Nonempty := ⟨b, hbBhi⟩
        have hU : ∀ u ∈ insert a S, u < b := fun u hu =>
          (Finset.mem_insert.mp hu).elim (fun h => h ▸ hab) (fun h => (Finset.mem_Ioo.mp (hSsub h)).2)
        have hV : ∀ v ∈ Bhi.erase b, b < v := fun v hv =>
          lt_of_le_of_ne (Finset.mem_Ico.mp (hBhisub (Finset.mem_of_mem_erase hv))).1
            (Finset.mem_erase.mp hv).1.symm
        have hset : insert a (S ∪ Bhi) = insert a S ∪ insert b (Bhi.erase b) := by
          rw [Finset.insert_erase hbBhi]; ext x; simp
        have hmax : (insert a (S ∪ Bhi)).max' (Finset.insert_nonempty _ _) = Bhi.max' hBhi_ne := by
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun x hx => ?_
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact le_trans (le_of_lt hab) (Finset.le_max' Bhi b hbBhi)
            · rcases Finset.mem_union.mp hx1 with hxS | hxB
              · exact le_trans (le_of_lt (Finset.mem_Ioo.mp (hSsub hxS)).2) (Finset.le_max' Bhi b hbBhi)
              · exact Finset.le_max' Bhi x hxB
          · exact Finset.max'_le _ _ _ fun x hx =>
              Finset.le_max' _ x (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
        unfold suffixWeight
        rw [dif_pos (Finset.insert_nonempty _ _), dif_pos hBhi_ne, hmax, hset,
          chainProdNat_split_at_pivot f hU hV, Finset.insert_erase hbBhi, Finset.insert_comm b a S,
          mul_assoc]
      have hinner_sum : ∀ S ∈ (Finset.Ioo a b).powerset,
          ∑ Bhi ∈ (Finset.Ico b T).powerset.filter (fun B => A' ⊆ B),
            suffixWeight f T (insert a (S ∪ Bhi)) =
          chainProdNat f ((insert a (insert b S)).sort (· ≤ ·)) *
            chainProdNat (returnProb f) (A'.sort (· ≤ ·)) := by
        intro S hS
        rw [Finset.sum_congr rfl (hfac S hS), ← Finset.mul_sum, ih A' hA'_card hA'_ne hA'sub]
      rw [Finset.sum_congr rfl hinner_sum, ← Finset.sum_mul,
        sum_chainProdNat_Ioo f (b - a) a b rfl hab]
      -- Show `returnProb f (b - a) * chainProdNat (returnProb f) (A'.sort) = chainProdNat (returnProb f) (A.sort)`!
      have hA_split : A = {a} ∪ insert b (A'.erase b) := by
        rw [Finset.insert_erase hbA', hA_eq]; ext x; simp
      have hU_A : ∀ u ∈ ({a} : Finset ℕ), u < b := fun u hu =>
        (Finset.mem_singleton.mp hu) ▸ hab
      have hV_A : ∀ v ∈ A'.erase b, b < v := fun v hv =>
        lt_of_le_of_ne (Finset.min'_le A' v (Finset.mem_of_mem_erase hv))
          (Finset.mem_erase.mp hv).1.symm
      rw [hA_split, chainProdNat_split_at_pivot (returnProb f) hU_A hV_A,
        Finset.insert_erase hbA']
      have hpair : insert b ({a} : Finset ℕ) = {a, b} := by ext x; simp [or_comm]
      rw [hpair, chainProdNat_sort_pair (returnProb f) hab]
    · -- Base case `|A| = 1`: `A = {a}`, reduces directly to `sum_suffix_tailSurvival`!
      have hA_empty : A' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA'_ne
      have hA_sing : A = {a} := by
        have h := (Finset.insert_erase haA).symm
        change A = insert a A' at h
        rw [hA_empty] at h; simpa using h
      have hbij :
          ∑ B ∈ (Finset.Ico a T).powerset.filter (fun B => A ⊆ B), suffixWeight f T B =
          ∑ S ∈ (Finset.Ioo a T).powerset,
            chainProdNat f ((insert a S).sort (· ≤ ·)) *
              tailSurvival f (T - 1 - (insert a S).max' (Finset.insert_nonempty a S)) := by
        symm
        refine Finset.sum_bij (fun S _ => insert a S) ?_ ?_ ?_ ?_
        · intro S hS
          have hSsub := Finset.mem_powerset.mp hS
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun x hx => ?_, ?_⟩
          · rcases Finset.mem_insert.mp hx with rfl | hxS
            · exact Finset.mem_Ico.mpr ⟨le_rfl, haT⟩
            · have h := Finset.mem_Ioo.mp (hSsub hxS)
              exact Finset.mem_Ico.mpr ⟨le_of_lt h.1, h.2⟩
          · rw [hA_sing]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a S)
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha1 : a ∉ S₁ := fun h => lt_irrefl a (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hS₁ h)).1
          have ha2 : a ∉ S₂ := fun h => lt_irrefl a (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hS₂ h)).1
          have := congrArg (fun s => Finset.erase s a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
        · intro B hB
          rcases Finset.mem_filter.mp hB with ⟨hBP, hAB⟩
          have hBsub := Finset.mem_powerset.mp hBP
          have haB : a ∈ B := hAB haA
          refine ⟨B.erase a, ?_, Finset.insert_erase haB⟩
          rw [Finset.mem_powerset]
          intro x hx
          have h := Finset.mem_Ico.mp (hBsub (Finset.mem_of_mem_erase hx))
          exact Finset.mem_Ioo.mpr ⟨lt_of_le_of_ne h.1 (Finset.mem_erase.mp hx).1.symm, h.2⟩
        · intro S _
          unfold suffixWeight; rw [dif_pos (Finset.insert_nonempty a S)]
      rw [hbij, sum_suffix_tailSurvival hf0 haT, hA_sing]
      simp [chainProdNat]

/-- Exact stationary renewal PMF on fault-support subsets `B ⊆ Finset.range T`. -/
noncomputable def exactRenewalSetPMF (L : WaitingTimeLaw) (T : ℕ) (B : Finset ℕ) : ℝ :=
  if hB : B.Nonempty then
    L.rate * tailSurvival L.pmf (B.min' hB) *
      chainProdNat L.pmf (B.sort (· ≤ ·)) *
      tailSurvival L.pmf (T - 1 - B.max' hB)
  else
    1 - L.rate * ∑ a ∈ Finset.range T, tailSurvival L.pmf a

lemma exactRenewalSetPMF_nonneg (L : WaitingTimeLaw) (T : ℕ) (B : Finset ℕ) :
    0 ≤ exactRenewalSetPMF L T B := by
  unfold exactRenewalSetPMF
  split_ifs with hB
  · exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt L.rate_pos) (tailSurvival_nonneg L _))
      (chainProdNat_nonneg L.pmf_nonneg _)) (tailSurvival_nonneg L _)
  · have hle := sum_tailSurvival_le_mean L T
    have hmul : L.rate * ∑ a ∈ Finset.range T, tailSurvival L.pmf a ≤ L.rate * L.mean :=
      mul_le_mul_of_nonneg_left hle (le_of_lt L.rate_pos)
    have h1 : L.rate * L.mean = 1 := by
      unfold WaitingTimeLaw.rate
      exact one_div_mul_cancel (ne_of_gt L.mean_pos)
    linarith

lemma sum_exactRenewalSetPMF_filter_nonempty (L : WaitingTimeLaw) (T : ℕ)
    {A : Finset ℕ} (hA : A.Nonempty) (hAT : A ⊆ Finset.range T) :
    ∑ B ∈ (Finset.range T).powerset.filter (fun B => A ⊆ B), exactRenewalSetPMF L T B =
      L.rate * chainProdNat (returnProb L.pmf) (A.sort (· ≤ ·)) := by
  let a := A.min' hA
  have haA : a ∈ A := Finset.min'_mem A hA
  have haT : a < T := Finset.mem_range.mp (hAT haA)
  -- Bijection `(S_pre, B_hi) ↦ S_pre ∪ B_hi` from `(range a).powerset ×ˢ ((Ico a T).powerset.filter (A ⊆ ·))`.
  have hbij :
      ∑ B ∈ (Finset.range T).powerset.filter (fun B => A ⊆ B), exactRenewalSetPMF L T B =
      ∑ p ∈ (Finset.range a).powerset ×ˢ
          ((Finset.Ico a T).powerset.filter (fun B => A ⊆ B)),
        exactRenewalSetPMF L T (p.1 ∪ p.2) := by
    symm
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨Spre, Bhi⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hS, hB⟩
      have hSs := Finset.mem_powerset.mp hS
      rcases Finset.mem_filter.mp hB with ⟨hBP, hAB⟩
      have hBs := Finset.mem_powerset.mp hBP
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x hx => ?_, Finset.Subset.trans hAB Finset.subset_union_right⟩
      rcases Finset.mem_union.mp hx with hxS | hxB
      · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hSs hxS)) haT)
      · exact Finset.mem_range.mpr (Finset.mem_Ico.mp (hBs hxB)).2
    · rintro ⟨S₁, B₁⟩ hp₁ ⟨S₂, B₂⟩ hp₂ heq
      dsimp only at heq
      rcases Finset.mem_product.mp hp₁ with ⟨hS₁, hB₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hS₂, hB₂⟩
      have hS₁s := Finset.mem_powerset.mp hS₁
      have hS₂s := Finset.mem_powerset.mp hS₂
      have hB₁s := Finset.mem_powerset.mp (Finset.mem_filter.mp hB₁).1
      have hB₂s := Finset.mem_powerset.mp (Finset.mem_filter.mp hB₂).1
      ext x
      · constructor
        · intro hx
          have hxa := Finset.mem_range.mp (hS₁s hx)
          rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_left _ hx) with h | h
          · exact h
          · exact absurd (Finset.mem_Ico.mp (hB₂s h)).1 (not_le_of_gt hxa)
        · intro hx
          have hxa := Finset.mem_range.mp (hS₂s hx)
          rcases Finset.mem_union.mp (heq.symm ▸ Finset.mem_union_left _ hx) with h | h
          · exact h
          · exact absurd (Finset.mem_Ico.mp (hB₁s h)).1 (not_le_of_gt hxa)
      · constructor
        · intro hx
          have hxa := (Finset.mem_Ico.mp (hB₁s hx)).1
          rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_right _ hx) with h | h
          · exact absurd (Finset.mem_range.mp (hS₂s h)) (not_lt_of_ge hxa)
          · exact h
        · intro hx
          have hxa := (Finset.mem_Ico.mp (hB₂s hx)).1
          rcases Finset.mem_union.mp (heq.symm ▸ Finset.mem_union_right _ hx) with h | h
          · exact absurd (Finset.mem_range.mp (hS₁s h)) (not_lt_of_ge hxa)
          · exact h
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBP, hAB⟩
      have hBs := Finset.mem_powerset.mp hBP
      refine ⟨(B.filter (· < a), B.filter (a ≤ ·)), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · rw [Finset.mem_powerset]; intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        · rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · have h := Finset.mem_filter.mp hx
            exact Finset.mem_Ico.mpr ⟨h.2, Finset.mem_range.mp (hBs h.1)⟩
          · exact Finset.mem_filter.mpr ⟨hAB hx, Finset.min'_le A x hx⟩
      · ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hxB
          by_cases hxa : x < a
          · left; exact ⟨hxB, hxa⟩
          · right; exact ⟨hxB, le_of_not_gt hxa⟩
  rw [hbij, Finset.sum_product]
  have hfac : ∀ Spre ∈ (Finset.range a).powerset,
      ∀ Bhi ∈ (Finset.Ico a T).powerset.filter (fun B => A ⊆ B),
        exactRenewalSetPMF L T (Spre ∪ Bhi) =
          L.rate *
            (tailSurvival L.pmf ((insert a Spre).min' (Finset.insert_nonempty a Spre)) *
              chainProdNat L.pmf ((insert a Spre).sort (· ≤ ·))) *
            suffixWeight L.pmf T Bhi := by
    intro Spre hS Bhi hB
    have hSs := Finset.mem_powerset.mp hS
    rcases Finset.mem_filter.mp hB with ⟨hBP, hAB⟩
    have hBs := Finset.mem_powerset.mp hBP
    have haB : a ∈ Bhi := hAB haA
    have hBne : Bhi.Nonempty := ⟨a, haB⟩
    have hUne : (Spre ∪ Bhi).Nonempty := ⟨a, Finset.mem_union_right _ haB⟩
    have hU : ∀ u ∈ Spre, u < a := fun u hu => Finset.mem_range.mp (hSs hu)
    have hV : ∀ v ∈ Bhi.erase a, a < v := fun v hv =>
      lt_of_le_of_ne (Finset.mem_Ico.mp (hBs (Finset.mem_of_mem_erase hv))).1
        (Finset.mem_erase.mp hv).1.symm
    have hmin : (Spre ∪ Bhi).min' hUne = (insert a Spre).min' (Finset.insert_nonempty a Spre) := by
      apply le_antisymm
      · refine Finset.le_min' _ _ _ fun x hx => ?_
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Finset.min'_le _ a (Finset.mem_union_right _ haB)
        · exact Finset.min'_le _ x (Finset.mem_union_left _ hxS)
      · refine Finset.le_min' _ _ _ fun x hx => ?_
        rcases Finset.mem_union.mp hx with hxS | hxB
        · exact Finset.min'_le _ x (Finset.mem_insert_of_mem hxS)
        · exact le_trans (Finset.min'_le _ a (Finset.mem_insert_self a Spre))
            (Finset.mem_Ico.mp (hBs hxB)).1
    have hmax : (Spre ∪ Bhi).max' hUne = Bhi.max' hBne := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun x hx => ?_
        rcases Finset.mem_union.mp hx with hxS | hxB
        · exact le_trans (le_of_lt (hU x hxS)) (Finset.le_max' Bhi a haB)
        · exact Finset.le_max' Bhi x hxB
      · refine Finset.max'_le _ _ _ fun x hx =>
          Finset.le_max' _ x (Finset.mem_union_right _ hx)
    have hset : Spre ∪ Bhi = Spre ∪ insert a (Bhi.erase a) := by rw [Finset.insert_erase haB]
    unfold exactRenewalSetPMF suffixWeight
    rw [dif_pos hUne, dif_pos hBne, hmin, hmax, hset,
      chainProdNat_split_at_pivot L.pmf hU hV, Finset.insert_erase haB]
    ring
  have hinner : ∀ Spre ∈ (Finset.range a).powerset,
      ∑ Bhi ∈ (Finset.Ico a T).powerset.filter (fun B => A ⊆ B),
        exactRenewalSetPMF L T (Spre ∪ Bhi) =
      L.rate *
        (tailSurvival L.pmf ((insert a Spre).min' (Finset.insert_nonempty a Spre)) *
          chainProdNat L.pmf ((insert a Spre).sort (· ≤ ·))) *
        chainProdNat (returnProb L.pmf) (A.sort (· ≤ ·)) := by
    intro Spre hS
    rw [Finset.sum_congr rfl (hfac Spre hS), ← Finset.mul_sum,
      sum_suffixWeight_filter L.pmf_zero T A.card A rfl hA hAT]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_prefix_tailSurvival L.pmf_zero a, mul_one]

lemma sum_exactRenewalSetPMF_all (L : WaitingTimeLaw) (T : ℕ) :
    ∑ B ∈ (Finset.range T).powerset, exactRenewalSetPMF L T B = 1 := by
  -- Partition `(range T).powerset` into `∅` and `{B : B.min' = a}` for `a ∈ range T`.
  have hpow : (Finset.range T).powerset =
      insert ∅ ((Finset.range T).biUnion fun a =>
        ((Finset.Ioo a T).powerset).image (insert a)) := by
    ext B
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image]
    constructor
    · intro hB
      by_cases hne : B.Nonempty
      · right
        let a := B.min' hne
        have haB : a ∈ B := Finset.min'_mem B hne
        have haT : a < T := Finset.mem_range.mp (hB haB)
        refine ⟨a, haT, B.erase a, ?_, Finset.insert_erase haB⟩
        intro x hx
        have hxB := Finset.mem_of_mem_erase hx
        exact Finset.mem_Ioo.mpr
          ⟨lt_of_le_of_ne (Finset.min'_le B x hxB) (Finset.mem_erase.mp hx).1.symm,
           Finset.mem_range.mp (hB hxB)⟩
      · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
    · rintro (rfl | ⟨a, haT, S, hS, rfl⟩)
      · exact Finset.empty_subset _
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Finset.mem_range.mpr haT
        · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hS hxS)).2
  have hempty_not : (∅ : Finset ℕ) ∉ (Finset.range T).biUnion (fun a =>
      ((Finset.Ioo a T).powerset).image (insert a)) := by simp
  have hdisj : ((Finset.range T : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun a => ((Finset.Ioo a T).powerset).image (insert a)) := by
    intro a₁ _ a₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_powerset]
    rintro B ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, heq⟩
    have h1 : ∀ x ∈ insert a₁ S₁, a₁ ≤ x := fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun h => h ▸ le_rfl)
        (fun h => le_of_lt (Finset.mem_Ioo.mp (hS₁ h)).1)
    have h2 : ∀ x ∈ insert a₂ S₂, a₂ ≤ x := fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun h => h ▸ le_rfl)
        (fun h => le_of_lt (Finset.mem_Ioo.mp (hS₂ h)).1)
    exact hne (le_antisymm (h1 a₂ (heq ▸ Finset.mem_insert_self a₂ S₂))
      (h2 a₁ (heq.symm ▸ Finset.mem_insert_self a₁ S₁)))
  rw [hpow, Finset.sum_insert hempty_not, Finset.sum_biUnion hdisj]
  have hinner : ∀ a ∈ Finset.range T,
      ∑ B ∈ ((Finset.Ioo a T).powerset).image (insert a), exactRenewalSetPMF L T B =
        L.rate * tailSurvival L.pmf a := by
    intro a ha
    have haT : a < T := Finset.mem_range.mp ha
    rw [Finset.sum_image]
    · have hterm : ∀ S ∈ (Finset.Ioo a T).powerset,
          exactRenewalSetPMF L T (insert a S) =
            (L.rate * tailSurvival L.pmf a) *
              (chainProdNat L.pmf ((insert a S).sort (· ≤ ·)) *
                tailSurvival L.pmf (T - 1 - (insert a S).max' (Finset.insert_nonempty a S))) := by
        intro S hS
        have hSs := Finset.mem_powerset.mp hS
        have hmin : (insert a S).min' (Finset.insert_nonempty a S) = a := by
          apply le_antisymm
          · exact Finset.min'_le _ a (Finset.mem_insert_self a S)
          · refine Finset.le_min' _ _ _ fun x hx =>
              (Finset.mem_insert.mp hx).elim (fun h => h ▸ le_rfl)
                (fun h => le_of_lt (Finset.mem_Ioo.mp (hSs h)).1)
        unfold exactRenewalSetPMF
        rw [dif_pos (Finset.insert_nonempty a S), hmin]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_suffix_tailSurvival L.pmf_zero haT, mul_one]
    · intro S₁ hS₁ S₂ hS₂ heq
      have ha1 : a ∉ S₁ := fun h => lt_irrefl a (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hS₁ h)).1
      have ha2 : a ∉ S₂ := fun h => lt_irrefl a (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hS₂ h)).1
      have := congrArg (fun s => Finset.erase s a) heq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  unfold exactRenewalSetPMF
  rw [dif_neg Finset.not_nonempty_empty]
  ring

/-- Möbius inversion uniqueness: any word weight `q : (Fin T → Bool) → ℝ` whose upper-set
cylinder sums equal `subsetProb p r A` for all `A : Finset (Fin T)` agrees identically with
`wordProb p r`. -/
lemma wordProb_eq_of_sum_filter_subset {T : ℕ} (p : ℝ) (r : ℕ → ℝ)
    {q : (Fin T → Bool) → ℝ}
    (hsum : ∀ A : Finset (Fin T),
      ∑ z ∈ Finset.univ.filter (fun z => A ⊆ wordSupport z), q z = subsetProb p r A)
    (z : Fin T → Bool) :
    wordProb p r z = q z := by
  unfold wordProb mobiusWord
  simp_rw [← hsum]
  have h1 : ∑ J ∈ (Finset.univ \ wordSupport z).powerset,
      (-1 : ℝ) ^ J.card *
        ∑ z' ∈ Finset.univ.filter (fun z' => wordSupport z ∪ J ⊆ wordSupport z'), q z' =
      ∑ J ∈ (Finset.univ \ wordSupport z).powerset,
        ∑ z' : Fin T → Bool,
          if wordSupport z ∪ J ⊆ wordSupport z' then (-1 : ℝ) ^ J.card * q z' else 0 := by
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z' _ => ?_
    split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  rw [Finset.sum_eq_single z]
  · have hfilt : ∑ J ∈ (Finset.univ \ wordSupport z).powerset,
        (if wordSupport z ∪ J ⊆ wordSupport z then (-1 : ℝ) ^ J.card * q z else 0) =
        ∑ J ∈ ({∅} : Finset (Finset (Fin T))), (-1 : ℝ) ^ J.card * q z := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hJsub, hU⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        have h1 : t ∉ wordSupport z := (Finset.mem_sdiff.mp (hJsub ht)).2
        have h2 : t ∈ wordSupport z := hU (Finset.mem_union_right _ ht)
        exact h1 h2
      · rintro rfl
        exact ⟨Finset.empty_subset _, by simp⟩
    rw [hfilt, Finset.sum_singleton]
    simp
  · intro z' _ hne
    rw [← Finset.sum_filter]
    by_cases hsub : wordSupport z ⊆ wordSupport z'
    · have hset : ((Finset.univ \ wordSupport z).powerset).filter
          (fun J => wordSupport z ∪ J ⊆ wordSupport z') =
          (wordSupport z' \ wordSupport z).powerset := by
        ext J
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hJ1, hJ2⟩ t ht
          exact Finset.mem_sdiff.mpr ⟨hJ2 (Finset.mem_union_right _ ht),
            (Finset.mem_sdiff.mp (hJ1 ht)).2⟩
        · intro hJ
          refine ⟨fun t ht => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (hJ ht)).2⟩,
            Finset.union_subset hsub fun t ht => (Finset.mem_sdiff.mp (hJ ht)).1⟩
      rw [hset, ← Finset.sum_mul]
      have hne_sdiff : (wordSupport z' \ wordSupport z).Nonempty := by
        by_contra hempty
        have heq : wordSupport z' = wordSupport z := by
          have hsub' : wordSupport z' ⊆ wordSupport z :=
            Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hempty)
          exact Finset.Subset.antisymm hsub' hsub
        apply hne
        funext t
        have := congrArg (fun S => t ∈ S) heq
        simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases hz' : z' t <;> cases hz : z t <;> simp_all
      have hcard_pos : 0 < (wordSupport z' \ wordSupport z).card := Finset.card_pos.mpr hne_sdiff
      have hzero : ∑ J ∈ (wordSupport z' \ wordSupport z).powerset, (-1 : ℝ) ^ J.card = 0 := by
        have hbin := Finset.sum_powerset_apply_card (x := wordSupport z' \ wordSupport z)
          (fun k => (-1 : ℝ) ^ k)
        have hadd := add_pow (-1 : ℝ) 1 (wordSupport z' \ wordSupport z).card
        simp only [one_pow, mul_one, neg_add_cancel, zero_pow (Nat.ne_of_gt hcard_pos)] at hadd
        rw [hbin]
        have hrew : ∑ x ∈ Finset.range ((wordSupport z' \ wordSupport z).card + 1),
            ((wordSupport z' \ wordSupport z).card.choose x : ℝ) * (-1 : ℝ) ^ x =
            ∑ x ∈ Finset.range ((wordSupport z' \ wordSupport z).card + 1),
              (-1 : ℝ) ^ x * ((wordSupport z' \ wordSupport z).card.choose x : ℝ) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        simp only [nsmul_eq_mul] at hrew ⊢
        rw [hrew, ← hadd]
      rw [hzero, zero_mul]
    · have hempty : ((Finset.univ \ wordSupport z).powerset).filter
          (fun J => wordSupport z ∪ J ⊆ wordSupport z') = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro J hJ
        exact hsub (Finset.Subset.trans Finset.subset_union_left (Finset.mem_filter.mp hJ).2)
      rw [hempty, Finset.sum_empty]
  · intro h; exact absurd (Finset.mem_univ z) h

/-- **Exact finite-horizon word probability positivity for arbitrary stationary renewal laws**:
for every `WaitingTimeLaw` `L`, horizon `T : ℕ`, and binary fault word `z : Fin T → Bool`,
the inclusion–exclusion probability `wordProb L.rate (returnProb L.pmf) z` equals the explicit
nonnegative renewal waiting-time mass `exactRenewalSetPMF L T ((wordSupport z).image Fin.val)`. -/
theorem wordProb_eq_exactRenewalSetPMF {T : ℕ} (L : WaitingTimeLaw) (z : Fin T → Bool) :
    wordProb L.rate (returnProb L.pmf) z =
      exactRenewalSetPMF L T ((wordSupport z).image Fin.val) := by
  refine wordProb_eq_of_sum_filter_subset L.rate (returnProb L.pmf)
    (q := fun z' => exactRenewalSetPMF L T ((wordSupport z').image Fin.val)) (fun A => ?_) z
  -- Biject `Finset.univ.filter (A ⊆ wordSupport ·)` with `(Finset.range T).powerset.filter (A.image Fin.val ⊆ ·)`.
  have hbij :
      ∑ z' ∈ Finset.univ.filter (fun z' : Fin T → Bool => A ⊆ wordSupport z'),
        exactRenewalSetPMF L T ((wordSupport z').image Fin.val) =
      ∑ B ∈ (Finset.range T).powerset.filter (fun B => A.image Fin.val ⊆ B),
        exactRenewalSetPMF L T B := by
    refine Finset.sum_bij (fun z' _ => (wordSupport z').image Fin.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z' hz'
      have hAz' := (Finset.mem_filter.mp hz').2
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x hx => ?_, Finset.image_subset_image hAz'⟩
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact Finset.mem_range.mpr t.isLt
    · intro z₁ _ z₂ _ heq
      dsimp only at heq
      funext t
      have hmem : t.val ∈ (wordSupport z₁).image Fin.val ↔ t.val ∈ (wordSupport z₂).image Fin.val := by
        rw [heq]
      simp only [Finset.mem_image, Fin.val_inj, exists_eq_right, wordSupport,
        Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : z₁ t <;> cases h2 : z₂ t <;> simp_all
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBP, hAB⟩
      have hBs := Finset.mem_powerset.mp hBP
      let z' : Fin T → Bool := fun t => decide (t.val ∈ B)
      have hsupp : (wordSupport z').image Fin.val = B := by
        ext x
        simp only [Finset.mem_image, wordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
          z', decide_eq_true_eq]
        constructor
        · rintro ⟨t, htB, rfl⟩; exact htB
        · intro hxB; exact ⟨⟨x, Finset.mem_range.mp (hBs hxB)⟩, hxB, rfl⟩
      refine ⟨z', ?_, hsupp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun t htA => ?_⟩
      simp only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and, z', decide_eq_true_eq]
      exact hAB (Finset.mem_image_of_mem Fin.val htA)
  rw [hbij]
  by_cases hA : A = ∅
  · subst hA
    simp only [Finset.image_empty, Finset.empty_subset, Finset.filter_true, subsetProb_empty]
    exact sum_exactRenewalSetPMF_all L T
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    have hAne' : (A.image Fin.val).Nonempty := hAne.image Fin.val
    have hAT' : A.image Fin.val ⊆ Finset.range T := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact Finset.mem_range.mpr t.isLt
    rw [sum_exactRenewalSetPMF_filter_nonempty L T hAne' hAT']
    unfold subsetProb
    rw [if_neg hA]
    congr 1
    have hsort : (A.image Fin.val).sort (· ≤ ·) = (A.sort (· ≤ ·)).map Fin.val := by
      have hnd : ((A.sort (· ≤ ·)).map Fin.val).Nodup :=
        (A.sort_nodup _).map Fin.val_injective
      have hpw : ((A.sort (· ≤ ·)).map Fin.val).Pairwise (· ≤ ·) :=
        List.pairwise_map.mpr (A.pairwise_sort _)
      have hperm : ((A.image Fin.val).sort (· ≤ ·)).Perm ((A.sort (· ≤ ·)).map Fin.val) := by
        rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd]
        intro x
        simp [Finset.mem_sort, List.mem_map]
      exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _) hpw
    rw [hsort, chainProdNat_map_val]

theorem wordProb_nonneg_of_waitingTimeLaw {T : ℕ} (L : WaitingTimeLaw) (z : Fin T → Bool) :
    0 ≤ wordProb L.rate (returnProb L.pmf) z := by
  rw [wordProb_eq_exactRenewalSetPMF]
  exact exactRenewalSetPMF_nonneg L T _

/-- Reconstructed single-site `T`-round word probability via inclusion–exclusion
(Eq. (S28), `eq:supp_inclusion_exclusion`, SI Section B.1). -/
def paramWordProb {T : ℕ} (θ : CertParam T) (z : Fin T → Bool) : ℝ :=
  wordProb θ.p θ.ret z

/-- Any stationary `WaitingTimeLaw` with `L.rate ≤ 1/2` and readout rates `qL, qR ∈ [0, 1/2]`
defines a parameter tuple in `paramBox T` with all reconstructed word probabilities nonnegative. -/
theorem mkCertParam_of_waitingTimeLaw_valid {T : ℕ} (L : WaitingTimeLaw)
    (hL_rate : L.rate ≤ 1 / 2) {qL qR : ℝ}
    (hqL0 : 0 ≤ qL) (hqL1 : qL ≤ 1 / 2) (hqR0 : 0 ≤ qR) (hqR1 : qR ≤ 1 / 2) :
    let θ := mkCertParam T L.rate (returnProb L.pmf) qL qR
    θ ∈ paramBox T ∧ ∀ z : Fin T → Bool, 0 ≤ paramWordProb θ z := by
  dsimp only
  constructor
  · refine ⟨⟨le_of_lt L.rate_pos, hL_rate⟩, ?_, ⟨hqL0, hqL1⟩, ⟨hqR0, hqR1⟩⟩
    intro i _
    exact ⟨returnProb_nonneg L.pmf_nonneg _, returnProb_le_one L _⟩
  · intro z
    unfold paramWordProb
    have hcongr : wordProb L.rate (mkCertParam T L.rate (returnProb L.pmf) qL qR).ret z =
        wordProb L.rate (returnProb L.pmf) z := by
      refine wordProb_congr_lags L.rate (fun k hk1 hkT => ?_) z
      exact mkCertParam_ret L.rate (returnProb L.pmf) qL qR hk1 hkT
    change 0 ≤ wordProb L.rate (mkCertParam T L.rate (returnProb L.pmf) qL qR).ret z
    rw [hcongr]
    exact wordProb_nonneg_of_waitingTimeLaw L z

/-! ### 2. Continuity and compactness of the feasible set -/

lemma continuous_certParam_p (T : ℕ) : Continuous (CertParam.p (T := T)) :=
  continuous_fst

lemma continuous_certParam_rVec (T : ℕ) : Continuous (CertParam.rVec (T := T)) :=
  continuous_fst.comp continuous_snd

lemma continuous_certParam_qL (T : ℕ) : Continuous (CertParam.qL (T := T)) :=
  continuous_fst.comp (continuous_snd.comp continuous_snd)

lemma continuous_certParam_qR (T : ℕ) : Continuous (CertParam.qR (T := T)) :=
  continuous_snd.comp (continuous_snd.comp continuous_snd)

lemma continuous_certParam_ret (T : ℕ) (k : ℕ) :
    Continuous (fun θ : CertParam T => θ.ret k) := by
  unfold CertParam.ret
  split_ifs with hk
  · exact (continuous_apply ⟨k - 1, by omega⟩).comp (continuous_certParam_rVec T)
  · exact continuous_const

lemma continuous_forwardMoments (T : ℕ) (j : Fin (T + 2)) :
    Continuous (fun θ : CertParam T => forwardMoments T θ j) := by
  have hp : Continuous (fun θ : CertParam T => θ.p) := continuous_certParam_p T
  have hqL : Continuous (fun θ : CertParam T => θ.qL) := continuous_certParam_qL T
  have hqR : Continuous (fun θ : CertParam T => θ.qR) := continuous_certParam_qR T
  have hm : Continuous (fun θ : CertParam T => (1 - 2 * θ.p) ^ 2) :=
    (continuous_const.sub (continuous_const.mul hp)).pow 2
  have haL : Continuous (fun θ : CertParam T => (1 - 2 * θ.qL) ^ 2) :=
    (continuous_const.sub (continuous_const.mul hqL)).pow 2
  have haR : Continuous (fun θ : CertParam T => (1 - 2 * θ.qR) ^ 2) :=
    (continuous_const.sub (continuous_const.mul hqR)).pow 2
  unfold forwardMoments
  dsimp only
  split_ifs
  · exact hm.mul haL
  · exact hm.mul haR
  · exact (hm.mul haL).mul haR
  · refine ((hm.mul haL).mul haR).mul ?_
    exact (continuous_const.sub (continuous_const.mul hp)).add
      ((continuous_const.mul hp).mul (continuous_certParam_ret T (j.val - 2)))

lemma continuous_paramChainProd {T : ℕ} (l : List (Fin T)) :
    Continuous (fun θ : CertParam T => chainProd θ.ret l) := by
  match l with
  | [] => exact continuous_const
  | [_] => exact continuous_const
  | a :: b :: tl =>
    simpa only [chainProd] using
      (continuous_certParam_ret T (b.val - a.val)).mul (continuous_paramChainProd (b :: tl))

lemma continuous_paramSubsetProb {T : ℕ} (S : Finset (Fin T)) :
    Continuous (fun θ : CertParam T => subsetProb θ.p θ.ret S) := by
  unfold subsetProb
  split_ifs with hS
  · exact continuous_const
  · exact (continuous_certParam_p T).mul (continuous_paramChainProd _)

lemma continuous_paramWordProb {T : ℕ} (z : Fin T → Bool) :
    Continuous (fun θ : CertParam T => paramWordProb θ z) := by
  unfold paramWordProb wordProb
  refine continuous_finsetSum _ fun S _ => ?_
  exact continuous_const.mul (continuous_paramSubsetProb (wordSupport z ∪ S))

/-- The compact moment-and-nonnegativity feasible set `𝒞(μ̂, ε)` of Theorem S2 (SI Section B.4):
parameters `θ ∈ paramBox T` whose forward moments lie within `±ε` of `μ̂` and whose reconstructed
`T`-round single-site word probabilities are all nonnegative. -/
def feasibleSet (T : ℕ) (μHat : Fin (T + 2) → ℝ) (ε : ℝ) : Set (CertParam T) :=
  paramBox T ∩
    {θ | ∀ j : Fin (T + 2), |forwardMoments T θ j - μHat j| ≤ ε} ∩
    {θ | ∀ z : Fin T → Bool, 0 ≤ paramWordProb θ z}

theorem isCompact_feasibleSet (T : ℕ) (μHat : Fin (T + 2) → ℝ) (ε : ℝ) :
    IsCompact (feasibleSet T μHat ε) := by
  unfold feasibleSet
  have hclosed1 : IsClosed {θ : CertParam T | ∀ j : Fin (T + 2), |forwardMoments T θ j - μHat j| ≤ ε} := by
    have heq : {θ : CertParam T | ∀ j : Fin (T + 2), |forwardMoments T θ j - μHat j| ≤ ε} =
        ⋂ j : Fin (T + 2), {θ : CertParam T | |forwardMoments T θ j - μHat j| ≤ ε} := by
      ext θ; simp
    rw [heq]
    refine isClosed_iInter fun j => ?_
    exact isClosed_le ((continuous_forwardMoments T j).sub continuous_const).abs continuous_const
  have hclosed2 : IsClosed {θ : CertParam T | ∀ z : Fin T → Bool, 0 ≤ paramWordProb θ z} := by
    have heq : {θ : CertParam T | ∀ z : Fin T → Bool, 0 ≤ paramWordProb θ z} =
        ⋂ z : Fin T → Bool, {θ : CertParam T | 0 ≤ paramWordProb θ z} := by
      ext θ; simp
    rw [heq]
    refine isClosed_iInter fun z => ?_
    exact isClosed_le continuous_const (continuous_paramWordProb z)
  exact ((isCompact_paramBox T).inter_right hclosed1).inter_right hclosed2

/-- Certified lower bound `L_y = inf_{θ ∈ 𝒞} G_y(θ)`. -/
noncomputable def certLower {T : ℕ} (G : CertParam T → ℝ) (C : Set (CertParam T)) : ℝ :=
  sInf (G '' C)

/-- Certified upper bound `H_y = sup_{θ ∈ 𝒞} G_y(θ)`. -/
noncomputable def certUpper {T : ℕ} (G : CertParam T → ℝ) (C : Set (CertParam T)) : ℝ :=
  sSup (G '' C)

/-- On any nonempty compact feasible set `C`, a continuous margin function `G` attains its
exact minimum `certLower G C` and maximum `certUpper G C`. -/
theorem certBounds_attained {T : ℕ} {G : CertParam T → ℝ} {C : Set (CertParam T)}
    (hC_comp : IsCompact C) (hC_ne : C.Nonempty) (hG : Continuous G) :
    (∃ θmin ∈ C, G θmin = certLower G C ∧ ∀ θ ∈ C, certLower G C ≤ G θ) ∧
    (∃ θmax ∈ C, G θmax = certUpper G C ∧ ∀ θ ∈ C, G θ ≤ certUpper G C) := by
  rcases hC_comp.exists_isMinOn hC_ne hG.continuousOn with ⟨θmin, hmin_mem, hmin⟩
  rcases hC_comp.exists_isMaxOn hC_ne hG.continuousOn with ⟨θmax, hmax_mem, hmax⟩
  have hleast : IsLeast (G '' C) (G θmin) := by
    refine ⟨⟨θmin, hmin_mem, rfl⟩, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmin hθ
  have hgreat : IsGreatest (G '' C) (G θmax) := by
    refine ⟨⟨θmax, hmax_mem, rfl⟩, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmax hθ
  have hinf : certLower G C = G θmin := hleast.csInf_eq
  have hsup : certUpper G C = G θmax := hgreat.csSup_eq
  refine ⟨⟨θmin, hmin_mem, hinf.symm, fun θ hθ => hinf ▸ hmin hθ⟩,
    ⟨θmax, hmax_mem, hsup.symm, fun θ hθ => hsup ▸ hmax hθ⟩⟩

/-! ### 3. Theorem S2 (`thm:supp_interval`, SI Section B.4) -/

/-- **Theorem S2 (`thm:supp_interval`, SI Section B.4 — Finite-sample certified decision interval)**:
Given `N ≥ 1` independent calibration shots of the `J = T + 2` interior parity sign moments
`(M_L, M_R, C_0, …, C_{T-1})`, each bounded in `[-1, 1]` with true expectation
`forwardMoments T θ* j`, and significance level `α ∈ (0, 1]`, let
`ε_N = √(2 log (2(T + 2) / α) / N)` and `𝒞(ω) = feasibleSet T (μ̂(ω)) ε_N`.

With probability at least `1 - α` over the calibration sample:
1. `θ* ∈ 𝒞(ω)` (in particular `𝒞(ω)` is nonempty and compact);
2. simultaneously for every syndrome record `y : Y` and any continuous decision margin family
   `G y : CertParam T → ℝ`, the bounds `L_y = min_{θ ∈ 𝒞(ω)} G_y(θ)` and
   `H_y = max_{θ ∈ 𝒞(ω)} G_y(θ)` are attained on `𝒞(ω)` and satisfy `L_y ≤ G_y(θ*) ≤ H_y`;
3. consequently `L_y > 0 → G_y(θ*) > 0` (class 0 certified) and `H_y < 0 → G_y(θ*) < 0`
   (class 1 certified). -/
theorem finite_sample_certified_decision_interval
    {Ω Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T N : ℕ} (hN : 0 < N)
    {θStar : CertParam T}
    (hθStar_box : θStar ∈ paramBox T)
    (hθStar_prob : ∀ z : Fin T → Bool, 0 ≤ paramWordProb θStar z)
    {X : Fin (T + 2) → Fin N → Ω → ℝ}
    (hindep : ∀ j, iIndepFun (X j) μ)
    (hmeas : ∀ j i, Measurable (X j i))
    (hbdd : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ j i, μ[X j i] = forwardMoments T θStar j)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (G : Y → CertParam T → ℝ) (hG : ∀ y, Continuous (G y)) :
    let μHat : Ω → Fin (T + 2) → ℝ := fun ω j => (∑ i : Fin N, X j i ω) / (N : ℝ)
    let ε : ℝ := hoeffdingRadius (T + 2) N α
    let C : Ω → Set (CertParam T) := fun ω => feasibleSet T (μHat ω) ε
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - α ≤ μ.real E ∧
      ∀ ω ∈ E,
        θStar ∈ C ω ∧
        ∀ y : Y,
          (∃ θmin ∈ C ω, G y θmin = certLower (G y) (C ω)) ∧
          (∃ θmax ∈ C ω, G y θmax = certUpper (G y) (C ω)) ∧
          certLower (G y) (C ω) ≤ G y θStar ∧
          G y θStar ≤ certUpper (G y) (C ω) ∧
          (0 < certLower (G y) (C ω) → 0 < G y θStar) ∧
          (certUpper (G y) (C ω) < 0 → G y θStar < 0) := by
  dsimp only
  let μHat : Ω → Fin (T + 2) → ℝ := fun ω j => (∑ i : Fin N, X j i ω) / (N : ℝ)
  let ε : ℝ := hoeffdingRadius (T + 2) N α
  let C : Ω → Set (CertParam T) := fun ω => feasibleSet T (μHat ω) ε
  let E : Set Ω := {ω | ∀ j : Fin (T + 2), |μHat ω j - forwardMoments T θStar j| ≤ ε}
  have hE_meas : MeasurableSet E := by
    have hEq : E = ⋂ j : Fin (T + 2),
        {ω | |μHat ω j - forwardMoments T θStar j| ≤ ε} := by ext ω; simp [E]
    rw [hEq]
    refine MeasurableSet.iInter fun j => ?_
    have havg : Measurable (fun ω => |μHat ω j - forwardMoments T θStar j|) := by
      have hsum : Measurable (fun ω => ∑ i : Fin N, X j i ω) :=
        Finset.measurable_sum Finset.univ fun i _ => hmeas j i
      exact ((hsum.div_const (N : ℝ)).sub_const _).abs
    exact measurableSet_le havg measurable_const
  have hJ : 0 < T + 2 := by omega
  have hhoeff : 1 - α ≤ μ.real E :=
    hoeffding_simultaneous_moments hJ hN hindep hmeas hbdd hmean hα0 hα1
  refine ⟨E, hE_meas, hhoeff, fun ω hω => ?_⟩
  have hmem : θStar ∈ C ω := by
    refine ⟨⟨hθStar_box, ?_⟩, hθStar_prob⟩
    intro j
    rw [abs_sub_comm]
    exact hω j
  refine ⟨hmem, fun y => ?_⟩
  have hcomp : IsCompact (C ω) := isCompact_feasibleSet T (μHat ω) ε
  have hne : (C ω).Nonempty := ⟨θStar, hmem⟩
  rcases certBounds_attained hcomp hne (hG y) with
    ⟨⟨θmin, hmin_mem, hmin_eq, hmin_le⟩, ⟨θmax, hmax_mem, hmax_eq, hmax_ge⟩⟩
  have hL_le : certLower (G y) (C ω) ≤ G y θStar := hmin_le θStar hmem
  have hU_ge : G y θStar ≤ certUpper (G y) (C ω) := hmax_ge θStar hmem
  exact ⟨⟨θmin, hmin_mem, hmin_eq⟩, ⟨θmax, hmax_mem, hmax_eq⟩,
    hL_le, hU_ge, fun h => lt_of_lt_of_le h hL_le, fun h => lt_of_le_of_lt hU_ge h⟩

/-- End-to-end Theorem S2 wrapper directly for any stationary `WaitingTimeLaw` `L` (`L.rate ≤ 1/2`)
and readout flip rates `qL, qR ∈ [0, 1/2]`, with expectations stated directly via the microscopic
interior check-change moments `noisyMomentL`, `noisyMomentR`, `noisyCrossMoment`. -/
theorem finite_sample_certified_waitingTimeLaw
    {Ω Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T N : ℕ} (hT : 1 ≤ T) (hN : 0 < N)
    (L : WaitingTimeLaw) (hL_rate : L.rate ≤ 1 / 2)
    {qL qR : ℝ} (hqL0 : 0 ≤ qL) (hqL1 : qL ≤ 1 / 2) (hqR0 : 0 ≤ qR) (hqR1 : qR ≤ 1 / 2)
    {X : Fin (T + 2) → Fin N → Ω → ℝ}
    (hindep : ∀ j, iIndepFun (X j) μ)
    (hmeas : ∀ j i, Measurable (X j i))
    (hbdd : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmeanL : ∀ i, μ[X ⟨0, by omega⟩ i] =
      noisyMomentL L.rate (returnProb L.pmf) qL qR ⟨0, by omega⟩)
    (hmeanR : ∀ i, μ[X ⟨1, by omega⟩ i] =
      noisyMomentR L.rate (returnProb L.pmf) qL qR ⟨0, by omega⟩)
    (hmeanC0 : ∀ i, μ[X ⟨2, by omega⟩ i] =
      noisyCrossMoment L.rate (returnProb L.pmf) qL qR ⟨0, by omega⟩ ⟨0, by omega⟩)
    (hmeanCk : ∀ k : ℕ, 1 ≤ k → ∀ hkT : k < T, ∀ i,
      μ[X ⟨k + 2, by omega⟩ i] =
        noisyCrossMoment L.rate (returnProb L.pmf) qL qR ⟨0, by omega⟩ ⟨k, hkT⟩)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (G : Y → CertParam T → ℝ) (hG : ∀ y, Continuous (G y)) :
    let θStar := mkCertParam T L.rate (returnProb L.pmf) qL qR
    let μHat : Ω → Fin (T + 2) → ℝ := fun ω j => (∑ i : Fin N, X j i ω) / (N : ℝ)
    let ε : ℝ := hoeffdingRadius (T + 2) N α
    let C : Ω → Set (CertParam T) := fun ω => feasibleSet T (μHat ω) ε
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - α ≤ μ.real E ∧
      ∀ ω ∈ E,
        θStar ∈ C ω ∧
        ∀ y : Y,
          certLower (G y) (C ω) ≤ G y θStar ∧
          G y θStar ≤ certUpper (G y) (C ω) ∧
          (0 < certLower (G y) (C ω) → 0 < G y θStar) ∧
          (certUpper (G y) (C ω) < 0 → G y θStar < 0) := by
  dsimp only
  set θStar := mkCertParam T L.rate (returnProb L.pmf) qL qR
  have hval := mkCertParam_of_waitingTimeLaw_valid (T := T) L hL_rate hqL0 hqL1 hqR0 hqR1
  have hfm := forwardMoments_eq_noisyMoments hT θStar
  have hmean : ∀ j i, μ[X j i] = forwardMoments T θStar j := by
    intro j i
    by_cases h0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
      rw [hj, hmeanL i, hfm.1, noisyMomentL_eq, noisyMomentL_eq]
      rfl
    · by_cases h1 : j.val = 1
      · have hj : j = ⟨1, by omega⟩ := Fin.ext h1
        rw [hj, hmeanR i, hfm.2.1, noisyMomentR_eq, noisyMomentR_eq]
        rfl
      · by_cases h2 : j.val = 2
        · have hj : j = ⟨2, by omega⟩ := Fin.ext h2
          rw [hj, hmeanC0 i, hfm.2.2.1, noisyCrossMoment_factor, noisyCrossMoment_factor,
            idealCrossCheckMoment_eq_zero, idealCrossCheckMoment_eq_zero]
          rfl
        · set k := j.val - 2
          have hk1 : 1 ≤ k := by omega
          have hkT : k < T := by omega
          have hj : j = ⟨k + 2, by omega⟩ := Fin.ext (by change j.val = k + 2; omega)
          rw [hj, hmeanCk k hk1 hkT i, hfm.2.2.2 k hk1 hkT, noisyCrossMoment_factor,
            noisyCrossMoment_factor]
          have hlt : (⟨0, by omega⟩ : Fin T) < ⟨k, hkT⟩ := by change 0 < k; omega
          rw [idealCrossCheckMoment_eq_pos _ _ hlt, idealCrossCheckMoment_eq_pos _ _ hlt]
          simp only [Nat.sub_zero]
          have hret : θStar.ret k = returnProb L.pmf k :=
            mkCertParam_ret L.rate (returnProb L.pmf) qL qR hk1 hkT
          rw [hret]
          rfl
  rcases finite_sample_certified_decision_interval hN hval.1 hval.2 hindep hmeas hbdd hmean
      hα0 hα1 G hG with ⟨E, hEm, hEp, hEprop⟩
  exact ⟨E, hEm, hEp, fun ω hω => ⟨(hEprop ω hω).1, fun y => (hEprop ω hω).2 y |>.2.2⟩⟩

/-! ### 4. Ideal and noisy (ideal-boundary) three-qubit logical decision margins -/

/-- Ideal-readout three-qubit decision margin `G_y(θ) = W_0(y; θ) - W_1(y; θ)` for a `T`-round
syndrome record `y`. -/
def rep3IdealMargin {T : ℕ} (y : Fin T → Fin 2 → Bool) (θ : CertParam T) : ℝ :=
  rep3JointMass θ.p θ.ret y false - rep3JointMass θ.p θ.ret y true

lemma continuous_rep3IdealMargin {T : ℕ} (y : Fin T → Fin 2 → Bool) :
    Continuous (rep3IdealMargin y) := by
  have hmass : ∀ ℓ : Bool, Continuous (fun θ : CertParam T => rep3JointMass θ.p θ.ret y ℓ) := by
    intro ℓ
    unfold rep3JointMass multiWordProb
    refine continuous_finsetSum _ fun Z _ => ?_
    refine continuous_finsetProd _ fun i _ => ?_
    exact continuous_paramWordProb (Z i)
  exact (hmass false).sub (hmass true)

/-- Boundary-padded raw ancilla readout error word (`main.tex` SI Section B.2 & B.4):
initial preparation (`s = 0`) and terminal destructive data readout (`s = T`) are ideal (`false`),
while the `T - 1` intermediate stabilizer measurements (`1 ≤ s < T`) experience independent flips
`e : Fin (T - 1) → Bool`. -/
def padBoundary {T : ℕ} (e : Fin (T - 1) → Bool) (s : Fin (T + 1)) : Bool :=
  if h : 1 ≤ s.val ∧ s.val < T then e ⟨s.val - 1, by omega⟩ else false

/-- Probability of an intermediate readout flip trajectory `e : Fin (T - 1) → Bool` under
independent Bernoulli(`q`) raw measurement errors. -/
def bernoulliInteriorProb {T : ℕ} (q : ℝ) (e : Fin (T - 1) → Bool) : ℝ :=
  ∏ s : Fin (T - 1), if e s then q else 1 - q

/-- Noisy three-qubit check-change syndrome with ideal initial and terminal boundaries
(`e_{j,0} = e_{j,T} = false`, `main.tex` SI Sections B.2 & B.4):
`D̃_{L,t} = Z_{0,t} ⊕ Z_{1,t} ⊕ e_{L,t} ⊕ e_{L,t+1}`,
`D̃_{R,t} = Z_{1,t} ⊕ Z_{2,t} ⊕ e_{R,t} ⊕ e_{R,t+1}`. -/
def rep3NoisySyndrome {T : ℕ} (Z : Fin 3 → Fin T → Bool)
    (eL eR : Fin (T - 1) → Bool) (t : Fin T) (c : Fin 2) : Bool :=
  if c = 0 then
    xor (xor (Z 0 t) (Z 1 t)) (xor (padBoundary eL t.castSucc) (padBoundary eL t.succ))
  else
    xor (xor (Z 1 t) (Z 2 t)) (xor (padBoundary eR t.castSucc) (padBoundary eR t.succ))

/-- Cumulative XOR parity across a prefix `0, ..., k - 1` of rounds. -/
def prefixXor (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => xor (prefixXor f k) (f k)

lemma prefixXor_telescoping (g : ℕ → Bool) :
    ∀ k : ℕ, prefixXor (fun t => xor (g t) (g (t + 1))) k = xor (g 0) (g k)
  | 0 => by simp [prefixXor]
  | k + 1 => by
    rw [prefixXor, prefixXor_telescoping g k]
    cases g 0 <;> cases g k <;> cases g (k + 1) <;> rfl

lemma prefixXor_xor (f₁ f₂ : ℕ → Bool) :
    ∀ k : ℕ, prefixXor (fun t => xor (f₁ t) (f₂ t)) k = xor (prefixXor f₁ k) (prefixXor f₂ k)
  | 0 => rfl
  | k + 1 => by
    rw [prefixXor, prefixXor, prefixXor, prefixXor_xor f₁ f₂ k]
    cases prefixXor f₁ k <;> cases prefixXor f₂ k <;> cases f₁ k <;> cases f₂ k <;> rfl

lemma prefixXor_eq_wordParity {T : ℕ} (z : Fin T → Bool) :
    ∀ k : ℕ, k ≤ T →
      prefixXor (fun t => if h : t < T then z ⟨t, h⟩ else false) k =
        decide ((Finset.univ.filter fun t : Fin T => t.val < k ∧ z t = true).card % 2 = 1)
  | 0, _ => by simp [prefixXor]
  | k + 1, hk => by
    rw [prefixXor, prefixXor_eq_wordParity z k (by omega)]
    have hkT : k < T := by omega
    rw [dif_pos hkT]
    have hsplit : (Finset.univ.filter fun t : Fin T => t.val < k + 1 ∧ z t = true) =
        if z ⟨k, hkT⟩ = true then
          insert ⟨k, hkT⟩ (Finset.univ.filter fun t : Fin T => t.val < k ∧ z t = true)
        else Finset.univ.filter fun t : Fin T => t.val < k ∧ z t = true := by
      ext t
      by_cases hz : z ⟨k, hkT⟩ = true
      · rw [if_pos hz]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hlt, hzt⟩
          by_cases htk : t.val = k
          · left; exact Fin.ext htk
          · right; exact ⟨by omega, hzt⟩
        · rintro (rfl | ⟨hlt, hzt⟩)
          · exact ⟨Nat.lt_succ_self k, hz⟩
          · exact ⟨by omega, hzt⟩
      · rw [if_neg hz]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hzt⟩
          have hne : t.val ≠ k := fun h => hz (by
            have hteq : t = ⟨k, hkT⟩ := Fin.ext h
            exact hteq ▸ hzt)
          exact ⟨by omega, hzt⟩
        · rintro ⟨hlt, hzt⟩; exact ⟨by omega, hzt⟩
    have hnot : (⟨k, hkT⟩ : Fin T) ∉ Finset.univ.filter (fun t : Fin T => t.val < k ∧ z t = true) := by
      simp
    rw [hsplit]
    cases hz : z ⟨k, hkT⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    · simp only [↓reduceIte, Finset.card_insert_of_notMem hnot, Bool.xor_true]
      generalize (Finset.univ.filter fun t : Fin T => t.val < k ∧ z t = true).card = m
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [Nat.add_mod, hm]

/-- **Operational observability under ideal boundaries**: the cumulative XOR parity of the observed
noisy syndrome `rep3NoisySyndrome Z eL eR` over all `T` rounds equals the exact terminal ideal
syndrome `rep3Syndrome (rep3TerminalError Z)`, independent of the intermediate readout flips
`eL, eR`. Thus `rep3LogicalClass Z` is operationally well-defined from the observed record `y`. -/
theorem rep3NoisySyndrome_terminal_parity {T : ℕ} (Z : Fin 3 → Fin T → Bool)
    (eL eR : Fin (T - 1) → Bool) (c : Fin 2) :
    prefixXor (fun t => if h : t < T then rep3NoisySyndrome Z eL eR ⟨t, h⟩ c else false) T =
      rep3Syndrome (rep3TerminalError Z) c := by
  have hpad : ∀ (e : Fin (T - 1) → Bool),
      prefixXor (fun t =>
        if h : t < T then xor (padBoundary e ⟨t, by omega⟩) (padBoundary e ⟨t + 1, by omega⟩)
        else false) T = false := by
    intro e
    let g : ℕ → Bool := fun s => if h : s < T + 1 then padBoundary e ⟨s, h⟩ else false
    have hcongr : ∀ k ≤ T,
        prefixXor (fun t =>
          if h : t < T then xor (padBoundary e ⟨t, by omega⟩) (padBoundary e ⟨t + 1, by omega⟩)
          else false) k =
        prefixXor (fun t => xor (g t) (g (t + 1))) k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ih =>
        rw [prefixXor, prefixXor, ih (by omega)]
        have hmT : m < T := by omega
        simp only [g, hmT, ↓reduceDIte, show m < T + 1 by omega, show m + 1 < T + 1 by omega]
    rw [hcongr T le_rfl, prefixXor_telescoping g T]
    have hg0 : g 0 = false := by simp [g, padBoundary]
    have hgT : g T = false := by simp [g, padBoundary]
    rw [hg0, hgT]; rfl
  have hwp : ∀ i : Fin 3,
      prefixXor (fun t => if h : t < T then Z i ⟨t, h⟩ else false) T = wordParity (Z i) := by
    intro i
    rw [prefixXor_eq_wordParity (Z i) T le_rfl]
    unfold wordParity wordSupport
    apply congrArg (fun n => decide (n % 2 = 1))
    apply congrArg Finset.card
    ext t; simp
  rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
  · have hstep : ∀ k ≤ T,
        prefixXor (fun t => if h : t < T then rep3NoisySyndrome Z eL eR ⟨t, h⟩ 0 else false) k =
        prefixXor (fun t =>
          xor (xor (if h : t < T then Z 0 ⟨t, h⟩ else false)
                   (if h : t < T then Z 1 ⟨t, h⟩ else false))
              (if h : t < T then xor (padBoundary eL ⟨t, by omega⟩) (padBoundary eL ⟨t + 1, by omega⟩)
               else false)) k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ih =>
        rw [prefixXor, prefixXor, ih (by omega)]
        have hmT : m < T := by omega
        simp only [hmT, ↓reduceDIte, ↓reduceIte, rep3NoisySyndrome, Fin.castSucc_mk, Fin.succ_mk]
    rw [hstep T le_rfl, prefixXor_xor, prefixXor_xor, hpad eL, Bool.xor_false, hwp 0, hwp 1]
    simp [rep3Syndrome, rep3TerminalError]
  · have hstep : ∀ k ≤ T,
        prefixXor (fun t => if h : t < T then rep3NoisySyndrome Z eL eR ⟨t, h⟩ 1 else false) k =
        prefixXor (fun t =>
          xor (xor (if h : t < T then Z 1 ⟨t, h⟩ else false)
                   (if h : t < T then Z 2 ⟨t, h⟩ else false))
              (if h : t < T then xor (padBoundary eR ⟨t, by omega⟩) (padBoundary eR ⟨t + 1, by omega⟩)
               else false)) k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ih =>
        rw [prefixXor, prefixXor, ih (by omega)]
        have hmT : m < T := by omega
        simp only [hmT, ↓reduceDIte, rep3NoisySyndrome, Fin.reduceEq, ↓reduceIte,
          Fin.castSucc_mk, Fin.succ_mk]
    rw [hstep T le_rfl, prefixXor_xor, prefixXor_xor, hpad eR, Bool.xor_false, hwp 1, hwp 2]
    simp [rep3Syndrome, rep3TerminalError]

/-- Joint mass `W_ℓ(y; θ)` of a noisy `T`-round check-change record `y` and terminal logical class
`ℓ ∈ {false, true}` under independent stationary renewal faults and Bernoulli intermediate readout
flips with ideal initial and terminal boundaries (`main.tex` SI Sections B.2 & B.4). -/
def rep3NoisyJointMass {T : ℕ} (θ : CertParam T) (y : Fin T → Fin 2 → Bool) (ℓ : Bool) : ℝ :=
  ∑ Z : Fin 3 → Fin T → Bool, ∑ eL : Fin (T - 1) → Bool, ∑ eR : Fin (T - 1) → Bool,
    if rep3NoisySyndrome Z eL eR = y ∧ rep3LogicalClass Z = ℓ then
      multiWordProb θ.p θ.ret Z * bernoulliInteriorProb θ.qL eL * bernoulliInteriorProb θ.qR eR
    else 0

/-- Noisy-readout three-qubit decision margin `G_y(θ) = W_0(y; θ) - W_1(y; θ)`. -/
def rep3NoisyMargin {T : ℕ} (y : Fin T → Fin 2 → Bool) (θ : CertParam T) : ℝ :=
  rep3NoisyJointMass θ y false - rep3NoisyJointMass θ y true

lemma continuous_bernoulliInteriorProb {T : ℕ} (e : Fin (T - 1) → Bool) :
    Continuous (fun q : ℝ => bernoulliInteriorProb q e) := by
  unfold bernoulliInteriorProb
  refine continuous_finsetProd _ fun t _ => ?_
  cases e t
  · exact continuous_const.sub continuous_id
  · exact continuous_id

lemma continuous_rep3NoisyMargin {T : ℕ} (y : Fin T → Fin 2 → Bool) :
    Continuous (rep3NoisyMargin y) := by
  have hmass : ∀ ℓ : Bool, Continuous (fun θ : CertParam T => rep3NoisyJointMass θ y ℓ) := by
    intro ℓ
    unfold rep3NoisyJointMass multiWordProb
    refine continuous_finsetSum _ fun Z _ =>
      continuous_finsetSum _ fun eL _ =>
      continuous_finsetSum _ fun eR _ => ?_
    split_ifs
    · refine ((continuous_finsetProd _ fun i _ => continuous_paramWordProb (Z i)).mul ?_).mul ?_
      · exact (continuous_bernoulliInteriorProb eL).comp (continuous_certParam_qL T)
      · exact (continuous_bernoulliInteriorProb eR).comp (continuous_certParam_qR T)
    · exact continuous_const
  exact (hmass false).sub (hmass true)

/-- Zero-readout-noise consistency: when `q_L = q_R = 0`, `rep3NoisyMargin` coincides identically
with `rep3IdealMargin`. -/
theorem rep3NoisyMargin_zero_readout {T : ℕ} (y : Fin T → Fin 2 → Bool) (θ : CertParam T)
    (hqL : θ.qL = 0) (hqR : θ.qR = 0) :
    rep3NoisyMargin y θ = rep3IdealMargin y θ := by
  have hbern0 : ∀ e : Fin (T - 1) → Bool,
      bernoulliInteriorProb 0 e = if e = (fun _ => false) then 1 else 0 := by
    intro e
    unfold bernoulliInteriorProb
    by_cases he : e = fun _ => false
    · subst he; simp
    · rw [if_neg he]
      have hex : ∃ s : Fin (T - 1), e s = true := by
        by_contra hall; push Not at hall
        apply he; funext s; cases h : e s
        · rfl
        · exact absurd h (hall s)
      rcases hex with ⟨s, hs⟩
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
  have hpad0 : ∀ s : Fin (T + 1), padBoundary (fun _ : Fin (T - 1) => false) s = false := by
    intro s; unfold padBoundary; split_ifs <;> rfl
  have hsyn0 : ∀ Z : Fin 3 → Fin T → Bool,
      rep3NoisySyndrome Z (fun _ => false) (fun _ => false) = rep3SyndromeRecord Z := by
    intro Z; funext t c
    unfold rep3NoisySyndrome rep3SyndromeRecord rep3Syndrome
    rw [hpad0, hpad0]
    fin_cases c <;> simp
  have hmass : ∀ ℓ : Bool, rep3NoisyJointMass θ y ℓ = rep3JointMass θ.p θ.ret y ℓ := by
    intro ℓ
    unfold rep3NoisyJointMass rep3JointMass
    rw [hqL, hqR]
    simp_rw [hbern0]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [Finset.sum_eq_single (fun _ : Fin (T - 1) => false)]
    · rw [Finset.sum_eq_single (fun _ : Fin (T - 1) => false)]
      · simp [hsyn0]
      · intro eR _ heR; simp [heR]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro eL _ heL
      exact Finset.sum_eq_zero fun eR _ => by simp [heL]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold rep3NoisyMargin rep3IdealMargin
  rw [hmass false, hmass true]

/-- Exact factored closed form for the all-zero noisy margin `rep3NoisyMargin 0 θ`:
because `eL, eR` telescope to zero terminal parity, fixing `Z 1 = z1` uniquely determines `Z 0`
and `Z 2` and factors the readout sums cleanly across the left and right ancillas. -/
lemma rep3NoisyMargin_allZero_factored {T : ℕ} (θ : CertParam T) :
    let dWord (e : Fin (T - 1) → Bool) (t : Fin T) : Bool :=
      xor (padBoundary e t.castSucc) (padBoundary e t.succ)
    let side (q : ℝ) (z1 : Fin T → Bool) : ℝ :=
      ∑ e : Fin (T - 1) → Bool,
        bernoulliInteriorProb q e * wordProb θ.p θ.ret (fun t => xor (z1 t) (dWord e t))
    rep3NoisyMargin (fun _ _ => false) θ =
      ∑ z1 : Fin T → Bool,
        (if wordParity z1 then (-1 : ℝ) else 1) * wordProb θ.p θ.ret z1 *
          side θ.qL z1 * side θ.qR z1 := by
  dsimp only
  let y0 : Fin T → Fin 2 → Bool := fun _ _ => false
  let dWord (e : Fin (T - 1) → Bool) (t : Fin T) : Bool :=
    xor (padBoundary e t.castSucc) (padBoundary e t.succ)
  let mkZ (eL eR : Fin (T - 1) → Bool) (z1 : Fin T → Bool) : Fin 3 → Fin T → Bool :=
    fun i t => match i with
      | 0 => xor (z1 t) (dWord eL t)
      | 1 => z1 t
      | 2 => xor (z1 t) (dWord eR t)
  have hsyn_iff : ∀ (Z : Fin 3 → Fin T → Bool) (eL eR : Fin (T - 1) → Bool),
      rep3NoisySyndrome Z eL eR = y0 ↔ Z = mkZ eL eR (Z 1) := by
    intro Z eL eR
    constructor
    · intro h
      funext i t
      have h0 := congrFun (congrFun h t) 0
      have h1 := congrFun (congrFun h t) 1
      simp only [rep3NoisySyndrome, y0, ↓reduceIte, Fin.reduceEq] at h0 h1
      fin_cases i
      · dsimp only [mkZ, dWord]
        cases a : Z 0 t <;> cases b : Z 1 t <;> cases c : padBoundary eL t.castSucc <;>
          cases d : padBoundary eL t.succ <;> simp_all
      · rfl
      · dsimp only [mkZ, dWord]
        cases a : Z 2 t <;> cases b : Z 1 t <;> cases c : padBoundary eR t.castSucc <;>
          cases d : padBoundary eR t.succ <;> simp_all
    · intro h
      rw [h]
      funext t c
      rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
      · simp only [rep3NoisySyndrome, y0, mkZ, dWord, ↓reduceIte]
        cases Z 1 t <;> cases padBoundary eL t.castSucc <;> cases padBoundary eL t.succ <;> rfl
      · simp only [rep3NoisySyndrome, y0, mkZ, dWord, Fin.reduceEq, ↓reduceIte]
        cases Z 1 t <;> cases padBoundary eR t.castSucc <;> cases padBoundary eR t.succ <;> rfl
  have hcls : ∀ (eL eR : Fin (T - 1) → Bool) (z1 : Fin T → Bool),
      rep3LogicalClass (mkZ eL eR z1) = wordParity z1 := by
    intro eL eR z1
    have hsyn0 : rep3NoisySyndrome (mkZ eL eR z1) eL eR = y0 := (hsyn_iff _ eL eR).mpr rfl
    have hterm_syn : ∀ c : Fin 2, rep3Syndrome (rep3TerminalError (mkZ eL eR z1)) c = false := by
      intro c
      rw [← rep3NoisySyndrome_terminal_parity (mkZ eL eR z1) eL eR c]
      have hzero : ∀ k, prefixXor (fun t =>
          if h : t < T then rep3NoisySyndrome (mkZ eL eR z1) eL eR ⟨t, h⟩ c else false) k = false := by
        intro k
        induction k with
        | zero => rfl
        | succ m ih =>
          rw [prefixXor, ih, Bool.false_xor]
          split_ifs with h
          · rw [hsyn0]
          · rfl
      exact hzero T
    have hsyneq : rep3Syndrome (rep3TerminalError (mkZ eL eR z1)) = fun _ => false :=
      funext hterm_syn
    have href0 : rep3RefCorrection (fun _ => false) 0 = false := by decide
    have h0eq : rep3TerminalError (mkZ eL eR z1) 0 = rep3TerminalError (mkZ eL eR z1) 1 := by
      have h0 := hterm_syn 0
      simp only [rep3Syndrome, ↓reduceIte] at h0
      generalize rep3TerminalError (mkZ eL eR z1) 0 = a at h0 ⊢
      generalize rep3TerminalError (mkZ eL eR z1) 1 = b at h0 ⊢
      cases a <;> cases b <;> first | rfl | exact absurd h0 (by decide)
    unfold rep3LogicalClass
    dsimp only
    rw [hsyneq, href0, Bool.xor_false, h0eq]
    rfl
  change rep3NoisyJointMass θ y0 false - rep3NoisyJointMass θ y0 true = _
  unfold rep3NoisyJointMass
  rw [← Finset.sum_sub_distrib]
  have hsub : ∀ Z : Fin 3 → Fin T → Bool,
      (∑ eL, ∑ eR, if rep3NoisySyndrome Z eL eR = y0 ∧ rep3LogicalClass Z = false then
          multiWordProb θ.p θ.ret Z * bernoulliInteriorProb θ.qL eL * bernoulliInteriorProb θ.qR eR else 0) -
      (∑ eL, ∑ eR, if rep3NoisySyndrome Z eL eR = y0 ∧ rep3LogicalClass Z = true then
          multiWordProb θ.p θ.ret Z * bernoulliInteriorProb θ.qL eL * bernoulliInteriorProb θ.qR eR else 0) =
      ∑ eL : Fin (T - 1) → Bool, ∑ eR : Fin (T - 1) → Bool,
        if rep3NoisySyndrome Z eL eR = y0 then
          (if rep3LogicalClass Z then (-1 : ℝ) else 1) *
            multiWordProb θ.p θ.ret Z * bernoulliInteriorProb θ.qL eL * bernoulliInteriorProb θ.qR eR
        else 0 := by
    intro Z
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun eL _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun eR _ => ?_
    by_cases hs : rep3NoisySyndrome Z eL eR = y0
    · cases rep3LogicalClass Z <;> simp [hs]
    · simp [hs]
  simp_rw [hsub]
  rw [Finset.sum_comm]
  have hswap : ∀ eL : Fin (T - 1) → Bool,
      (∑ Z : Fin 3 → Fin T → Bool, ∑ eR : Fin (T - 1) → Bool,
        if rep3NoisySyndrome Z eL eR = y0 then
          (if rep3LogicalClass Z then (-1 : ℝ) else 1) *
            multiWordProb θ.p θ.ret Z * bernoulliInteriorProb θ.qL eL * bernoulliInteriorProb θ.qR eR
        else 0) =
      ∑ eR : Fin (T - 1) → Bool, ∑ z1 : Fin T → Bool,
        (if wordParity z1 then (-1 : ℝ) else 1) *
          wordProb θ.p θ.ret z1 *
          (bernoulliInteriorProb θ.qL eL * wordProb θ.p θ.ret (fun t => xor (z1 t) (dWord eL t))) *
          (bernoulliInteriorProb θ.qR eR * wordProb θ.p θ.ret (fun t => xor (z1 t) (dWord eR t))) := by
    intro eL
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun eR _ => ?_
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun Z : Fin 3 → Fin T → Bool => rep3NoisySyndrome Z eL eR = y0) =
        Finset.univ.image (mkZ eL eR) := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hsyn_iff]
      constructor
      · intro h; exact ⟨Z 1, h.symm⟩
      · rintro ⟨z1, rfl⟩; rfl
    rw [hfilt, Finset.sum_image (fun z1 _ z2 _ heq => congrFun heq 1)]
    refine Finset.sum_congr rfl fun z1 _ => ?_
    rw [hcls eL eR z1]
    unfold multiWordProb
    rw [Fin.prod_univ_three]
    dsimp only [mkZ]
    ring
  simp_rw [hswap]
  have hswap2 : ∀ eL : Fin (T - 1) → Bool,
      (∑ eR : Fin (T - 1) → Bool, ∑ z1 : Fin T → Bool,
        (if wordParity z1 then (-1 : ℝ) else 1) *
          wordProb θ.p θ.ret z1 *
          (bernoulliInteriorProb θ.qL eL * wordProb θ.p θ.ret (fun t => xor (z1 t) (dWord eL t))) *
          (bernoulliInteriorProb θ.qR eR * wordProb θ.p θ.ret (fun t => xor (z1 t) (dWord eR t)))) =
      ∑ z1 : Fin T → Bool,
        (if wordParity z1 then (-1 : ℝ) else 1) *
          wordProb θ.p θ.ret z1 *
          (bernoulliInteriorProb θ.qL eL * wordProb θ.p θ.ret (fun t => xor (z1 t) (dWord eL t))) *
          (∑ eR : Fin (T - 1) → Bool,
            bernoulliInteriorProb θ.qR eR * wordProb θ.p θ.ret (fun t => xor (z1 t) (dWord eR t))) := by
    intro eL
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z1 _ => ?_
    rw [← Finset.mul_sum]
  simp_rw [hswap2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z1 _ => ?_
  have hpull : ∀ eL : Fin (T - 1) → Bool,
      (if wordParity z1 then (-1 : ℝ) else 1) * wordProb θ.p θ.ret z1 *
          (bernoulliInteriorProb θ.qL eL * wordProb θ.p θ.ret (fun t => xor (z1 t) (dWord eL t))) *
          (∑ eR : Fin (T - 1) → Bool,
            bernoulliInteriorProb θ.qR eR * wordProb θ.p θ.ret (fun t => xor (z1 t) (dWord eR t))) =
        ((if wordParity z1 then (-1 : ℝ) else 1) * wordProb θ.p θ.ret z1 *
          (∑ eR : Fin (T - 1) → Bool,
            bernoulliInteriorProb θ.qR eR * wordProb θ.p θ.ret (fun t => xor (z1 t) (dWord eR t)))) *
        (bernoulliInteriorProb θ.qL eL * wordProb θ.p θ.ret (fun t => xor (z1 t) (dWord eL t))) :=
    fun eL => by ring
  simp_rw [hpull, ← Finset.mul_sum]
  ring

/-- **Exact rational verification of Supplementary Tables S3 & S4 noisy margins** (`main.tex`
lines 1150, 1209): at `T = 3`, all-zero noisy record `y = 0`, and `q_L = 0.05`, `q_R = 0.10`,
Witness Law A gives `G_y(A) = -494141 / 29160000 ≈ -16.95 × 10⁻³` and Witness Law B gives
`G_y(B) = +8124157 / 787320000 ≈ +10.32 × 10⁻³`. -/
theorem witnessLaws_noisy_margins_exact :
    let θA := mkCertParam 3 witnessLawA.rate (returnProb witnessLawA.pmf) (1 / 20) (1 / 10)
    let θB := mkCertParam 3 witnessLawB.rate (returnProb witnessLawB.pmf) (1 / 20) (1 / 10)
    rep3NoisyMargin (fun _ _ => false) θA = -494141 / 29160000 ∧
    rep3NoisyMargin (fun _ _ => false) θB = 8124157 / 787320000 := by
  have heval_param : ∀ (r2 : ℝ) (θ : CertParam 3),
      θ.p = 1 / 3 → θ.ret 1 = 0 → θ.ret 2 = r2 → θ.qL = 1 / 20 → θ.qR = 1 / 10 →
      rep3NoisyMargin (fun _ _ => false) θ =
        let wp (b0 b1 b2 : Bool) : ℝ :=
          match b0, b1, b2 with
          | false, false, false => r2 / 3
          | true,  false, true  => r2 / 3
          | true,  false, false => (1 - r2) / 3
          | false, false, true  => (1 - r2) / 3
          | false, true,  false => 1 / 3
          | _,     _,     _     => 0
        let side (q : ℝ) (b0 b1 b2 : Bool) : ℝ :=
          (1 - q) * (1 - q) * wp b0 b1 b2 +
          (1 - q) * q * wp b0 (!b1) (!b2) +
          q * (1 - q) * wp (!b0) (!b1) b2 +
          q * q * wp (!b0) b1 (!b2)
        let term (b0 b1 b2 : Bool) : ℝ :=
          (if xor (xor b0 b1) b2 then (-1 : ℝ) else 1) * wp b0 b1 b2 *
            side (1 / 20) b0 b1 b2 * side (1 / 10) b0 b1 b2
        term false false false + term false false true + term false true false +
          term false true true + term true false false + term true false true +
          term true true false + term true true true := by
    intro r2 θ hp hr1 hr2 hqL hqR
    rw [rep3NoisyMargin_allZero_factored, hqL, hqR]
    have hwp : ∀ z : Fin 3 → Bool,
        wordProb θ.p θ.ret z =
          match z 0, z 1, z 2 with
          | false, false, false => r2 / 3
          | true,  false, true  => r2 / 3
          | true,  false, false => (1 - r2) / 3
          | false, false, true  => (1 - r2) / 3
          | false, true,  false => 1 / 3
          | _,     _,     _     => 0 := by
      intro z
      rw [wordProb_three, hp, hr1, hr2]
      cases z 0 <;> cases z 1 <;> cases z 2 <;> ring
    have hpar : ∀ z : Fin 3 → Bool, wordParity z = xor (xor (z 0) (z 1)) (z 2) := by
      intro z
      have h3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      unfold wordParity wordSupport
      rw [h3]
      cases h0 : z 0 <;> cases h1 : z 1 <;> cases h2 : z 2 <;>
        simp [Finset.filter_insert, Finset.filter_singleton, h0, h1, h2]
    have hsum2 : ∀ f : (Fin 2 → Bool) → ℝ,
        ∑ e : Fin 2 → Bool, f e =
          f (fun t => match t with | 0 => false | 1 => false) +
          f (fun t => match t with | 0 => false | 1 => true) +
          f (fun t => match t with | 0 => true  | 1 => false) +
          f (fun t => match t with | 0 => true  | 1 => true) := by
      intro f
      have hprod : ∑ e : Fin 2 → Bool, f e =
          ∑ b0 : Bool, ∑ b1 : Bool, f (fun t => match t with | 0 => b0 | 1 => b1) := by
        symm
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => fun t : Fin 2 => match t with | 0 => p.1 | 1 => p.2)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · rintro ⟨a0, a1⟩ _ ⟨b0, b1⟩ _ heq
          have h0 := congrFun heq 0; have h1 := congrFun heq 1
          simp only at h0 h1; subst h0; subst h1; rfl
        · intro e _
          exact ⟨(e 0, e 1), Finset.mem_univ _, funext fun t => by fin_cases t <;> rfl⟩
      rw [hprod]
      simp only [Fintype.sum_bool]
      ring
    have hbern3 : ∀ (q : ℝ) (e : Fin 2 → Bool),
        bernoulliInteriorProb (T := 3) q e = (if e 0 then q else 1 - q) * (if e 1 then q else 1 - q) := by
      intro q e
      unfold bernoulliInteriorProb
      exact Fin.prod_univ_two _
    have hd0 : ∀ b0 b1 : Bool,
        xor (padBoundary (T := 3) (fun t : Fin 2 => match t with | 0 => b0 | 1 => b1) (0 : Fin 3).castSucc)
            (padBoundary (T := 3) (fun t : Fin 2 => match t with | 0 => b0 | 1 => b1) (0 : Fin 3).succ) = b0 := by
      intro b0 b1; cases b0 <;> cases b1 <;> decide
    have hd1 : ∀ b0 b1 : Bool,
        xor (padBoundary (T := 3) (fun t : Fin 2 => match t with | 0 => b0 | 1 => b1) (1 : Fin 3).castSucc)
            (padBoundary (T := 3) (fun t : Fin 2 => match t with | 0 => b0 | 1 => b1) (1 : Fin 3).succ) =
          xor b0 b1 := by
      intro b0 b1; cases b0 <;> cases b1 <;> decide
    have hd2 : ∀ b0 b1 : Bool,
        xor (padBoundary (T := 3) (fun t : Fin 2 => match t with | 0 => b0 | 1 => b1) (2 : Fin 3).castSucc)
            (padBoundary (T := 3) (fun t : Fin 2 => match t with | 0 => b0 | 1 => b1) (2 : Fin 3).succ) = b1 := by
      intro b0 b1; cases b0 <;> cases b1 <;> decide
    have hside : ∀ (q : ℝ) (z1 : Fin 3 → Bool),
        (∑ e : Fin (3 - 1) → Bool,
          bernoulliInteriorProb q e *
            wordProb θ.p θ.ret (fun t => xor (z1 t) (xor (padBoundary e t.castSucc) (padBoundary e t.succ)))) =
        (let wp (b0 b1 b2 : Bool) : ℝ :=
          match b0, b1, b2 with
          | false, false, false => r2 / 3
          | true,  false, true  => r2 / 3
          | true,  false, false => (1 - r2) / 3
          | false, false, true  => (1 - r2) / 3
          | false, true,  false => 1 / 3
          | _,     _,     _     => 0
         (1 - q) * (1 - q) * wp (z1 0) (z1 1) (z1 2) +
         (1 - q) * q * wp (z1 0) (!(z1 1)) (!(z1 2)) +
         q * (1 - q) * wp (!(z1 0)) (!(z1 1)) (z1 2) +
         q * q * wp (!(z1 0)) (z1 1) (!(z1 2))) := by
      intro q z1
      rw [hsum2]
      simp only [hbern3, hwp, hd0, hd1, hd2, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hsum3 : ∀ f : (Fin 3 → Bool) → ℝ,
        ∑ z : Fin 3 → Bool, f z =
          f (fun t => match t with | 0 => false | 1 => false | 2 => false) +
          f (fun t => match t with | 0 => false | 1 => false | 2 => true) +
          f (fun t => match t with | 0 => false | 1 => true  | 2 => false) +
          f (fun t => match t with | 0 => false | 1 => true  | 2 => true) +
          f (fun t => match t with | 0 => true  | 1 => false | 2 => false) +
          f (fun t => match t with | 0 => true  | 1 => false | 2 => true) +
          f (fun t => match t with | 0 => true  | 1 => true  | 2 => false) +
          f (fun t => match t with | 0 => true  | 1 => true  | 2 => true) := by
      intro f
      have hprod : ∑ z : Fin 3 → Bool, f z =
          ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
            f (fun t => match t with | 0 => b0 | 1 => b1 | 2 => b2) := by
        symm
        rw [← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => fun t : Fin 3 =>
            match t with | 0 => p.1.1 | 1 => p.1.2 | 2 => p.2)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · rintro ⟨⟨a0, a1⟩, a2⟩ _ ⟨⟨b0, b1⟩, b2⟩ _ heq
          have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
          simp only at h0 h1 h2; subst h0; subst h1; subst h2; rfl
        · intro z _
          exact ⟨((z 0, z 1), z 2), Finset.mem_univ _, funext fun t => by fin_cases t <;> rfl⟩
      rw [hprod]
      simp only [Fintype.sum_bool]
      ring
    simp_rw [hpar, hside, hwp]
    rw [hsum3]
  dsimp only
  have hA := witnessLawA_params
  have hB := witnessLawB_params
  have hevA := heval_param (2 / 3)
    (mkCertParam 3 witnessLawA.rate (returnProb witnessLawA.pmf) (1 / 20) (1 / 10))
    hA.1
    (by rw [mkCertParam_ret _ _ _ _ (by omega) (by omega), hA.2.1])
    (by rw [mkCertParam_ret _ _ _ _ (by omega) (by omega), hA.2.2])
    rfl rfl
  have hevB := heval_param (8 / 9)
    (mkCertParam 3 witnessLawB.rate (returnProb witnessLawB.pmf) (1 / 20) (1 / 10))
    hB.1
    (by rw [mkCertParam_ret _ _ _ _ (by omega) (by omega), hB.2.1])
    (by rw [mkCertParam_ret _ _ _ _ (by omega) (by omega), hB.2.2])
    rfl rfl
  rw [hevA, hevB]
  constructor <;> norm_num

/-- **Theorem S2 instantiated for ideal-readout three-qubit logical decision margins**. -/
theorem finite_sample_certified_ideal_margin
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T N : ℕ} (hN : 0 < N)
    {θStar : CertParam T}
    (hθStar_box : θStar ∈ paramBox T)
    (hθStar_prob : ∀ z : Fin T → Bool, 0 ≤ paramWordProb θStar z)
    {X : Fin (T + 2) → Fin N → Ω → ℝ}
    (hindep : ∀ j, iIndepFun (X j) μ)
    (hmeas : ∀ j i, Measurable (X j i))
    (hbdd : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ j i, μ[X j i] = forwardMoments T θStar j)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let μHat : Ω → Fin (T + 2) → ℝ := fun ω j => (∑ i : Fin N, X j i ω) / (N : ℝ)
    let ε : ℝ := hoeffdingRadius (T + 2) N α
    let C : Ω → Set (CertParam T) := fun ω => feasibleSet T (μHat ω) ε
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - α ≤ μ.real E ∧
      ∀ ω ∈ E,
        θStar ∈ C ω ∧
        ∀ y : Fin T → Fin 2 → Bool,
          certLower (rep3IdealMargin y) (C ω) ≤ rep3IdealMargin y θStar ∧
          rep3IdealMargin y θStar ≤ certUpper (rep3IdealMargin y) (C ω) ∧
          (0 < certLower (rep3IdealMargin y) (C ω) → 0 < rep3IdealMargin y θStar) ∧
          (certUpper (rep3IdealMargin y) (C ω) < 0 → rep3IdealMargin y θStar < 0) := by
  dsimp only
  rcases finite_sample_certified_decision_interval hN hθStar_box hθStar_prob
      hindep hmeas hbdd hmean hα0 hα1 (rep3IdealMargin (T := T))
      (fun y => continuous_rep3IdealMargin y) with ⟨E, hEm, hEp, hEprop⟩
  exact ⟨E, hEm, hEp, fun ω hω => ⟨(hEprop ω hω).1, fun y => ((hEprop ω hω).2 y).2.2⟩⟩

/-- **Theorem S2 instantiated for noisy-readout three-qubit logical decision margins**
(ideal initial and terminal boundaries, noisy intermediate measurements). -/
theorem finite_sample_certified_noisy_margin
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T N : ℕ} (hN : 0 < N)
    {θStar : CertParam T}
    (hθStar_box : θStar ∈ paramBox T)
    (hθStar_prob : ∀ z : Fin T → Bool, 0 ≤ paramWordProb θStar z)
    {X : Fin (T + 2) → Fin N → Ω → ℝ}
    (hindep : ∀ j, iIndepFun (X j) μ)
    (hmeas : ∀ j i, Measurable (X j i))
    (hbdd : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ j i, μ[X j i] = forwardMoments T θStar j)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let μHat : Ω → Fin (T + 2) → ℝ := fun ω j => (∑ i : Fin N, X j i ω) / (N : ℝ)
    let ε : ℝ := hoeffdingRadius (T + 2) N α
    let C : Ω → Set (CertParam T) := fun ω => feasibleSet T (μHat ω) ε
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - α ≤ μ.real E ∧
      ∀ ω ∈ E,
        θStar ∈ C ω ∧
        ∀ y : Fin T → Fin 2 → Bool,
          certLower (rep3NoisyMargin y) (C ω) ≤ rep3NoisyMargin y θStar ∧
          rep3NoisyMargin y θStar ≤ certUpper (rep3NoisyMargin y) (C ω) ∧
          (0 < certLower (rep3NoisyMargin y) (C ω) → 0 < rep3NoisyMargin y θStar) ∧
          (certUpper (rep3NoisyMargin y) (C ω) < 0 → rep3NoisyMargin y θStar < 0) := by
  dsimp only
  rcases finite_sample_certified_decision_interval hN hθStar_box hθStar_prob
      hindep hmeas hbdd hmean hα0 hα1 (rep3NoisyMargin (T := T))
      (fun y => continuous_rep3NoisyMargin y) with ⟨E, hEm, hEp, hEprop⟩
  exact ⟨E, hEm, hEp, fun ω hω => ⟨(hEprop ω hω).1, fun y => ((hEprop ω hω).2 y).2.2⟩⟩

/-! ### 5. Exact noiseless Hoeffding calibration threshold `N ≥ 22,112` (SI Section B.1) -/

/-- **Exact sharp threshold `N = 22,112` for SI Section B.1**:
With lag-2 separation `Δ = 8/243`, the one-sided Hoeffding misclassification bound
`exp(-N Δ² / 8)` satisfies `exp(-N Δ² / 8) ≤ 1/20` if and only if `N ≥ 22,112`. -/
theorem hoeffding_threshold_22112 :
    Real.exp (- (22112 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) ≤ 1 / 20 ∧
    1 / 20 < Real.exp (- (22111 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) ∧
    ∀ N : ℕ, 22112 ≤ N → Real.exp (- (N : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) ≤ 1 / 20 := by
  -- Lower bound at N = 22112: 20 ≤ exp(22112 * (8/243)^2 / 8) = exp(44224 / 59049)^4
  have h22112 : Real.exp (- (22112 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) ≤ 1 / 20 := by
    have hlo_le : (149787 / 200000 : ℝ) ≤ (22112 : ℝ) * (8 / 243 : ℝ) ^ 2 / 32 := by norm_num
    have hsum_le : ∑ m ∈ Finset.range 9, (149787 / 200000 : ℝ) ^ m / (m.factorial : ℝ) ≤
        Real.exp (149787 / 200000 : ℝ) :=
      Real.sum_le_exp_of_nonneg (by norm_num) 9
    have hsum_ge : (2114743 / 1000000 : ℝ) ≤
        ∑ m ∈ Finset.range 9, (149787 / 200000 : ℝ) ^ m / (m.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hexp_q : (2114743 / 1000000 : ℝ) ≤ Real.exp ((22112 : ℝ) * (8 / 243 : ℝ) ^ 2 / 32) :=
      le_trans (le_trans hsum_ge hsum_le) (Real.exp_le_exp.mpr hlo_le)
    have hpow4 : (20 : ℝ) ≤ Real.exp ((22112 : ℝ) * (8 / 243 : ℝ) ^ 2 / 32) ^ 4 := by
      have hnum : (20 : ℝ) ≤ (2114743 / 1000000 : ℝ) ^ 4 := by norm_num
      exact le_trans hnum (pow_le_pow_left₀ (by norm_num) hexp_q 4)
    have hexp_eq : Real.exp ((22112 : ℝ) * (8 / 243 : ℝ) ^ 2 / 32) ^ 4 =
        Real.exp ((22112 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hge20 : (20 : ℝ) ≤ Real.exp ((22112 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) :=
      hexp_eq ▸ hpow4
    have hneg : Real.exp (- (22112 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) =
        (Real.exp ((22112 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg, one_div]
    exact inv_anti₀ (by norm_num) hge20
  -- Upper bound at N = 22111: exp(22111 * (8/243)^2 / 8) < 20
  have h22111 : 1 / 20 < Real.exp (- (22111 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) := by
    have hle_hi : (22111 : ℝ) * (8 / 243 : ℝ) ^ 2 / 32 ≤ (18723 / 25000 : ℝ) := by norm_num
    have hexp_hi : Real.exp (18723 / 25000 : ℝ) ≤
        (∑ m ∈ Finset.range 8, (18723 / 25000 : ℝ) ^ m / (m.factorial : ℝ)) +
          (18723 / 25000 : ℝ) ^ 8 * ((8 : ℕ) + 1) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) :=
      Real.exp_bound' (by norm_num) (by norm_num) (by norm_num)
    have hhi_le : (∑ m ∈ Finset.range 8, (18723 / 25000 : ℝ) ^ m / (m.factorial : ℝ)) +
          (18723 / 25000 : ℝ) ^ 8 * ((8 : ℕ) + 1) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) ≤
        (2114742 / 1000000 : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hexp_q : Real.exp ((22111 : ℝ) * (8 / 243 : ℝ) ^ 2 / 32) ≤ (2114742 / 1000000 : ℝ) :=
      le_trans (Real.exp_le_exp.mpr hle_hi) (le_trans hexp_hi hhi_le)
    have hpow4 : Real.exp ((22111 : ℝ) * (8 / 243 : ℝ) ^ 2 / 32) ^ 4 < 20 := by
      have hnum : (2114742 / 1000000 : ℝ) ^ 4 < 20 := by norm_num
      exact lt_of_le_of_lt (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_q 4) hnum
    have hexp_eq : Real.exp ((22111 : ℝ) * (8 / 243 : ℝ) ^ 2 / 32) ^ 4 =
        Real.exp ((22111 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hlt20 : Real.exp ((22111 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) < 20 :=
      hexp_eq ▸ hpow4
    have hneg : Real.exp (- (22111 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) =
        (Real.exp ((22111 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos _) hlt20
  refine ⟨h22112, h22111, fun N hN => ?_⟩
  have hN' : (22112 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmono : Real.exp (- (N : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) ≤
      Real.exp (- (22112 : ℝ) * (8 / 243 : ℝ) ^ 2 / 8) := by
    apply Real.exp_le_exp.mpr
    have hsq : (0 : ℝ) ≤ (8 / 243 : ℝ) ^ 2 / 8 := by positivity
    nlinarith
  exact le_trans hmono h22112

/-- **Noiseless calibration example (SI Section B.1)**:
Classifying Witness Laws A (`C_2 = 5/81`) and B (`C_2 = 23/243`) using `N ≥ 22,112` independent
`[-1, 1]`-valued lag-2 cross-check shots `Y_n = (-1)^{D_{12,t} + D_{23,t+2}}` at the midpoint
`19/243` achieves misclassification probability at most `0.05` under both laws. -/
theorem noiseless_hoeffding_budget_22112
    {ΩA ΩB : Type*} [MeasurableSpace ΩA] [MeasurableSpace ΩB]
    {μA : Measure ΩA} {μB : Measure ΩB}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    {N : ℕ} (hN : 22112 ≤ N)
    {YA : Fin N → ΩA → ℝ} {YB : Fin N → ΩB → ℝ}
    (hindepA : iIndepFun YA μA) (hmeasA : ∀ i, AEMeasurable (YA i) μA)
    (hbddA : ∀ i, ∀ᵐ ω ∂μA, YA i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmeanA : ∀ i, μA[YA i] =
      idealCrossCheckMoment witnessLawA.rate (returnProb witnessLawA.pmf) (0 : Fin 3) (2 : Fin 3))
    (hindepB : iIndepFun YB μB) (hmeasB : ∀ i, AEMeasurable (YB i) μB)
    (hbddB : ∀ i, ∀ᵐ ω ∂μB, YB i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmeanB : ∀ i, μB[YB i] =
      idealCrossCheckMoment witnessLawB.rate (returnProb witnessLawB.pmf) (0 : Fin 3) (2 : Fin 3)) :
    μA.real {ω | (19 / 243 : ℝ) ≤ (∑ i : Fin N, YA i ω) / (N : ℝ)} ≤ 1 / 20 ∧
    μB.real {ω | (∑ i : Fin N, YB i ω) / (N : ℝ) ≤ (19 / 243 : ℝ)} ≤ 1 / 20 := by
  have hNpos : 0 < N := by omega
  have hm := witnessLaws_lag2_moments
  have hmeanA' : ∀ i, μA[YA i] = 5 / 81 := fun i => (hmeanA i).trans hm.2.1
  have hmeanB' : ∀ i, μB[YB i] = 23 / 243 := fun i => (hmeanB i).trans hm.2.2.1
  have hA := hoeffding_midpoint_misclassification_upper hNpos hindepA hmeasA hbddA
    (mA := 5 / 81) (mB := 23 / 243) (by norm_num) hmeanA'
  have hB := hoeffding_midpoint_misclassification_lower hNpos hindepB hmeasB hbddB
    (mA := 5 / 81) (mB := 23 / 243) (by norm_num) hmeanB'
  have hmid : ((5 / 81 : ℝ) + 23 / 243) / 2 = 19 / 243 := hm.2.2.2.2
  have hdiff : (23 / 243 : ℝ) - 5 / 81 = 8 / 243 := hm.2.2.2.1
  rw [hmid, hdiff] at hA hB
  have hthr := hoeffding_threshold_22112.2.2 N hN
  exact ⟨le_trans hA hthr, le_trans hB hthr⟩

end RenewalQEC
