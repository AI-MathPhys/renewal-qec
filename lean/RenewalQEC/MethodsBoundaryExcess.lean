import RenewalQEC.MethodsPairAbsolute

/-! # A.6. Absolute minimax excess on one or both boundary records

Use unconditional excess contributions and a single randomized decoder.
The maximum over laws is taken after summing over the selected records.
The bounds squeeze the optimal value without adding separate minimax optima.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance Distance.LinearPair
namespace PairFloors

variable {K : ℕ} {ι : Type} {l : Filter ι} {p q : ι → ℝ}

def onTimes (A : Rec K → Bool → ℝ) (s : Finset (Time K)) (δ : RandomizedDecoder (Rec K) Bool) :=
  ∑ t ∈ s, recordExcessRisk A δ (conflict t)

def restricted (A B : Rec K → Bool → ℝ) (s : Finset (Time K)) :=
  sInf (Set.range fun δ => max (onTimes A s δ) (onTimes B s δ))

theorem restricted_attained (A B : Rec K → Bool → ℝ) (s : Finset (Time K)) :
    ∃ δ, max (onTimes A s δ) (onTimes B s δ) = restricted A B s ∧
      ∀ γ, restricted A B s ≤ max (onTimes A s γ) (onTimes B s γ) := by
  have hc (W : Rec K → Bool → ℝ) : Continuous (fun f : Rec K → Bool → ℝ =>
      ∑ t ∈ s, ∑ d, (maxClassMass W (conflict t) - W (conflict t) d) * f (conflict t) d) :=
    continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun d _ =>
      continuous_const.mul ((continuous_apply d).comp (continuous_apply (conflict t)))
  obtain ⟨δ,h,h'⟩ := exists_min_over_randomizedDecoders ((hc A).max (hc B))
  change max (onTimes A s δ) (onTimes B s δ) = restricted A B s at h'
  exact ⟨δ,h',fun γ => h'.symm.trans_le (h γ)⟩

/-- Lower bound from a common weight on the two laws. Upper bound from
choosing the pair class with probability 1/3 on each boundary record. -/
theorem restricted_bounds (A B : Rec K → Bool → ℝ) (s : Finset (Time K))
    (ha : ∀ t ∈ s, 0 ≤ gap A t) (hb : ∀ t ∈ s, 0 ≤ -gap B t) :
    (∑ t ∈ s, min (gap A t) (2 * -gap B t) / 3) ≤ restricted A B s ∧
    restricted A B s ≤ max (∑ t ∈ s, gap A t / 3) (∑ t ∈ s, 2 * -gap B t / 3) := by
  obtain ⟨δ,hδ,hmin⟩ := restricted_attained A B s
  constructor
  · rw [← hδ]
    have h (t) (_ : t ∈ s) :
        3 * (min (gap A t) (2 * -gap B t) / 3) ≤
          recordExcessRisk A δ (conflict t) + 2 * recordExcessRisk B δ (conflict t) :=
      row_charge A B δ t (by linarith only [min_le_left (gap A t) (2 * -gap B t)])
        (by linarith only [min_le_right (gap A t) (2 * -gap B t)])
    have hs := Finset.sum_le_sum h
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    unfold onTimes
    exact (show ∀ a b c : ℝ, 3*c ≤ a + 2*b → c ≤ max a b from
      fun a b c h => by linarith only [h,le_max_left a b,le_max_right a b]) _ _ _ hs
  · let γ : RandomizedDecoder (Rec K) Bool :=
      LP.coin (fun _ => 1/3) (by intro; constructor <;> norm_num)
    apply (hmin γ).trans_eq
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [LP.binary_loss,LP.loss,max_eq_left (sub_nonneg.mp (ha t ht))]
      simp only [γ,LP.coin,if_true,gap]
      ring
    · refine Finset.sum_congr rfl fun t ht => ?_
      have h := hb t ht
      unfold gap at h
      rw [LP.binary_loss,LP.loss,max_eq_right (by linarith only [h])]
      simp only [γ,LP.coin,if_true,gap]
      ring

theorem restricted_limit (hk : 2 ≤ K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0))
    (s : Finset (Time K)) (hs : ∀ t ∈ s, t = 0 ∨ t = Fin.last K) :
    Tendsto (fun i => restricted (table K (p i) (p i) (q i))
      (table K (p i) (3/4) (q i)) s / p i) l (𝓝 ((s.card : ℝ) / 6)) := by
  have h (t) (ht : t ∈ s) := leading_gap (by omega : 0 < K) hp hq (hs t ht)
  have hl := tendsto_finsetSum s (fun t ht =>
    (((h t ht).1.min ((h t ht).2.const_mul 2)).div_const 3))
  have hu := (tendsto_finsetSum s (fun t ht => (h t ht).1.div_const 3)).max
    (tendsto_finsetSum s (fun t ht => ((h t ht).2.const_mul 2).div_const 3))
  have hm : (s.card : ℝ) * (1 / 6) = (s.card : ℝ) / 6 := by ring
  norm_num [Finset.sum_const,nsmul_eq_mul,hm] at hl hu
  have he : ∀ᶠ i in l, ∀ t ∈ s, 0 < gap (lawA K (p i) (q i)) t ∧
      0 < -gap (lawB K (p i) (q i)) t :=
    (eventually_all_finset s).mpr fun t ht =>
      ((h t ht).1.eventually_const_lt (by norm_num : (0:ℝ) < 1/2)).and
      ((h t ht).2.eventually_const_lt (by norm_num : (0:ℝ) < 1/4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [hp.eventually self_mem_nhdsWithin, he] with i hi hi'
    have hp' : 0 < p i := hi
    obtain ⟨δ,hδ,hmin⟩ := restricted_attained (table K (p i) (p i) (q i))
      (table K (p i) (3/4) (q i)) s
    obtain ⟨γ,hγ,hmin'⟩ := restricted_attained (lawA K (p i) (q i)) (lawB K (p i) (q i)) s
    have eqn (A : Rec K → Bool → ℝ) (d : RandomizedDecoder (Rec K) Bool) :
        onTimes (fun y b => A y b / p i) s d = onTimes A s d / p i := by
      simp only [onTimes,rescale A d _ hp',Finset.sum_div]
    have hb := restricted_bounds (lawA K (p i) (q i)) (lawB K (p i) (q i)) s
      (fun t ht => (hi' t ht).1.le) (fun t ht => (hi' t ht).2.le)
    simp only [mul_neg] at hb
  · apply hb.1.trans
    specialize hmin' δ
    unfold lawA lawB at hmin'
    rw [eqn,eqn,max_div_div_right hp'.le,hδ] at hmin'
    exact hmin'
  · apply le_trans _ hb.2
    unfold lawA lawB at hγ
    rw [eqn,eqn,max_div_div_right hp'.le] at hγ
    exact (div_le_div_of_nonneg_right (hmin γ) hp'.le).trans_eq hγ

/-- Proposition S1(iii). Either boundary record alone, both together,
and all records. There is no rate restriction on q relative to p. -/
theorem boundary_limits (hk : 2 ≤ K) (hp : Tendsto p l (𝓝[>] 0)) (hq : Tendsto q l (𝓝[≥] 0)) :
    let A := fun i => table K (p i) (p i) (q i)
    let B := fun i => table K (p i) (3/4) (q i)
    (∀ t : Time K, t = 0 ∨ t = Fin.last K →
      Tendsto (fun i => restricted (A i) (B i) {t} / p i) l (𝓝 (1/6))) ∧
    Tendsto (fun i => restricted (A i) (B i) {0,Fin.last K} / p i) l (𝓝 (1/3)) ∧
    Tendsto (fun i => absolute (A i) (B i) / p i) l (𝓝 (1/3)) := by
  refine ⟨fun t ht => ?_,?_,absolute_limit hk hp hq⟩
  · simpa only [Finset.card_singleton,Nat.cast_one] using
      restricted_limit hk hp hq {t} (by simpa using ht)
  · have hne : (0 : Time K) ≠ Fin.last K := by simp [Fin.ext_iff,show 0 ≠ K by omega]
    have h := restricted_limit hk hp hq {0,Fin.last K} (by simp)
    rw [Finset.card_pair hne,show ((2:ℕ):ℝ) / 6 = 1/3 by norm_num] at h
    exact h

end PairFloors
end
end RenewalQEC.Methods
