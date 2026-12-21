import RenewalQEC.DistanceDecision

/-! # F.1. The normalized leading experiment

Remove the common factor (d choose r) p^r. Only the split records
have opposing leading decisions. The coarsened table has one split row
and a common-loss row. Its two entries on the latter row are equal,
so no choice there affects relative regret.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

def leadingA (K J : ℝ) (y i : Bool) : ℝ :=
  if y then (if i then 0 else J) else K + 1

def leadingB (K J c x : ℝ) (y i : Bool) : ℝ :=
  if y then (if i then c * (J*x) else J*x) else K - 1 + 2*x

theorem leading_objective {K J c x : ℝ} (hj : 0 < J) (hc : 1 < c) (hx : 0 < x)
    (δ : RandomizedDecoder Bool Bool) :
    relative (leadingA K J) (leadingB K J c x) δ =
      max (J / (K+1) * δ.prob true true)
        (((c-1)*J*x)/(K-1+(2+J)*x) * (1-δ.prob true true)) := by
  have h1 : J*x ≤ c*(J*x) := le_mul_of_one_le_left (by positivity) hc.le
  have h2 : δ.prob true false = 1-δ.prob true true := by
    have h := δ.sum_one true
    rw [Fintype.sum_bool] at h
    linarith
  unfold relative
  rw [excessRisk_eq_sum, excessRisk_eq_sum]
  simp only [bayesRisk_bool, recordExcessRisk, Fintype.sum_bool,
    maxClassMass_bool, leadingA, leadingB, Bool.false_eq_true, ↓reduceIte,
    min_self, max_self, max_eq_left hj.le, min_eq_right hj.le, max_eq_right h1,
    min_eq_left h1, h2]
  congr 1 <;> ring

def randomSplit (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : RandomizedDecoder Bool Bool where
  prob _ i := if i then t else 1-t
  nonneg _ i := by cases i; exact sub_nonneg.mpr ht'; exact ht
  sum_one _ := by simp

theorem leading_minimax {K J c x : ℝ} (hk : 2 ≤ K)
    (hj : 0 < J) (hc : 1 < c) (hx : 0 < x) :
    minimax (leadingA K J) (leadingB K J c x) =
      let a := J/(K+1)
      let b := ((c-1)*J*x)/(K-1+(2+J)*x)
      a*b/(a+b) := by
  have hk1 : 0 < K-1 := by linarith
  have hk2 : 0 < K+1 := by linarith
  have hc1 : 0 < c-1 := by linarith
  let a := J/(K+1)
  let b := ((c-1)*J*x)/(K-1+(2+J)*x)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨ht,ht',he⟩ := max_linear_tradeoff_eq ha hb
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨randomSplit _ ht ht', ?_⟩
    rw [leading_objective hj hc hx]
    exact he
  · rintro _ ⟨δ,rfl⟩
    rw [leading_objective hj hc hx]
    exact max_linear_tradeoff_ge ha hb

/-- At d = 3, J = 2 and both complementary trajectories contribute. -/
theorem S9_three {K : ℝ} (hk : 2 ≤ K) :
    minimax (leadingA K 2) (leadingB K 2 6 (1/16)) = 10/(21*K-7) := by
  rw [leading_minimax hk (by norm_num) (by norm_num) (by norm_num)]
  dsimp
  apply (eq_div_iff (show (21*K-7) ≠ 0 by linarith)).mpr
  have h4 : 0 < K-1 := by linarith
  have h5 : 0 < K := by linarith
  field_simp
  ring

def penalty (K : ℝ) (r : ℕ) : ℝ :=
  (4*r : ℝ) / ((K-1)*4^r+2*r+2*K+4)

/-- For d = 2r-1 at least five, J = 2r and c = 3. -/
theorem S9_larger {K : ℝ} (hk : 2 ≤ K) {r : ℕ} (hr : 3 ≤ r) :
    minimax (leadingA K (2*r)) (leadingB K (2*r) 3 (1/4^r)) = penalty K r := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  rw [leading_minimax hk (by positivity) (by norm_num) (by positivity)]
  dsimp
  have hk1 : 0 < K-1 := by linarith
  have hk2 : 0 < K := by linarith
  unfold penalty
  field_simp
  ring

theorem S9_decay {K : ℝ} (hk : 2 ≤ K) :
    Tendsto (penalty K) atTop (𝓝 0) := by
  have hK : 0 < K-1 := by linarith
  have hK' : 0 < K := by linarith
  have ht : Tendsto (fun n : ℕ => (4/(K-1)) * ((n:ℝ)/4^n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1
      (show (1:ℝ) < 4 by norm_num)).const_mul (4/(K-1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro n; unfold penalty; positivity
  · intro n
    change penalty K n ≤ 4/(K-1) * ((n:ℝ)/4^n)
    rw [div_mul_div_comm]
    unfold penalty
    exact div_le_div₀ (by positivity) le_rfl (by positivity) (by linarith)

/-- Pass from record-level leading bounds to a two-sided minimax limit.
The lower estimate must hold for every decoder, but only a single
achievable upper estimate is required. -/
theorem sandwich {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    {A B : ℝ → Y → L → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {err : ℝ → ℝ} (he : Tendsto err (𝓝[>] 0) (𝓝 0))
    (lo : ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ δ : RandomizedDecoder Y L, ∃ t : ℝ,
      max (a*t) (b*(1-t)) - err p ≤ relative (A p) (B p) δ)
    (hi : ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ δ : RandomizedDecoder Y L,
      relative (A p) (B p) δ ≤ max (a*t) (b*(1-t)) + err p) :
    Tendsto (fun p => minimax (A p) (B p)) (𝓝[>] 0) (𝓝 (a*b/(a+b))) := by
  obtain ⟨ht,ht',h⟩ := max_linear_tradeoff_eq ha hb
  have hlow := (tendsto_const_nhds (x := a*b/(a+b))).sub he
  have hhigh := (tendsto_const_nhds (x := a*b/(a+b))).add he
  rw [sub_zero] at hlow
  rw [add_zero] at hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [lo,hi] with p hl hu
    obtain ⟨δ,_⟩ := hu _ ht ht'
    unfold minimax
    refine le_csInf ⟨_,δ,rfl⟩ ?_
    rintro _ ⟨d,rfl⟩
    obtain ⟨t,h'⟩ := hl d
    exact le_trans (sub_le_sub (max_linear_tradeoff_ge (t := t) ha hb) le_rfl) h'
  · filter_upwards [lo,hi] with p hl hu
    obtain ⟨δ,hδ⟩ := hu _ ht ht'
    rw [h] at hδ
    apply le_trans _ hδ
    refine csInf_le ⟨a*b/(a+b) - err p, ?_⟩ ⟨δ,rfl⟩
    rintro _ ⟨d,rfl⟩
    obtain ⟨t,h'⟩ := hl d
    exact le_trans (sub_le_sub (max_linear_tradeoff_ge (t := t) ha hb) le_rfl) h'

/-- Opposing conditional decisions persist in the split-record ratio. -/
theorem split_limit {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hlt : c < a) :
    Tendsto (fun m : ℕ => (c + a*(c/a)^m)/(b*(1+(c/a)^m))) atTop (𝓝 (c/b)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hc ha.le) ((div_lt_one ha).mpr hlt)
  simpa using (tendsto_const_nhds (x := c) |>.add (h.const_mul a)).div
    (((tendsto_const_nhds (x := (1:ℝ))).add h).const_mul b) (by simpa using hb.ne')

end
end RenewalQEC.Distance
