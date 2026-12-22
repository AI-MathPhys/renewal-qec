import RenewalQEC.RateCritical

/-! # Supplement G.2, step 3. Uniform inverse square-root convergence -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Filter Asymptotics
variable {K m : ℕ} {p v : ℝ} {V : Set ℝ}

def rateConstant (K : ℕ) (p : ℝ) := 2*(1+2*rateFactor K p)

/-- The same explicit constant for all true recurrences at or above the
cutoff, without a compactness restriction at the upper endpoint. -/
theorem Model.critical_bound (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hv : v ∈ Set.Ico (cutoff K p) 1) :
    let δ := design K m p (cutoff K p)
    risk (experiment (source K p v) 0 (2*m)) δ / oracle (source K p v) 0 (2*m) - 1 ≤
      rateConstant K p / √((2*m+1:ℕ):ℝ) := by
  let δ := design K m p (cutoff K p)
  have he : v ∈ Set.Ico (0:ℝ) 1 := ⟨G.critical.1.le.trans hv.1,hv.2⟩
  have hn := (G.bounds he δ).1
  have hs : √((2*m+1:ℕ):ℝ) ≤ 2*√((m:ℝ)+1) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0),
      mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  change risk (table K m p v) δ / _ - 1 ≤ _
  rw [← G.quotient he,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right hs hn).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (G.rate_finite hd hv) (by norm_num))

theorem Model.subset_rate (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hn : V.Nonempty) (hV : V ⊆ Set.Ico (cutoff K p) 1) :
    let W := worst V p (design K m p (cutoff K p))
    0 ≤ D K m p V ∧ D K m p V ≤ W ∧ W ≤ rateConstant K p / √((2*m+1:ℕ):ℝ) := by
  have he : V ⊆ Set.Ico 0 1 := fun _ h => ⟨G.critical.1.le.trans (hV h).1,(hV h).2⟩
  have hl := G.penalty_bounds he hn (design K m p (cutoff K p))
  rw [G.paper_penalty he]
  refine ⟨hl.1,hl.2,csSup_le (hn.image _) (Set.forall_mem_image.mpr ?_)⟩
  intro v hv
  rw [G.quotient (he hv)]
  exact G.critical_bound hd (hV hv)

/-- A single critical design attains the G.2 rate over the entire interval.
The identical bound holds for the randomized minimax risk on every nonempty
subset, even if the subset is disconnected. -/
theorem uniform_rate (hk : 2 ≤ K) (hp : 0 < p) (hr : p ≤ 1/((K:ℝ)+17)) :
    let w := cutoff K p
    (fun m => worst (Set.Ico w 1) p (design K m p w)) =O[atTop]
      (fun m : ℕ => 1 / √((2*m+1:ℕ):ℝ)) ∧
    ∀ V : Set ℝ, V.Nonempty → V ⊆ Set.Ico w 1 →
      (fun m => D K m p V) =O[atTop] (fun m : ℕ => 1 / √((2*m+1:ℕ):ℝ)) := by
  have G : Model K p := ⟨hk,hp,hr⟩
  constructor
  · apply IsBigO.of_bound (rateConstant K p)
    filter_upwards [distance_grows K] with m hd
    obtain ⟨hn,hl,hu⟩ := G.subset_rate hd (Set.nonempty_Ico.mpr G.critical.2) Set.Subset.rfl
    rw [Real.norm_of_nonneg (hn.trans hl),Real.norm_of_nonneg (by positivity),← mul_div_assoc,mul_one]
    exact hu
  · intro V hn hV
    apply IsBigO.of_bound (rateConstant K p)
    filter_upwards [distance_grows K] with m hd
    obtain ⟨he,hl,hu⟩ := G.subset_rate hd hn hV
    rw [Real.norm_of_nonneg he,Real.norm_of_nonneg (by positivity),← mul_div_assoc,mul_one]
    exact hl.trans hu

end
end RenewalQEC.Distance.Interval
