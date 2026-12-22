import RenewalQEC.DistanceUniform
import RenewalQEC.DistanceTiltedSite

/-! # Theorem 3, original two-law specialization at odd distances

With d = 2m+1 there are 2m checks. Both limits use the same fixed p.
The first limit concerns a common randomized rule optimized over the two
candidate laws. The second evaluates the particular Markov decoder under B.
-/
namespace RenewalQEC.Distance
open Filter Topology

theorem distance_separation {K : ℕ} (hk : 2 ≤ K) {p : ℝ}
    (hp : 0 < p) (hr : p ≤ 1/((K:ℝ)+17)) :
    let B := source K p (3/4)
    let Q := markov K (1-K*p) p
    let c := Real.log ((1-K*p)/(1-((K:ℝ)+1/4)*p))/2
    Tendsto (fun m => idealPenalty K m p) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ =>
      Real.log (deploy B Q 0 (2*m) / oracle B 0 (2*m)) / ((2*m+1:ℕ):ℝ))
      atTop (𝓝 c) ∧ 0 < c := by
  have h : p < 1/((K:ℝ)+2) :=
    hr.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have he : 1-((K:ℝ)+1/4)*p = 1-K*p-p/4 := by ring
  refine ⟨Metric.tendsto_nhds.mpr ?_, ?_, ?_⟩
  · intro ε hε
    filter_upwards [uniform_convergence hk hε] with m hm
    simpa only [Real.dist_eq, sub_zero] using hm p hp hr
  · have hodd : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
      tendsto_atTop_mono (f := fun m : ℕ => m) (fun m => by change m ≤ 2*m; omega) tendsto_id
    rw [he]
    exact (exact_B_log_ratio hk hp h).comp hodd
  · have hh := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+2)).mp h
    have ha : 0 < 1-K*p-p/4 := by nlinarith
    rw [he]
    exact div_pos (Real.log_pos ((one_lt_div ha).mpr (by linarith))) (by norm_num)

end RenewalQEC.Distance
