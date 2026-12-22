import RenewalQEC.DistanceTheorems
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Algebra and decision bounds for the renewal interval result.
All statements here use real variables. See the proof ledger for the scope of the asymptotic results. -/
namespace RenewalQEC.Transition
open Real

/-- Square-root-free coordinate x = sqrt(c/a), l = (h-p)/p.
    v = l x²/(1-x²). The sign of the squared affinity difference
    is given by 2 - (l+1)x - (l+1)x² after multiplying by 1-x. -/
theorem crossover_identity {l v x : ℝ} (hv : v = (l+v)*x^2) :
    ((1-v)*(1+x)^2 - 1)*(1-x) = x*(2-(l+1)*x-(l+1)*x^2) := by
  linear_combination -(1+x)*hv

theorem crossover_strict {L : ℝ} (hl : 17 ≤ L) :
    StrictAntiOn (fun x : ℝ => 2-L*x-L*x^2) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hpos : 0 < L := by linarith
  have hsq := pow_le_pow_left₀ hx.1 hxy.le 2
  dsimp
  linarith [mul_lt_mul_of_pos_left hxy hpos, mul_le_mul_of_nonneg_left hsq hpos.le]

/-- L = h/p and x = sqrt(c/a) at the positive crossover. -/
theorem crossover_unique {L : ℝ} (hl : 17 ≤ L) :
    ∃! x : ℝ, x ∈ Set.Icc 0 1 ∧ 2-L*x-L*x^2 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => 2-L*x-L*x^2) (Set.Icc 0 1) := by fun_prop
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hc
    (show (0:ℝ) ∈ Set.Icc (2-L*1-L*1^2) (2-L*0-L*0^2) from by constructor <;> linarith)
  exact ⟨x, ⟨hx,h⟩, fun y hy => (crossover_strict hl).injOn hy.1 hx (hy.2.trans h.symm)⟩

/-- The explicit cutoff is bracketed at the manuscript benchmark. -/
theorem cutoff_certified :
    ∃ x v : ℝ, 2-(94/3)*x-(94/3)*x^2 = 0 ∧
      v = 1-1/(1+x)^2 ∧ 0.1103479 < v ∧ v < 0.1103480 := by
  have hc : ContinuousOn (fun x : ℝ => 2-(94/3)*x-(94/3)*x^2)
      (Set.Icc 0.0602051296 0.0602051297) := by fun_prop
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' (show (0.0602051296:ℝ) ≤ 0.0602051297 by norm_num) hc
    (show (0:ℝ) ∈ Set.Icc (2-94/3*0.0602051297-94/3*0.0602051297^2)
      (2-94/3*0.0602051296-94/3*0.0602051296^2) from by constructor <;> norm_num)
  refine ⟨x,1-1/(1+x)^2,h,rfl,?_,?_⟩
  · have h1 : 0.0602051296 ≤ x := hx.1
    have hp : 0 < (1+x)^2 := by positivity
    rw [lt_sub_comm, div_lt_iff₀ hp]
    nlinarith
  · have h1 : 0.0602051296 ≤ x := hx.1
    have h2 : x ≤ 0.0602051297 := hx.2
    have hp : 0 < (1+x)^2 := by positivity
    rw [sub_lt_comm, lt_div_iff₀ hp]
    nlinarith

/-- Exact equality between the two endpoint parity contributions under a symmetric tilt. -/
theorem tilt_difference {a b c d : ℝ} :
    (a*b + c*d)^2 - 4*(a*d)*(b*c) = (a*b-c*d)^2 := by ring

/-- The two classes are an independent binary choice at each record.
A randomized action with probability t of protecting the first law
must pay at least the smaller normalized margin in combined regret. -/
theorem pointwise {x y t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    min x y ≤ (1-t)*x + t*y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

theorem conflict_lower {ι : Type} (s : Finset ι) (x y t : ι → ℝ)
    (ht : ∀ i ∈ s, t i ∈ Set.Icc 0 1) :
    (∑ i ∈ s, min (x i) (y i)) / 2 ≤
    max (∑ i ∈ s, (1-t i)*x i) (∑ i ∈ s, t i*y i) := by
  have hl : ∑ i ∈ s, min (x i) (y i) ≤ ∑ i ∈ s, ((1-t i)*x i + t i*y i) :=
    Finset.sum_le_sum fun i hi => pointwise (ht i hi).1 (ht i hi).2
  rw [Finset.sum_add_distrib] at hl
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (hl.trans (by rw [mul_two]; exact add_le_add (le_max_left _ _) (le_max_right _ _)))

/-- The critical classification transfers through a strict subtraction of
same-law terms, provided a common positive fraction survives. -/
theorem retain_lower {s t x y : ℝ} (le1 : s ≤ x/2) (le2 : t ≤ y/2) :
    min x y/2 ≤ min (x-s) (y-t) := by
  apply le_min
  · linarith [min_le_left x y]
  · linarith [min_le_right x y]


/-- Explicit root, including the interval on which uniqueness was proved. -/
theorem explicit_root {L : ℝ} (hl : 17 ≤ L) :
    let x := 4/(L + Real.sqrt (L^2 + 8*L))
    x ∈ Set.Icc (0:ℝ) 1 ∧ 2-L*x-L*x^2 = 0 := by
  have h : 0 < L := by linarith
  have hs := Real.sq_sqrt (show 0 ≤ L^2 + 8*L by positivity)
  have hn := Real.sqrt_nonneg (L^2 + 8*L)
  have hd : 0 < L + Real.sqrt (L^2 + 8*L) := by linarith
  dsimp only
  refine ⟨⟨by positivity, (div_le_iff₀ hd).mpr (by linarith)⟩, ?_⟩
  generalize Real.sqrt (L^2 + 8*L) = r at hs hd ⊢
  field_simp
  nlinarith only [hs]

/-- The sign of the squared endpoint/interior ratio changes exactly once.
The second conclusion includes the equality case. -/
theorem cutoff_side {L v x z : ℝ} (hl : 17 ≤ L)
    (hx : 0 < x) (hx' : x < 1) (hv : v = (L-1+v)*x^2)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (he : 2-L*z-L*z^2 = 0) :
    (1 < (1-v)*(1+x)^2 ↔ x < z) ∧
    ((1-v)*(1+x)^2 ≤ 1 ↔ z ≤ x) := by
  have hr : ((1-v)*(1+x)^2-1)*(1-x) = x*(2-L*x-L*x^2) := by
    simpa only [sub_add_cancel] using crossover_identity (l := L-1) hv
  have hxI : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.le,hx'.le⟩
  have hs : 1 < (1-v)*(1+x)^2 ↔ x < z := by
    rw [← sub_pos, ← mul_pos_iff_of_pos_right (sub_pos.mpr hx'), hr,
      mul_pos_iff_of_pos_left hx]
    constructor
    · intro h
      by_contra! h'
      have hh := (crossover_strict hl).antitoneOn hz hxI h'
      linarith
    · intro h
      have hh := crossover_strict hl hxI hz h
      linarith
  exact ⟨hs, by simpa using not_congr hs⟩

/-- A change in the coordinate x preserves the direction of the recurrence ordering. -/
theorem coordinate_order {l v w x z : ℝ} (hl : 0 < l) (hx : 0 < x)
    (hz : 0 < z) (hx' : x < 1) (hz' : z < 1)
    (hv : v = (l+v)*x^2) (hw : w = (l+w)*z^2) :
    v < w ↔ x < z := by
  have h1 : 0 < 1-x^2 := by nlinarith
  have h2 : 0 < 1-z^2 := by nlinarith
  have H : (w-v)*((1-x^2)*(1-z^2)) = l*(z-x)*(z+x) := by
    linear_combination (1-x^2)*hw - (1-z^2)*hv
  rw [← sub_pos, ← mul_pos_iff_of_pos_right (mul_pos h1 h2), H,
      mul_pos_iff_of_pos_right (add_pos hz hx), mul_pos_iff_of_pos_left hl, sub_pos]

/-- At the root the recurrence parametrization is 1 - (1+x)⁻². -/
theorem cutoff_recurrence {L z : ℝ} (hz : 0 ≤ z)
    (he : 2-L*z-L*z^2 = 0) :
    let v := 1-1/(1+z)^2
    v = (L-1+v)*z^2 := by
  have h : 0 < 1+z := by positivity
  dsimp only
  field_simp
  linear_combination z*(1+z)*he

end RenewalQEC.Transition

namespace RenewalQEC.Distance
open Filter Topology

/-- Theorem 3(ii), the full Markov log-risk ratio on the odd sequence,
with the actual record experiment and the general recurrence. -/
theorem recurrence_log_ratio {K : ℕ} (hk : 2 ≤ K) {p v : ℝ}
    (hp : 0 < p) (hr : p < 1/((K:ℝ)+2)) (hv : 0 < v) (hv' : v < 1) :
    let h := 1-K*p
    let P := source K p v
    let Q := markov K h p
    let c := Real.log (2*Real.sqrt (h*p)/H K p v)
    Tendsto (fun m : ℕ => Real.log (deploy P Q 0 (2*m)/oracle P 0 (2*m)) /
      ((2*m+1:ℕ):ℝ)) atTop (𝓝 c) ∧
    (0 < c ↔ v ≠ p/(h+p)) := by
  have hr' := hr.trans (one_div_lt_one_div_of_lt
    (show (0:ℝ) < K+1 by positivity) (by linarith))
  have hh : 2*p < 1-K*p := by
    have := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+2)).mp hr
    nlinarith
  have hp' : 0 < 1-K*p := by linarith
  obtain ⟨ho,hm,hgap⟩ := S10 hk hp hr hv hv'
  have hH := (H_max hk hp hr' hv hv').1
  have hm' : 0 < 2*Real.sqrt ((1-K*p)*p) := by positivity
  have hlim := (hm.log hm'.ne').sub (ho.log hH.ne')
  have hodd : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (f := fun m : ℕ => m) (fun m => by change m ≤ 2*m; omega) tendsto_id
  dsimp only
  constructor
  · rw [Real.log_div hm'.ne' hH.ne']
    refine (hlim.comp hodd).congr' ?_
    obtain ⟨_,_,u,hu⟩ := H_max hk hp hr' hv hv'
    rw [← hu] at hH
    have hv0 : ∀ z, 0 ≤ source K p v z := renew_nn hp (by linarith) hv hv'
    filter_upwards with m
    have hpos := oracle_positive hv0 hH ⟨le_refl (0:ℝ),zero_le_one⟩ (2*m)
    have hpos' : 0 < deploy (source K p v) (markov K (1-K*p) p) 0 (2*m) :=
      hpos.trans_le (bayesRisk_le_risk _ _)
    simp only [Function.comp_apply, rateRoot, Real.log_rpow hpos, Real.log_rpow hpos',
      Real.log_div hpos'.ne' hpos.ne']
    ring
  · rw [Real.log_pos_iff (div_pos hm' hH).le, one_lt_div hH]
    exact hgap

end RenewalQEC.Distance
