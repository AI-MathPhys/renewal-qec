import RenewalQEC.IntervalRoot

/-! # Supplement G.2. Size of the crossover and the matched Markov point -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Filter Topology Asymptotics
variable {K : ℕ} {p L : ℝ}

theorem root_error (hL : 17 ≤ L) :
    |root L - 2/L| ≤ 4*(1/L)^2 := by
  let x := root L
  have hp : 0 < L := by linarith
  have hx : 0 < x := by unfold x root; positivity
  have he : 2-L*x-L*x^2 = 0 := (Transition.explicit_root hL).2
  have ht : x + x^2 = 2/L := (eq_div_iff hp.ne').mpr (by linarith)
  have hu : x ≤ 2/L := by nlinarith
  change |x-2/L| ≤ _
  rw [← ht,show x-(x+x^2) = -(x^2) by ring,abs_neg,abs_of_nonneg (sq_nonneg x)]
  exact (pow_le_pow_left₀ hx.le hu 2).trans_eq (by ring)

theorem root_asymptotic :
    (fun L : ℝ => root L - 2/L) =O[atTop] (fun L : ℝ => (1/L)^2) := by
  apply IsBigO.of_bound 4
  filter_upwards [eventually_ge_atTop 17] with L hL
  rw [norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
  exact root_error hL

theorem Model.cutoff_error (G : Model K p) (hsmall : (K:ℝ)*p ≤ 1/2) :
    |cutoff K p - 4*p| ≤ (96+8*(K:ℝ))*p^2 := by
  let x := root (scale K p)
  let h := 1-K*p
  have hp := G.hp
  have hh : 1/2 ≤ h := by unfold h; linarith
  have hpos : 0 < h := by linarith
  have hx : 0 < x := G.root_bounds.1
  have hz : 2-scale K p*x-scale K p*x^2 = 0 := (Transition.explicit_root G.large).2
  change 2-h/p*x-h/p*x^2 = 0 at hz
  field_simp at hz
  have hb : x ≤ 4*p := by nlinarith [mul_nonneg hpos.le (sq_nonneg x)]
  have hv : |cutoff K p - 2*x| ≤ 4*x^2 := by
    change |1-1/(1+x)^2-2*x| ≤ _
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith [pow_nonneg hx.le 3,pow_nonneg hx.le 4]
  have hu : |x-2*p| ≤ (16+4*(K:ℝ))*p^2 := by
    have hk := Nat.cast_nonneg (α := ℝ) K
    have hhi : h ≤ 1 := by unfold h; nlinarith
    have he : x-2*p = K*p*x-h*x^2 := by
      have he' : (K:ℝ)*p*x = x-h*x := by unfold h; ring
      linarith
    rw [he,abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hhi (sq_nonneg x),sq_nonneg (4*p-x),
        pow_le_pow_left₀ hx.le hb 2,mul_nonneg hk (sq_nonneg p),mul_nonneg (mul_nonneg hk hp.le) hx.le]
    · nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hk hp.le),
        mul_nonneg hpos.le (sq_nonneg x)]
  rw [abs_le] at hv hu ⊢
  constructor <;> linarith [pow_le_pow_left₀ hx.le hb 2]

theorem cutoff_asymptotic (hk : 2 ≤ K) :
    (fun p : ℝ => cutoff K p - 4*p) =O[𝓝[>] (0:ℝ)] (fun p : ℝ => p^2) := by
  apply IsBigO.of_bound (96+8*(K:ℝ))
  have hk' : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  have ht : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const
    (by positivity : (0:ℝ) < 1/((K:ℝ)+17)),ht.eventually_lt_const
    (by positivity : (0:ℝ) < (1/2)/(K:ℝ))] with p hp hr hs
  rw [norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
  exact Model.cutoff_error ⟨hk,hp,le_of_lt hr⟩ (by linarith [(lt_div_iff₀ hk').mp hs])

theorem Model.markov_below (G : Model K p) :
    let h := 1-K*p
    let v := p/(h+p)
    outer K p v = 2*√(h*p) ∧ inner K p v < outer K p v ∧ v < cutoff K p := by
  let h := 1-K*p
  let v := p/(h+p)
  have hp := G.hp
  have hh : p < h := by unfold h; linarith [G.room]
  have h0 : 0 < h := hp.trans hh
  have hv : v ∈ Set.Ioo (0:ℝ) 1 := ⟨by unfold v; positivity,
    (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hb := mul_pos hp (sub_pos.mpr hv.2)
  have ha := lt_trans (by positivity : 0 < 2*p) (G.quiet hv.1.le)
  have hc := mul_pos hp hv.1
  have he : quietMass K p v*(p*v) = (p*(1-v))^2 := by
    change (h-p*(1-v))*(p*v) = _
    unfold v
    field_simp
    ring
  have hz : √(quietMass K p v)*√(p*v) = p*(1-v) := by
    rw [← sqrt_mul ha.le,he,sqrt_sq hb.le]
  have H := affinity_deficit (b := p*(1-v)) ha.le hc.le
  rw [hz,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,
    show quietMass K p v + p*(1-v) = h by unfold quietMass h; ring,
    show p*(1-v)+p*v = p by ring] at H
  have hu : outer K p v = 2*√(h*p) := by
    unfold outer
    rw [mul_assoc,← H,sqrt_mul hb.le,sqrt_sq (by positivity)]
  have ht : inner K p v < outer K p v := by
    rw [hu,inner,mul_comm h]
    have hl : quietMass K p v < h := sub_lt_self _ hb
    exact mul_lt_mul_of_pos_left (sqrt_lt_sqrt (by positivity)
      (mul_lt_mul_of_pos_left hl hp)) (by norm_num)
  exact ⟨hu,ht,(G.below_iff hv).mp ht⟩

end
end RenewalQEC.Distance.Interval
