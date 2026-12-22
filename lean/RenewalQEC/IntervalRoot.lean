import RenewalQEC.IntervalProduct

/-! # From the explicit cutoff to the true one-site affinities -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Transition

variable {K m : ℕ} {p v : ℝ}

def scale (K : ℕ) (p : ℝ) := (1-K*p)/p
def root (L : ℝ) := 4/(L + √(L^2+8*L))
def cutoff (K : ℕ) (p : ℝ) := 1-1/(1+root (scale K p))^2
def inner (K : ℕ) (p v : ℝ) := 2 * √(p * quietMass K p v)
def outer (K : ℕ) (p v : ℝ) :=
  2*√(p*(1-v))*(√(quietMass K p v)+√(p*v))

theorem Model.large (G : Model K p) : 17 ≤ scale K p := (le_div_iff₀ G.hp).mpr G.room

theorem Model.root_bounds (G : Model K p) :
    0 < root (scale K p) ∧ root (scale K p) ≤ 2/17 := by
  have hs := G.large
  have ht := explicit_root hs
  change _ ∧ 2-scale K p * root (scale K p)-scale K p * root (scale K p)^2 = 0 at ht
  have hl : 0 < scale K p := by linarith
  have hx : 0 < root (scale K p) := by unfold root; positivity
  exact ⟨hx,by nlinarith [mul_nonneg hl.le (sq_nonneg (root (scale K p)))]⟩

theorem Model.cutoff_range (G : Model K p) : cutoff K p ∈ Set.Ioo (0:ℝ) (1/2) := by
  obtain ⟨hx,hu⟩ := G.root_bounds
  have ht : 0 < (1+root (scale K p))^2 := by positivity
  unfold cutoff
  constructor
  · rw [sub_pos,div_lt_iff₀ ht]
    nlinarith
  · rw [sub_lt_comm,lt_div_iff₀ ht]
    nlinarith

theorem Model.critical (G : Model K p) : cutoff K p ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨G.cutoff_range.1,G.cutoff_range.2.trans (by norm_num)⟩

theorem Model.coordinate (G : Model K p) (hv : 0 ≤ v) {x : ℝ} (hx : 0 ≤ x)
    (he : v = (scale K p-1+v)*x^2) :
    p*v = quietMass K p v * x^2 ∧ √(p*v) = √(quietMass K p v)*x := by
  have hp := G.hp
  have hh : p*v = quietMass K p v * x^2 := by
    unfold scale at he
    field_simp at he
    unfold quietMass
    linarith
  have ha : 0 ≤ quietMass K p v := le_trans (by positivity) (G.quiet hv).le
  exact ⟨hh,by rw [hh,sqrt_mul ha,sqrt_sq hx]⟩

theorem Model.at_root (G : Model K p) :
    outer K p (cutoff K p) = inner K p (cutoff K p) ∧
    p*(1-cutoff K p) < √(quietMass K p (cutoff K p))*√(p*cutoff K p) := by
  let x := root (scale K p)
  let w := cutoff K p
  have hx : 0 < x := G.root_bounds.1
  have hw : 0 < w := G.critical.1
  have hp := G.hp
  have ha : 0 < quietMass K p w := lt_trans (by positivity) (G.quiet hw.le)
  have he : 2-scale K p*x-scale K p*x^2 = 0 := (explicit_root G.large).2
  have hc : w = (scale K p-1+w)*x^2 := cutoff_recurrence hx.le he
  obtain ⟨_,hr⟩ := G.coordinate hw.le hx.le hc
  have hb : 1-w = 1/(1+x)^2 := by simp [w,cutoff,x]
  change outer K p w = inner K p w ∧ p*(1-w) < √(quietMass K p w)*√(p*w)
  constructor
  · rw [outer,inner,hr,hb,sqrt_mul hp.le,sqrt_mul hp.le,sqrt_div zero_le_one,
      sqrt_one,sqrt_sq (by positivity)]
    field_simp
  · rw [hr,← mul_assoc,mul_self_sqrt ha.le]
    have h1 : 1 < (scale K p-1)*x := by
      have hx' : x ≤ 2/17 := G.root_bounds.2
      have ht : (scale K p-1)*x*(1+x) = 2-x-x^2 := by linarith
      apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 1+x)
      nlinarith
    have he' : p * (scale K p-1) = 1-K*p-p := by unfold scale; field_simp
    unfold quietMass
    nlinarith [mul_lt_mul_of_pos_left h1 hp,congrArg (fun t => t*x) he',
      mul_pos (mul_pos hp hw) hx]

theorem Model.below_iff (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    inner K p v < outer K p v ↔ v < cutoff K p := by
  let x := √(p*v) / √(quietMass K p v)
  let z := root (scale K p)
  have hp := G.hp
  have hvp := hv.1
  have ha : 0 < quietMass K p v := lt_trans (by positivity) (G.quiet hvp.le)
  have hx : 0 < x := by unfold x; positivity
  have ht : x < 1 := (div_lt_one (sqrt_pos.mpr ha)).mpr
    (sqrt_lt_sqrt (by positivity) (by nlinarith [G.quiet hvp.le,hv.2]))
  have hxv : v = (scale K p-1+v)*x^2 := by
    unfold x
    rw [div_pow,sq_sqrt (by positivity),sq_sqrt ha.le]
    unfold scale quietMass
    unfold quietMass at ha
    field_simp
    ring
  have h0 := explicit_root G.large
  have hz : 0 < z := G.root_bounds.1
  have h1 : z < 1 := lt_of_le_of_lt G.root_bounds.2 (by norm_num)
  have hzv : cutoff K p = (scale K p-1+cutoff K p)*z^2 := cutoff_recurrence hz.le h0.2
  rw [coordinate_order (by linarith [G.large] : 0 < scale K p-1) hx hz ht h1 hxv hzv,
      ← (cutoff_side (z := z) G.large hx ht hxv h0.1 h0.2).1]
  have hb : 0 < p*(1-v) := mul_pos hp (sub_pos.mpr hv.2)
  have hh := (G.coordinate hvp.le hx.le hxv).2
  have hi : 0 < inner K p v := by unfold inner; positivity
  have ho : 0 < outer K p v := by unfold outer; positivity
  rw [← pow_lt_pow_iff_left₀ hi.le ho.le (by decide : 2 ≠ 0)]
  rw [inner,outer,hh,mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hb.le,
    show √(quietMass K p v)+√(quietMass K p v)*x = √(quietMass K p v)*(1+x) by ring,
    mul_pow,sq_sqrt ha.le]
  constructor <;> intro h
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4*p*quietMass K p v)
    linarith
  · linarith [mul_lt_mul_of_pos_left h (by positivity : 0 < 4*p*quietMass K p v)]
end
end RenewalQEC.Distance.Interval
