import RenewalQEC.DistanceTheorems

/-! # F.4. Exact sampling base and endpoint identities for law B -/
namespace RenewalQEC.Methods
noncomputable section
open Distance Filter Topology
namespace TiltB

variable {K : ℕ} {p h x q a : ℝ}

def base (h p x : ℝ) := (p/x)^x * (h/(1-x))^(1-x)

/-- The four points are the entire support of the sampling distribution.
The true probabilities use the original alphabet, with all interior words. -/
def entropy (K : ℕ) (h p x : ℝ) :=
  ∑ z, sample x (p/4/h) z * Real.log (sample x (p/4/h) z /
    renewal K h p (3/4) (boundaryWord K z))

theorem base_pos (hp : 0 < p) (hh : 0 < h) (hx : 0 < x) (hx' : x < 1) :
    0 < base h p x := by
  have := sub_pos.mpr hx'
  unfold base
  positivity

theorem log_change (ha : 0 < a) (hp : 0 < p) (hh : 0 < h) (hx : 0 < x) (hx' : x < 1) :
    changeLog a h p x = Real.log a - Real.log (base h p x) := by
  have hv := sub_pos.mpr hx'
  rw [changeLog,base,Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity),Real.log_rpow (by positivity),
    Real.log_div hp.ne' hx.ne',Real.log_div hh.ne' hv.ne',
    Real.log_div (by positivity) hp.ne',Real.log_div (by positivity) hh.ne',
    Real.log_mul ha.ne' hx.ne',Real.log_mul ha.ne' hv.ne']
  ring

theorem exp_entropy (hk : 0 < K) (hp : 0 < p) (hh : p < h) (hx : 0 < x) (hx' : x < 1) :
    Real.exp (-entropy K h p x) = base h p x := by
  have hh0 := hp.trans hh
  have hl : p/4/h < 1 := (div_lt_iff₀ hh0).mpr (by linarith)
  have hl' : 0 < p/4/h := by positivity
  have hd (z : Boundary) : 0 < boundaryMass h p z := by
    have := sub_pos.mpr hl
    rcases z with ⟨_|_,_|_⟩ <;> simp [boundaryMass,bern] <;> positivity
  have he (z) : sample x (p/4/h) z / renewal K h p (3/4) (boundaryWord K z) =
      changeFactor 1 h p x z := by
    rw [boundary_B hk hp hh,div_eq_iff (hd z).ne',sample_change hp hh0,one_mul]
  have ht : entropy K h p x = changeLog 1 h p x := by
    unfold entropy
    simp_rw [he]
    simp [Fintype.sum_prod_type,sample,changeFactor,changeLog,bern]
    ring
  rw [ht,log_change one_pos hp hh0 hx hx',Real.log_one,zero_sub,neg_neg,
    Real.exp_log (base_pos hp hh0 hx hx')]

theorem half (hp : 0 < p) :
    base h p (1/2) = 2*Real.sqrt (p*h) := by
  rw [base,show (1:ℝ)-1/2=1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by positivity),show p/(1/2)*(h/(1/2)) = 2^2*(p*h) by ring,
    Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]

theorem lower_root {D : ℕ → ℝ} {c w : ℝ} (hc : 0 < c) (hw : 0 < w) {b : ℝ}
    (hb : b < w) (hl : ∀ᶠ n in atTop, c*w^n ≤ D n) :
    ∀ᶠ n in atTop, b < rateRoot D n := by
  let v := max 0 b
  have hv : 0 ≤ v := le_max_left _ _
  have hvw : v < w := max_lt hw hb
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hv hw.le)
    ((div_lt_one hw).mpr hvw)).const_mul v
  rw [mul_zero] at ht
  filter_upwards [hl,ht.eventually_lt_const hc] with n h₁ h₂
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hw _),← pow_succ'] at h₂
  have he := Real.rpow_lt_rpow (pow_nonneg hv _) (h₂.trans_le h₁)
    (by positivity : 0 < ((n+1:ℕ):ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast hv (Nat.succ_ne_zero n)] at he
  exact (le_max_right _ _).trans_lt he

end TiltB
end
end RenewalQEC.Methods
