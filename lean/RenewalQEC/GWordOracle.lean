import RenewalQEC.GSyndrome

/-! # C.4. Uniform finite-distance oracle bounds for the calibration comparison -/
namespace RenewalQEC.Distance.TwoRecords.Words
noncomputable section
open Real Finset Interval
open scoped Classical
variable {v w : ℝ} {m k : ℕ}


def a (v : ℝ) := 0.91+0.03*v
def b (v : ℝ) := 0.03*(1-v)
def c (v : ℝ) := 0.03*v
def optRisk (m : ℕ) (v : ℝ) := bayesRisk (table 2 m 0.03 v)
def centerMass (m : ℕ) (v : ℝ) :=
  (2*√(a v*b v))^(2*m+1)/((2*m+1:ℕ)+1:ℝ)*√(b v/a v)

theorem ranges (hv : v ∈ J) :
    a v ∈ Set.Icc (0.9109:ℝ) 0.913 ∧ b v ∈ Set.Icc (0.027:ℝ) 0.0291 ∧
    c v ∈ Set.Icc (0.0009:ℝ) 0.003 := by
  obtain ⟨h1,h2⟩ := hv
  simp only [Set.mem_Icc,a,b,c]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem site_eq (v : ℝ) : law v = site 2 (a v) (b v) (c v) 0.03 := by
  unfold law source renewal
  rw [show 1-(↑(2:ℕ):ℝ)*0.03-0.03*(1-v)=a v from quiet v]
  rfl

theorem oracle_cap (hv : v ∈ J) (m : ℕ) : optRisk m v ≤ 4*(0.345:ℝ)^(2*m+1) := by
  obtain ⟨⟨al,au⟩,⟨bl,bu⟩,⟨cl,cu⟩⟩ := ranges hv
  have ha : 0 ≤ a v := by linarith
  have hb : 0 ≤ b v := by linarith
  have hc : 0 ≤ c v := by linarith
  have hu : ∀ i, oddAffinity (law v) (law v) i ≤ 0.345 := by
    rw [site_eq]
    intro i
    refine ((affinity_max (b := b v) (by decide : 2 ≤ 2) ha hc
      (by norm_num : (0:ℝ) ≤ 0.03) (by linarith)).1 i).trans (max_le ?_ ?_)
    · have h : √(a v*0.03) ≤ 0.166 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
      linarith
    have ha' : √(a v) ≤ 0.95552 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have hb' : √(b v) ≤ 0.17059 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have hc' : √(c v) ≤ 0.05478 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    nlinarith [mul_le_mul hb' (add_le_add ha' hc') (by positivity) (by norm_num)]
  have h := chain_oracle_upper (nn hv) (by constructor <;> norm_num : (0:ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (0:ℝ) ≤ 0.345) hu (2*m)
  simp only [oracleRate,zero_mul,sqrt_zero,mul_zero,add_zero,one_pow,mul_one] at h
  have ht : (∑ i, oddAffinity (law v) (law v) i) ≤ 4*0.345 := by
    refine (sum_le_sum (fun i _ => hu i)).trans_eq ?_
    simp [Mask]
  exact h.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by rw [pow_succ]; ring))

theorem center_floor (hv : v ∈ J) (hm : 1 ≤ m) : centerMass m v ≤ optRisk m v := by
  obtain ⟨⟨al,_⟩,⟨bl,bu⟩,_⟩ := ranges hv
  have ha : 0 < a v := by linarith
  have hb : 0 < b v := by linarith
  have hd : (↑(2:ℕ):ℝ)+1 < 2^(2*m+1) :=
    lt_of_lt_of_le (by norm_num : (↑(2:ℕ):ℝ)+1 < 2^3)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  let P := model.law hd (interiorJ hv)
  have he : P.a = a v := quiet v
  have hl := P.floor ha he.ge
  change centerMass m v ≤ bayesRisk P.tab
  refine le_trans ?_ hl
  have hx : √(a v*b v)*√(b v/a v) = b v := by
    rw [← sqrt_mul (by positivity),show a v*b v*(b v/a v) = b v^2 by field_simp,
      sqrt_sq hb.le]
  have h0 : (2:ℝ)^(2*m+1)/((2*m+1:ℕ)+1:ℝ) ≤ Nrows m := by
    rw [div_le_iff₀ (by positivity),mul_comm (Nrows m)]
    push_cast
    convert central_lower m using 2
    ring
  rw [centerMass,mul_pow,pow_succ (√_),pow_mul,sq_sqrt (by positivity),mul_pow]
  calc
    _ = (2:ℝ)^(2*m+1)/((2*m+1:ℕ)+1:ℝ) * (b v)^(m+1) * a v^m := by
      rw [pow_succ (b v)]
      linear_combination (2:ℝ)^(2*m+1)/((2*m+1:ℕ)+1:ℝ) * b v^m * a v^m * hx
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h0 (pow_le_pow_left₀ hb.le
      (by linarith : b v ≤ 0.03) _) (by positivity) (rows_pos _).le) (by positivity)

theorem oracle_floor (hv : v ∈ J) (hm : 1 ≤ m) :
    0.17*(0.313:ℝ)^(2*m+1)/((2*m+1:ℕ)+1:ℝ) ≤ optRisk m v := by
  obtain ⟨⟨al,au⟩,⟨bl,_⟩,_⟩ := ranges hv
  have ha : 0 < a v := by linarith
  have hb : 0 < b v := by linarith
  have h1 : 0.313 ≤ 2*√(a v*b v) := by
    have hx : 0.1565 ≤ √(a v*b v) := le_sqrt_of_sq_le (by nlinarith)
    linarith
  have h2 : 0.17 ≤ √(b v/a v) :=
    le_sqrt_of_sq_le ((le_div_iff₀ ha).mpr (by linarith))
  rw [mul_comm (0.17:ℝ),mul_div_right_comm]
  exact (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h1 _)
    (by positivity)) h2 (by norm_num) (by positivity)).trans (center_floor hv hm)

end
end RenewalQEC.Distance.TwoRecords.Words
