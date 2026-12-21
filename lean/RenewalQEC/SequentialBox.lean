import RenewalQEC.FiniteSampleCertification

/-! # B.3. Invert the five moment bands at radius 1/1250

Work with the squared sign factors. This avoids rounding any square
roots. The radius includes both the sample and the candidate deviation.
-/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NoisyBox

def center (b : Bool) : Fin 5 → ℝ := ![0.09, 16/225, 0.0576, -0.0192,
  if b then 92/1875 else 0.032]

def fLo (b : Bool) : ℝ := if b then 0.868 else 0.646
def fHi (b : Bool) : ℝ := if b then 0.910 else 0.686

structure Box (θ : CertParam 3) (b : Bool) : Prop where
  rate : θ.p ∈ Set.Icc (0.3304:ℝ) 0.3362
  left : θ.qL ∈ Set.Icc (0.044:ℝ) 0.056
  right : θ.qR ∈ Set.Icc (0.095:ℝ) 0.105
  first : θ.ret 1 ∈ Set.Icc (0:ℝ) 0.023
  second : θ.ret 2 - θ.ret 1 ^ 2 ∈ Set.Icc (fLo b) (fHi b)

def near (θ : CertParam 3) (b : Bool) :=
  ∀ i : Fin 5, |forwardMoments 3 θ i - center b i| ≤ 0.0008

theorem ratio_box {r s u v w a b : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/2))
    (ha : a ≤ 1/2) (hs : 0 < s)
    (hu : u ≤ s) (hv : s ≤ v) (e : w = (1-2*r)^2 * s)
    (low : (1-2*b)^2 * v ≤ w) (high : w ≤ (1-2*a)^2 * u) :
    r ∈ Set.Icc a b := by
  have h₁ := le_of_mul_le_mul_right (e.ge.trans (high.trans
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _)))) hs
  have h₂ := le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans (low.trans e.le)) hs
  constructor
  · nlinarith [hr.2]
  · nlinarith [hr.2]

theorem rates {θ : CertParam 3} {b : Bool} (h : θ ∈ paramBox 3) (e : near θ b) :
    θ.p ∈ Set.Icc (0.3304:ℝ) 0.3362 ∧ θ.qL ∈ Set.Icc (0.044:ℝ) 0.056 ∧
    θ.qR ∈ Set.Icc (0.095:ℝ) 0.105 := by
  let l := forwardMoments 3 θ 0
  let r := forwardMoments 3 θ 1
  let c := forwardMoments 3 θ 2
  have hl : |l - 0.09| ≤ 0.0008 := e 0
  have hr : |r - 16/225| ≤ 0.0008 := e 1
  have hc : |c - 0.0576| ≤ 0.0008 := e 2
  rw [abs_le] at hl hr hc
  have lp : 0 < l := by linarith
  have rp : 0 < r := by linarith
  have cp : 0 < c := by linarith
  have el : c = (1-2*θ.qL)^2*r := by norm_num [c,r,forwardMoments]; ring
  have er : c = (1-2*θ.qR)^2*l := by norm_num [c,l,forwardMoments]; ring
  have ep : l*r = (1-2*θ.p)^2*c := by norm_num [l,r,c,forwardMoments]; ring
  refine ⟨?_,?_,?_⟩
  · apply ratio_box h.1 (by norm_num) cp
      (by linarith : 0.0568 ≤ c) (by linarith : c ≤ 0.0584) ep
    · exact le_trans (by norm_num : _ ≤ (0.0892:ℝ)*(16/225-0.0008))
        (mul_le_mul (by linarith) (by linarith) (by norm_num) lp.le)
    · exact le_trans (mul_le_mul (by linarith : l ≤ 0.0908)
        (by linarith : r ≤ 16/225+0.0008) rp.le (by norm_num)) (by norm_num)
  · apply ratio_box h.2.2.1 (by norm_num) rp
      (by linarith : 16/225-0.0008 ≤ r) (by linarith : r ≤ 16/225+0.0008) el <;> linarith
  · apply ratio_box h.2.2.2 (by norm_num) lp
      (by linarith : 0.0892 ≤ l) (by linarith : l ≤ 0.0908) er <;> linarith

theorem enclose {θ : CertParam 3} {b : Bool} (h : θ ∈ paramBox 3) (e : near θ b) :
    Box θ b := by
  obtain ⟨hp,hl,hr⟩ := rates h e
  let c := forwardMoments 3 θ 2
  have hc : |c-0.0576| ≤ 0.0008 := e 2
  have hf : |c * (1 - 4*θ.p + 4*θ.p*θ.ret 1) - -0.0192| ≤ 0.0008 := e 3
  have hg : |c * (1 - 4*θ.p + 4*θ.p*θ.ret 2) -
      (if b then 92/1875 else 0.032)| ≤ 0.0008 := e 4
  rw [abs_le] at hc hf hg
  have hcl : 0.0568 ≤ c := by linarith
  have hcu : c ≤ 0.0584 := by linarith
  have cp : 0 < c := by linarith
  have pp : 0 < θ.p := lt_of_lt_of_le (by norm_num) hp.1
  have hu : 0 ≤ θ.ret 1 := (h.2.1 0 (Set.mem_univ _)).1
  have hf' : θ.ret 1 ≤ 0.023 := by
    have hh : 1 - 4*θ.p + 4*θ.p*θ.ret 1 ≤ -0.315 :=
      le_of_mul_le_mul_left (by linarith) cp
    nlinarith [hp.2]
  refine ⟨hp,hl,hr,⟨hu,hf'⟩,?_⟩
  have sq : θ.ret 1 ^ 2 ≤ 0.023^2 := pow_le_pow_left₀ hu hf' 2
  have hlo : fLo b + 0.023^2 ≤ θ.ret 2 := by
    have hi : 1 - 4*0.3304 + 4*0.3304*(fLo b + 0.023^2) ≤ 1 - 4*θ.p + 4*θ.p*θ.ret 2 := by
      apply le_of_mul_le_mul_left _ cp
      cases b <;> simp only [fLo,Bool.false_eq_true,↓reduceIte] at * <;> linarith
    apply le_of_mul_le_mul_left _ pp
    cases b <;> norm_num [fLo] at hi ⊢ <;> linarith [hp.1]
  have hhi : θ.ret 2 ≤ fHi b := by
    have hi : 1 - 4*θ.p + 4*θ.p*θ.ret 2 ≤ 1 - 4*0.3362 + 4*0.3362*fHi b := by
      apply le_of_mul_le_mul_left _ cp
      cases b <;> simp only [fHi,Bool.false_eq_true,↓reduceIte] at * <;> linarith
    apply le_of_mul_le_mul_left _ pp
    cases b <;> norm_num [fHi] at hi ⊢ <;> linarith [hp.2]
  exact ⟨by linarith,by linarith [sq_nonneg (θ.ret 1)]⟩

end NoisyBox

end
end RenewalQEC.Sequential
