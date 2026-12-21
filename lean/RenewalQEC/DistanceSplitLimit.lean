import RenewalQEC.DistancePatterns

/-! # F.1. The two leading split masses, including distance three -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ}

def mult (m : ℕ) : ℝ := if m = 1 then 2 else 1

def splitAt (K : ℕ) (R : Finset (Places m)) (j : Places m) (t : Bool) :=
  mixed R j (flat K t) (flat K (!t))

def weightAt (x : Pattern K m) (d : Bool) (p v : ℝ) :=
  experiment (source K p v) 0 (2*m) (clean x) (d ^^ label x) / p^(m+1)

theorem split_coeff (hk : 0 < K) (hm : 0 < m)
    {R : Finset (Places m)} (hr : R.card = m+1)
    {j : Places m} (hj : j ∈ R) (t : Bool)
    {v : ℝ → ℝ} {w : ℝ} (hv : Tendsto v (𝓝[>] 0) (𝓝 w)) :
    let x := splitAt K R j t
    Tendsto (fun p => weightAt x false p (v p)) (𝓝[>] 0) (𝓝 ((1-w)^(m+1))) ∧
    Tendsto (fun p => weightAt x true p (v p)) (𝓝[>] 0)
      (𝓝 ((1-w)^m * (mult m * w))) := by
  let a (p : ℝ) := 1-K*p-p*(1-v p)
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hb := hv.const_sub 1
  have hc := hp.mul hv
  have ha := ((hp.const_mul (K:ℝ)).const_sub 1).sub (hp.mul hb)
  simp only [mul_zero,zero_mul,sub_zero] at ha hc
  have hh : Tendsto a (𝓝[>] 0) (𝓝 1) := ha
  constructor
  · have hl := (hb.pow (m+1)).mul ((hh.pow m).add (hc.pow m))
    simp only [one_pow,zero_pow hm.ne',add_zero,mul_one] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p h
    have h0 : 0 < p := h
    simp only [weightAt,Bool.false_xor,source,renewal,splitAt,
      (mixed_scores hk hm R hr j hj t (a p) (p*(1-v p)) (p*v p) p).1,a,mul_pow]
    field_simp
  · have hl := (hb.pow m).mul ((hh.mul ((hp.pow (m-1)).mul (hv.pow m))).add ((hh.pow m).mul hv))
    have he : (1:ℝ) * (0^(m-1)*w^m) + 1^m*w = mult m*w := by
      by_cases h : m = 1
      · simp [h,mult]; ring
      · simp [mult,h,zero_pow (show m-1 ≠ 0 by omega)]
    rw [he] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p h
    have h0 : 0 < p := h
    simp only [weightAt,Bool.true_xor,source,renewal,splitAt,
      (mixed_scores hk hm R hr j hj t (a p) (p*(1-v p)) (p*v p) p).2,a,mul_pow]
    have he' : p^m = p^(m-1)*p := by rw [← pow_succ,Nat.sub_add_cancel hm]
    rw [pow_succ,he']
    field_simp

theorem split_AB (hk : 0 < K) (hm : 0 < m)
    {R : Finset (Places m)} (hr : R.card = m+1)
    {j : Places m} (hj : j ∈ R) (t : Bool) :
    let x := splitAt K R j t
    Tendsto (fun p => weightAt x false p p) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun p => weightAt x true p p) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun p => weightAt x false p (3/4)) (𝓝[>] 0) (𝓝 ((1/4)^(m+1))) ∧
    Tendsto (fun p => weightAt x true p (3/4)) (𝓝[>] 0) (𝓝 (3*mult m*(1/4)^(m+1))) := by
  have h := split_coeff hk hm hr hj t (v := fun p => p) (w := 0)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have g := split_coeff hk hm hr hj t (v := fun _ => 3/4) tendsto_const_nhds
  simp only [sub_zero,one_pow,mul_zero] at h
  rw [show (1:ℝ)-3/4 = 1/4 by norm_num,
    show (1/4:ℝ)^m * (mult m*(3/4)) = 3*mult m*(1/4)^(m+1) by rw [pow_succ]; ring] at g
  exact ⟨h.1,h.2,g⟩


end
end RenewalQEC.Distance
