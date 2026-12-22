import RenewalQEC.GChannel

/-! # G.5. Finite overlap and finite-height comparison estimates -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset SuppG
variable {X : Type} [Fintype X] {μ S : X → ℝ} {t m σ : ℝ}

/-- The endpoint cases use the one-sided signs of the tilt mean. -/
theorem loss_bound (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hl : 0 ≤ (1-t)*m) (hr : 0 ≤ -t*m) (x : ℝ) :
    -|x-m| ≤ loss t x := by
  have h1 := neg_abs_le (x-m)
  have h2 := le_abs_self (x-m)
  unfold loss
  exact le_min (by nlinarith [ht.1,ht.2,abs_nonneg (x-m),
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2)])
    (by nlinarith [ht.1,ht.2,abs_nonneg (x-m),mul_le_mul_of_nonneg_left h2 ht.1])

theorem deviation (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1) (hs : 0 ≤ σ)
    (hv : ∑ i, μ i*(S i-m)^2 ≤ σ^2) : ∑ i, μ i*|S i-m| ≤ σ := by
  let a := ∑ i, μ i*|S i-m|
  have hv' : 0 ≤ ∑ i, μ i*(|S i-m|-a)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have he (i : X) : μ i*(|S i-m|-a)^2 =
      μ i*(S i-m)^2 - 2*a*(μ i*|S i-m|)+a^2*μ i := by
    rw [sub_sq,sq_abs]; ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,hn] at hv'
  apply le_of_sq_le_sq _ hs
  change a^2 ≤ _
  change 0 ≤ _ - 2*a*a + a^2*1 at hv'
  linarith

theorem block_floor {a b : X → ℝ} {Z : ℝ}
    (h : Tilt a b μ S Z t) (hp : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hl : 0 ≤ (1-t)*m) (hr : 0 ≤ -t*m)
    (hs : 0 ≤ σ) (hv : ∑ i, μ i*(S i-m)^2 ≤ σ^2) :
    Z*exp (-σ) ≤ ∑ i, min (a i) (b i) := by
  have hz := h.base
  have hx (i : X) : Z*exp (-σ)*μ i*(1+σ-|S i-m|) ≤ min (a i) (b i) := by
    have hu : 1+σ-|S i-m| ≤ exp (σ-|S i-m|) := by linarith [add_one_le_exp (σ-|S i-m|)]
    have hh := mul_le_mul_of_nonneg_left hu (mul_nonneg
      (mul_nonneg hz.le (exp_pos (-σ)).le) (hp i))
    rw [h.left,h.right,← mul_min_of_nonneg _ _ (mul_nonneg hz.le (hp i)),
      ← exp_strictMono.monotone.map_min]
    refine hh.trans ?_
    rw [mul_right_comm Z, mul_assoc,← exp_add,show -σ+(σ-|S i-m|) = -|S i-m| by ring]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (loss_bound ht hl hr _)) (mul_nonneg hz.le (hp i))
  refine le_trans ?_ (sum_le_sum fun i _ => hx i)
  simp only [mul_assoc,mul_sub,← mul_sum,sum_sub_distrib,← sum_mul,hn,one_mul]
  have hu := deviation hp hn hs hv
  nlinarith [mul_le_mul_of_nonneg_left hu (mul_nonneg hz.le (exp_pos (-σ)).le)]

/-- P7 follows by covering the successful mass. Overlap of the events
does not require independence or a fixed choice of cut. -/
theorem P7 {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (A : X → Prop) [DecidablePred A]
    {I : Type} [Fintype I] (C : I → X → Prop) [∀ i, DecidablePred (C i)]
    {d g : ℝ} (hs : ∀ x, A x → ∃ i, C i x)
    (ht : (∑ x, if A x then 0 else p x) ≤ exp (-d)*(∑ x, p x))
    (hb : ∀ i, (∑ x, if C i x then p x else 0) ≤ exp g) :
    (1-exp (-d))*(∑ x, p x) ≤ (Fintype.card I:ℝ)*exp g := by
  have hi (x : X) : p x ≤ (if A x then 0 else p x) + ∑ i, if C i x then p x else 0 := by
    have h0 (i : I) (_ : i ∈ univ) : 0 ≤ if C i x then p x else 0 := by split <;> simp [hp x]
    by_cases h : A x
    · obtain ⟨i,hc⟩ := hs x h
      rw [if_pos h,zero_add]
      exact (if_pos hc : (if C i x then p x else 0) = p x).ge.trans (single_le_sum h0 (mem_univ i))
    · rw [if_neg h]; exact le_add_of_nonneg_right (sum_nonneg h0)
  have hh := sum_le_sum (s := univ) fun x _ => hi x
  rw [sum_add_distrib,sum_comm (s := univ) (t := univ) (f := fun x i => if C i x then p x else 0)] at hh
  have hu := sum_le_sum (s := univ) fun i _ => hb i
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  linarith

theorem height_correction {d n g G C J H : ℝ} (hd : 1 ≤ d) (hn : d-2*√d ≤ n)
    (hg : g ≤ G) (hg0 : G ≤ 0) (hc : -C ≤ G) (hn' : 0 ≤ n)
    (hj : 0 < J) (hh : 0 < H) (h : (1-exp (-d))*H ≤ J*exp (n*g)) :
    log H/d ≤ G + (log J + log 2 + 2*C*√d)/d := by
  have hp : 0 < d := by linarith
  have he : exp (-d) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp d]
  have h1 : H ≤ 2*(J*exp (n*g)) := by nlinarith
  have h2 := log_le_log hh h1
  rw [log_mul (by norm_num) (by positivity),log_mul hj.ne' (exp_pos _).ne',log_exp] at h2
  have h3 : n*g ≤ d*G + 2*C*√d := by
    nlinarith [mul_le_mul_of_nonneg_left hg hn',mul_le_mul_of_nonpos_right hn hg0,
        mul_le_mul_of_nonneg_right hc (sqrt_nonneg d)]
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith

end
end RenewalQEC.Distance.Surface
