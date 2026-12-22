import RenewalQEC.GSparse

/-! # G.5. Bulk flags, measured words and the two marginal bounds used in P6 -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset SuppG
variable {X Y : Type} [Fintype X] [Fintype Y] {a C d t : ℝ} {n : ℕ}

/-- The first two coordinates are cumulative bits, and the third is measured. -/
def measured (p v r : ℝ) (z : Site 2) :=
  (1-r)*source 2 p v z + r*source 2 p v (z.1,!z.2)

theorem measured_zero (p r : ℝ) :
    measured p 0.03 r (flat 2 false,false) = 1-bulk p r := by
  simp [measured,source,renewal,site,single,bulk]
  ring

theorem measured_one (p v r : ℝ) : ∑ z, measured p v r z = 1 := by
  let e := (show Function.Involutive (fun z : Site 2 => (z.1,!z.2)) by
    intro z; simp).toPerm
  have h : (∑ z : Site 2, source 2 p v (z.1,!z.2)) = ∑ z, source 2 p v z :=
    Equiv.sum_comp e (source 2 p v)
  simp only [measured,sum_add_distrib,← mul_sum,h,source_one (by decide : 0 < 2)]
  ring

def flag (z : Site 2) := decide (z ≠ (flat 2 false,false))

theorem measured_flag (p r : ℝ) (f : Bool → ℝ) :
    ∑ z, measured p 0.03 r z*f (flag z) = ∑ b, bern (bulk p r) b*f b := by
  let z₀ : Site 2 := (flat 2 false,false)
  have he (z : Site 2) : measured p 0.03 r z*f (flag z) =
      measured p 0.03 r z*f true +
      (if z₀ = z then measured p 0.03 r z₀*(f false-f true) else 0) := by
    by_cases h : z₀ = z
    · subst z; simp [flag,z₀]; ring
    · rw [if_neg h]
      simp [flag,show z ≠ (flat 2 false,false) from Ne.symm h]
  simp only [he,sum_add_distrib,← sum_mul,measured_one,sum_ite_eq,mem_univ,ite_true,z₀,
    measured_zero,Fintype.sum_bool,bern,Bool.false_eq_true,if_false]
  ring

/-- X indexes paired histories at fixed record y. The equality asks only
for the unconditional marginal of the flags after averaging by P. -/
def marginal (P : Y → ℝ) (K : Y → X → ℝ) (z : Y × X → Fin n → Bool) (a : ℝ) :=
  ∀ f : (Fin n → Bool) → ℝ,
    (∑ y, ∑ x, P y*K y x*f (z (y,x))) = ∑ b, iidMass (bern a) b*f b

def joint (P Q : Y → ℝ) (K : Y → X → ℝ) (t : ℝ) (u : Y × X) :=
  weight t (P u.1) (Q u.1)*K u.1 u.2 / moment P Q t

theorem joint_cap {P Q : Y → ℝ} {K : Y → X → ℝ} {z : Y × X → Fin n → Bool}
    (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y) (hk : ∀ y x, 0 ≤ K y x)
    (hc : 0 ≤ C*d) (ht : t ∈ Set.Icc (0:ℝ) 1) (h : ∀ y, Q y ≤ exp (C*d)*P y)
    (hl : exp (-(C*d)) ≤ moment P Q t) (hm : marginal P K z a)
    (f : (Fin n → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ u, joint P Q K t u*f (z u) ≤ exp (2*C*d)*∑ x, iidMass (bern a) x*f x := by
  have hu := tilted_mean hp hq hc ht h hl (fun y => ∑ x, K y x*f (z (y,x)))
    (fun y => sum_nonneg fun _ _ => mul_nonneg (hk _ _) (hf _))
  rw [Fintype.sum_prod_type,← hm f,mul_assoc 2 C d]
  simp only [joint,div_mul_eq_mul_div,← sum_div,mul_sum,← mul_assoc] at hu ⊢
  exact hu

omit [Fintype X] in
theorem joint_swap (P Q : Y → ℝ) (K : Y → X → ℝ) (t : ℝ) :
    joint P Q K t = joint Q P K (1-t) := by
  funext u
  simp only [joint,weight,moment,sub_sub_cancel]
  simp only [mul_comm (Q _ ^ (1-t))]

theorem coupled_P6 {P Q : Y → ℝ} {K : Y → X → ℝ} {s L k : ℕ} {I : Type} [Fintype I]
    (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y) (hk : ∀ y x, 0 ≤ K y x)
    (h1 : ∑ y, P y = 1) (h2 : ∑ y, Q y = 1)
    (hd : 0 ≤ C*d) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ y, P y ≤ exp (C*d)*Q y) (hu : ∀ y, Q y ≤ exp (C*d)*P y)
    (ha : 0 < a) (hh : a < 1/2)
    (E : Y × X → Prop) [DecidablePred E] (z w : I → Y × X → Fin (L*k) → Bool)
    (hE : ∀ u, E u → ∃ i, ∀ j, z i u j = true ∨ w i u j = true)
    (hc : (Fintype.card I:ℝ) ≤ 8^(4*s)*(100*(L:ℝ)^2*3^L)^k)
    (hz : ∀ i, marginal P K (z i) a) (hw : ∀ i, marginal Q K (w i) a) :
    (∑ u, if E u then joint P Q K t u else 0) ≤
      2*exp (2*C*d)*8^(4*s)*(100*(L:ℝ)^2*(6*√(a*(1-a)))^L)^k := by
  have low (x y : ℝ) (h : y ≤ exp (C*d)*x) : exp (-(C*d))*y ≤ x := by
    rw [exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos _),mul_comm]; exact h
  have h := (P2 hp hq h1 h2 hd (fun y => low _ _ (hu y)) ht).1
  have ht' : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have h' := (P2 hq hp h2 h1 hd (fun y => low _ _ (hl y)) ht').1
  have hn (u) : 0 ≤ joint P Q K t u :=
    div_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg (hp _) _) (rpow_nonneg (hq _) _))
      (hk _ _)) ((exp_pos _).le.trans h)
  refine P6 ha hh _ hn E z w hE hc (fun i => joint_cap hp hq hk hd ht hu h (hz i)) ?_
  rw [joint_swap]
  exact fun i => joint_cap hq hp hk hd ht' hl h' (hw i)

end
end RenewalQEC.Distance.Surface
