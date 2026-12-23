import RenewalQEC.GContactAffinity

/-! # G.5. The two-site contact law and the contact sum for each path assignment -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

def pairMask (p r : ℝ) (s : Mask 2) :=
  ∑ z : Site 2 × Site 2, if z.1.1 + z.2.1 = s then
    measured p 0.03 r z.1 * measured p 0.03 r z.2 else 0

theorem pair_prob (h : Params p v q r) : Prob (pairMask p r) := by
  have hp := measured_nonneg h.bulk h.late
  refine ⟨fun s => sum_nonneg fun _ _ => ite_nonneg (mul_nonneg (hp _) (hp _)) le_rfl,?_⟩
  unfold pairMask
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,measured_one,mul_one]

theorem pair_bad (h : Params p v q r) : 1-pairMask p r 0 ≤ 4*p := by
  let f (x : Bool × Bool) : Site 2 × Site 2 :=
    ((flat 2 false,x.1),(flat 2 false,x.2))
  let g (z : Site 2 × Site 2) := if z.1.1 + z.2.1 = 0 then
    measured p 0.03 r z.1 * measured p 0.03 r z.2 else 0
  have hi : Function.Injective f := fun _ _ e => Prod.ext
    (congrArg (fun z : Site 2 × Site 2 => z.1.2) e) (congrArg (fun z : Site 2 × Site 2 => z.2.2) e)
  have he : (1-2*p)^2 = ∑ x, g (f x) := by
    have h0 : flat 2 false + flat 2 false = 0 := by funext i; rfl
    rw [sq,Fintype.sum_prod_type]
    simp only [g,f,h0,ite_true,← mul_sum,← sum_mul,early_zero]
  have hp := measured_nonneg h.bulk h.late
  have hh : (1-2*p)^2 ≤ pairMask p r 0 := by
    rw [he,← sum_image hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      ite_nonneg (mul_nonneg (hp _) (hp _)) le_rfl
  nlinarith [sq_nonneg p]

def toll (q : ℝ) (free : Bool) (s : Mask 2) :=
  if free = false ∧ s ≠ 0 then (Surface.bridge q)⁻¹ else 1

theorem toll_nn (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (f : Bool) (s : Mask 2) :
    0 ≤ toll q f s := ite_nonneg (inv_nonneg.mpr (Line.bridge_range hq).1.le) zero_le_one

theorem untouched {a : Mask 2 → ℝ} (ha : Prob a) (h : 1-a 0 ≤ 4*p)
    (hp : p ∈ Set.Icc (0:ℝ) (1/16)) (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (f : Bool) :
    ∑ s, hitAffinity a a s*toll q f s ≤ 1+15*√p/Surface.bridge q := by
  have hb := Line.bridge_range hq
  let c := 5*√p/Surface.bridge q
  have hs (s : Mask 2) : hitAffinity a a s*toll q f s ≤ if s = 0 then 1 else c := by
    by_cases he : s = 0
    · simpa [toll,he] using affinity_unit ha ha 0
    rw [if_neg he]
    have ht : toll q f s ≤ (Surface.bridge q)⁻¹ := by
      unfold toll; split
      · exact le_rfl
      exact (one_le_inv₀ hb.1).mpr hb.2
    rw [show c = 5*√p*(Surface.bridge q)⁻¹ from div_eq_mul_inv _ _]
    exact mul_le_mul (shift_charge ha h hp he) ht (toll_nn hq _ _) (by positivity)
  refine (sum_le_sum (s := univ) fun s _ => hs s).trans_eq ?_
  have hn : Fintype.card (Mask 2) = 4 := by simp [Mask]
  have he (s : Mask 2) : (if s = 0 then 1 else c) = (if s = 0 then 1-c else 0)+c := by
    split <;> ring
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,hn,nsmul_eq_mul,c]
  push_cast
  ring

end
end RenewalQEC.Distance.Surface.Square.Column
