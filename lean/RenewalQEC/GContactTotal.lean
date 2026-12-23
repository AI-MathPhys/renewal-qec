import RenewalQEC.GContactLocal

/-! # G.5. Product cost of ordinary contacts and the exceptional endpoints -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

theorem touched {a b : Mask 2 → ℝ} (ha : Prob a) (hb : Prob b) :
    ∑ s, hitAffinity a b s*toll q true s ≤ 4 := by
  refine (sum_le_sum (s := univ) (f := fun s => hitAffinity a b s*toll q true s)
    (g := fun _ => (1:ℝ)) fun i _ => ?_).trans_eq ?_
  · simpa [toll] using affinity_unit ha hb i
  simp [Mask]

theorem toll_cost {n : ℕ} (q : ℝ) (u : ℕ → Bool) (s : Fin n → Mask 2) :
    ∏ i, toll q (u i.val || u (i.val+1)) (s i) =
      (Surface.bridge q ^ Line.unpaid u s)⁻¹ := by
  rw [Line.unpaid,← inv_pow,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  have he : flat 2 false = 0 := rfl
  rw [he]
  cases u i.val <;> cases u (i.val+1) <;> by_cases h : s i = 0 <;> simp [toll,h]

def localFactor (p q : ℝ) := 1+15*√p/Surface.bridge q

theorem localFactor_one (p : ℝ) (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) : 1 ≤ localFactor p q :=
  le_add_of_nonneg_right (div_nonneg (by positivity) (Line.bridge_range hq).1.le)

theorem product_charge {n : ℕ} (h : Params p v q r) (hp : p ≤ 1/16)
    (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (u : ℕ → Bool) (B : Finset (Fin n)) (hB : B.card ≤ 2*m)
    (a b : Fin n → Mask 2 → ℝ) (ha : ∀ i, Prob (a i)) (hb : ∀ i, Prob (b i))
    (h1 : ∀ i ∈ B, (u i.val || u (i.val+1)) = true)
    (h2 : ∀ i ∉ B, a i = pairMask p r ∧ b i = pairMask p r) :
    ∑ s : Fin n → Mask 2, (∏ i, hitAffinity (a i) (b i) (s i)) /
      Surface.bridge q^Line.unpaid u s ≤ localFactor p q ^ n * 16^m := by
  have hl := localFactor_one p hq
  simp only [div_eq_mul_inv,← toll_cost,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : Fin n => fun t =>
    hitAffinity (a i) (b i) t*toll q (u i.val || u (i.val+1)) t)]
  refine le_trans (b := ∏ i, localFactor p q*(if i ∈ B then 4 else 1)) ?_ ?_
  · refine prod_le_prod (fun i _ => sum_nonneg fun _ _ =>
      mul_nonneg (sum_nonneg fun _ _ => sqrt_nonneg _) (toll_nn hq _ _)) ?_
    intro i _
    by_cases hi : i ∈ B
    · rw [if_pos hi,h1 i hi]
      exact (touched (ha i) (hb i)).trans (le_mul_of_one_le_left (by norm_num) hl)
    obtain ⟨ha',hb'⟩ := h2 i hi
    rw [if_neg hi,mul_one,ha',hb']
    exact untouched (pair_prob h) (pair_bad h) ⟨h.bulk.1.le,hp⟩ hq _
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← prod_filter]
  have he : (univ.filter fun i => i ∈ B) = B := by ext; simp
  rw [he,prod_const]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hl) _)
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hB).trans_eq ?_
  rw [pow_mul]; norm_num

end
end RenewalQEC.Distance.Surface.Square.Column
