import RenewalQEC.GIntegerScale

/-! # G.4–G.5. Normalize raw row tests with exact integer powers -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Certificate
noncomputable section
open Real Finset
variable {I J : Type} [Fintype J]
variable {a b c d e f x y v w q r : ℝ} {m : ℕ}

theorem dyadic_pow (ha : 0 < a) (hb : 0 < b) (hm : m ≤ 256) :
    Surface.weight ((m:ℝ)/256) a b ^ (256:ℕ) = a^m * b^(256-m) := by
  unfold Surface.weight
  rw [mul_pow,← rpow_mul_natCast ha.le,← rpow_mul_natCast hb.le,
    show (m:ℝ)/256*(↑(256:ℕ):ℝ) = (m:ℝ) by norm_num,
    show (1-(m:ℝ)/256)*(↑(256:ℕ):ℝ) = (↑(256-m:ℕ):ℝ) by push_cast [Nat.cast_sub hm];ring,
    rpow_natCast,rpow_natCast]

def Raw (M : Mesh I J) (m : ℕ) (x y : ℝ) : Prop :=
  ∃ z : I → ℝ, (∀ i, 0 < z i) ∧
    ∀ i, M.graph.step ((m:ℝ)/256) z i / z i ∈ Set.Icc x y

theorem normalized {M : Mesh I J} (ha : 0 < a) (hb : 0 < b) (hm : m ≤ 256)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hl : c^256*(a^m*b^(256-m)) ≤ x^256)
    (hu : y^256 ≤ d^256*(a^m*b^(256-m))) (h : Raw M m x y) :
    Rows M a b ((m:ℝ)/256) c d := by
  have hw := Graph.positive_weight ha hb ((m:ℝ)/256)
  rw [← dyadic_pow ha hb hm,← mul_pow] at hl hu
  have hh1 : c*Surface.weight ((m:ℝ)/256) a b ≤ x := by
    by_contra! hh
    exact hl.not_gt (pow_lt_pow_left₀ hh hx (by decide))
  have hh2 : y ≤ d*Surface.weight ((m:ℝ)/256) a b := by
    by_contra! hh
    exact hu.not_gt (pow_lt_pow_left₀ hh (mul_nonneg hd hw.le) (by decide))
  obtain ⟨z,hz,he⟩ := h
  exact ⟨hc,hd,z,hz,fun i => ⟨hh1.trans (he i).1,(he i).2.trans hh2⟩⟩

theorem decay (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hc : c^2 < d^2*(a*b))
    (h1 : Low v v q r (1/2) a) (h2 : Low w w q r (1/2) b) (h3 : High v w q r c) :
    Decays v w q r d := by
  have he := sqrt_pos.mpr (mul_pos ha hb)
  refine ⟨a,b,c,ha,hb,h1,h2,h3,(div_lt_iff₀ he).mpr ?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos hd he).le
  rwa [mul_pow,sq_sqrt (mul_pos ha hb).le]

end
end RenewalQEC.Distance.Surface.Line.Grid.Certificate
