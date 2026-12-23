import RenewalQEC.GLineCut

/-! # G.4. Two-sided moment comparison across a cut -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}

theorem power_mono {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a ≤ c) (hd : b ≤ d) (ht : t ∈ rangeT) :
    Surface.weight t a b ≤ Surface.weight t c d := by
  have hh : t ∈ Set.Icc (0:ℝ) 1 := ht
  exact mul_le_mul (rpow_le_rpow ha hc hh.1) (rpow_le_rpow hb hd (sub_nonneg.mpr hh.2))
    (rpow_nonneg hb _) (rpow_nonneg (ha.trans hc) _)

theorem word_cut (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT)
    (z : Word n) (y : Word k) :
    let A := ((F v q r z)^t*(F w q r (flip z))^(1-t))*((F v q r y)^t*(F w q r (flip y))^(1-t))
    Surface.weight t (F v q r (Fin.append z y)) (F w q r (flip (Fin.append z y))) ∈
      Set.Icc (4*q^2*A) (4*(1-q)^2*A) := by
  dsimp only
  have ha := mul_pos (F_pos hv z) (F_pos hv y)
  have hb := mul_pos (F_pos hw (flip z)) (F_pos hw (flip y))
  have h1 := F_cut hv z y
  have h2 := F_cut hw (flip z) (flip y)
  rw [← merge_power hv hw,flip_append,← Match.scale_weight ht
    (show 0 ≤ 4*q^2 by positivity) ha.le hb.le,← Match.scale_weight ht
    (show 0 ≤ 4*(1-q)^2 by positivity) ha.le hb.le]
  exact ⟨power_mono (by positivity) (by positivity) h1.1 h2.1 ht,
    power_mono (F_pos hv _).le (F_pos hw _).le h1.2 h2.2 ht⟩

theorem H_cut (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT) (n k : ℕ) :
    H (n+k) v w q r t ∈ Set.Icc (4*q^2*(H n v w q r t*H k v w q r t))
      (4*(1-q)^2*(H n v w q r t*H k v w q r t)) := by
  unfold H
  rw [← (join n k).sum_comp (fun z : Word (n+k) => (F v q r z)^t*(F w q r (flip z))^(1-t)),
    Fintype.sum_prod_type,sum_mul_sum]
  simp only [mul_sum]
  constructor
  · exact sum_le_sum fun z _ => sum_le_sum fun y _ => (word_cut hv hw ht z y).1
  exact sum_le_sum fun z _ => sum_le_sum fun y _ => (word_cut hv hw ht z y).2

end
end RenewalQEC.Distance.Surface.Line
