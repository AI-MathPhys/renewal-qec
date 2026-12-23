import RenewalQEC.GCertMoment

/-! # G.4–G.5. From one-sided integer moments to the physical inequalities -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
noncomputable section
open Real Finset Lattice
open scoped Classical

variable {P T : Data} {V W Q R : ℕ} {u : Bool} (h : Ready P R)
variable {i : Fin P.size} {s : Symbol} {j : Fin 3}

theorem minor (hV : V ≤ 1000) (hQ : 0 < Q) (hm : allMom P V Q R false = true) :
    Minor (table h) (V/1000) (1/Q) (1/R) := by
  intro i s k
  by_cases hk : k ∈ Set.range masks
  · obtain ⟨j,rfl⟩ := hk
    have hl : lowerOK P V Q R i (code s) j = true := moment hm i s j
    have hle := Nat.ble_eq.mp hl
    have hh : (base Q R : ℝ) * sum4 (P.wt i (code s)) * mom P i (code s) j 4 ≤
        (num P V Q R i (code s) j:ℝ) * (P.D:ℝ)^2 := by exact_mod_cast hle
    rw [update h hV hQ,prob_sum h,avg_eq h]
    have hb := beta hQ R
    have hd := h.hd
    have hn := h.hn
    field_simp
    linarith only [hh]
  rw [forward_missing _ _ _ _ _ _ hk]
  simp only [avg,table,vector_off _ _ hk,mul_zero,sum_const_zero,le_refl]

theorem major (hV : V ≤ 1000) (hQ : 0 < Q) (hm : allMom P V Q R true = true) :
    Major (table h) (V/1000) (1/Q) (1/R) := by
  intro i s k
  by_cases hk : k ∈ Set.range masks
  · obtain ⟨j,rfl⟩ := hk
    have hl : upperOK P V Q R i (code s) j = true := moment hm i s j
    have hle := Nat.ble_eq.mp hl
    have hh : (num P V Q R i (code s) j:ℝ) * (P.D:ℝ)^2 ≤
        (base Q R : ℝ) * (mom P i (code s) j 2:ℝ)^2 := by exact_mod_cast hle
    rw [update h hV hQ,root_eq h]
    have hb := beta hQ R
    have hd := h.hd
    have hn := h.hn
    field_simp
    linarith only [hh]
  rw [forward_missing _ _ _ _ _ _ hk]
  exact sq_nonneg _


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
