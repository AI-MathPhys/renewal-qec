import RenewalQEC.GEntropyGap
import RenewalQEC.GProbeSplit

/-! # G.1. The two-sided entropy argument at the optimizing tilt -/
namespace RenewalQEC.Distance.SuppG.Entropy
noncomputable section
open Real Finset
variable {X : Type} [Fintype X] {μ A C F : X → ℝ} {t : ℝ}

open Interval
variable {K : ℕ} {p v w : ℝ}

theorem both_laws (G : Model K p) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hne : v ≠ w) (hb : 1 ≤ pairBase K p v w) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, Z K p v w t = pairBase K p v w ∧
      let ν := normal (mix (SuppG.A K p v) (SuppG.A K p w ∘ toggle true) t)
      let ν' := normal (mix (SuppG.A K p w) (SuppG.A K p v ∘ toggle true) (1-t))
      ν' = ν ∘ toggle true ∧
      J ν (SuppG.A K p v) = pairBase K p v w ∧
      J ν' (SuppG.A K p w) = pairBase K p v w ∧
      ∀ s, J ν (SuppG.A K p v ∘ toggle s) < pairBase K p v w ∧
        J ν' (SuppG.A K p w ∘ toggle s) < pairBase K p v w := by
  obtain ⟨t,ht,he,hm⟩ := pair_min G hv hw
  refine ⟨t,ht,he,?_⟩
  intro ν ν'
  have ht' : 1-t ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have he' := (Z_reverse K p v w t).trans he
  have hm' (u) (hu : u ∈ Set.Icc (0:ℝ) 1) : Z K p w v (1-t) ≤ Z K p w v u := by
    rw [Z_reverse,← Z_reverse K p w v u]
    exact hm _ ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  have h1 := hb.trans_eq he.symm
  have h2 := hb.trans_eq he'.symm
  have hl : J ν (SuppG.A K p v) = pairBase K p v w :=
    (optimal (posA G hv) (fun i => posA G hw (toggle true i)) ht hm
      (zero_lt_one.trans_le h1)).1.trans he
  have hr : J ν' (SuppG.A K p w) = pairBase K p v w :=
    (optimal (posA G hw) (fun i => posA G hv (toggle true i)) ht' hm'
      (zero_lt_one.trans_le h2)).1.trans he'
  refine ⟨?_,hl,hr,fun s => ⟨(physical_gap G hv hw hne ht hm h1 s).trans_eq hl,
    (physical_gap G hw hv hne.symm ht' hm' h2 s).trans_eq hr⟩⟩
  funext i
  change (SuppG.A K p w i)^(1-t)*(SuppG.A K p v (toggle true i))^(1-(1-t)) /
    Z K p w v (1-t) = (SuppG.A K p v (toggle true i))^t *
      (SuppG.A K p w (toggle true (toggle true i)))^(1-t) / Z K p v w t
  rw [Z_reverse,Law.twice,sub_sub_cancel,mul_comm]

end
end RenewalQEC.Distance.SuppG.Entropy
