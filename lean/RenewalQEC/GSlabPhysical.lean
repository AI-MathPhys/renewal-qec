import RenewalQEC.GSlabTail
import RenewalQEC.GStability

/-! # G.2. Joint tail on the physical tilted family, uniformly on compact sets -/
namespace RenewalQEC.Distance.Law
noncomputable section
open Interval Real Finset SuppG
variable {K m : ℕ} {p r : ℝ} (P Q : Law K m p)

theorem slab_tail (t : Bool) (hr : 0 < r)
    (hx : r ≤ P.a * (√Q.b / √Q.a)) (hy : r ≤ P.c * (√Q.b / √Q.c))
    (hsep : 2*√Q.c ≤ √Q.a) (d : ℕ) (hd : 0 < d) :
    ∀ b q : ℝ, 0 ≤ q →
      Slab.mass (P.nu Q t) (Q.oddsRoot t) b q d ≤
        (64*exp 2*P.tiltSum Q/r)/√(d:ℝ) * exp (-(q^2/1024)) := by
  intro b q hq
  have hm := P.tilt_pos Q
  have ha (i) : 0 ≤ P.nu Q t i := div_nonneg (P.tilted_pos Q t i).le hm.le
  have hn : ∑ i, P.nu Q t i = 1 := by
    simp only [nu,← sum_div,P.tilted_sum Q,div_self hm.ne']
  have hs : Concentrated (P.nu Q t) (Q.oddsRoot t) (r/P.tiltSum Q) 1 := by
    intro u hu n
    have he (z : Words n) : wt (P.nu Q t) z = wt (P.tilted Q t) z/(P.tiltSum Q)^n := by
      simp [wt,nu,prod_div_distrib]
    simp only [he,div_mul_eq_mul_div,← sum_div,one_pow,mul_one]
    have hh := (P.atom_concentration Q t hr hx hy hsep).1 hu n
    rw [pow_succ] at hh
    field_simp
    linarith
  refine (Slab.gaussian ha hn (Q.root_pos t) hs (div_pos hr hm) hq b hd).trans_eq ?_
  rw [div_div_eq_mul_div]

end
end RenewalQEC.Distance.Law

namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter SuppG
variable {K : ℕ} {p : ℝ} {J : Set ℝ}

theorem Model.slab_tail (G : Model K p) (hc : IsCompact J) (hj : J ⊆ Set.Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃m : ℕ⦄ (hd : (K:ℝ)+1 < 2^(2*m+1)),
      ∀ v, ∀ hv : v ∈ J, ∀ w, ∀ hw : w ∈ J, ∀ t : Bool, ∀ d : ℕ, 0 < d →
      ∀ b q : ℝ, 0 ≤ q →
      let P := G.law hd (hj hv)
      let Q := G.law hd (hj hw)
      Slab.mass (P.nu Q t) (Q.oddsRoot t) b q d ≤
        C/√(d:ℝ) * exp (-(q^2/1024)) := by
  rcases J.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨e,he,he',hb⟩ := G.compact_box hc hj hne
  refine ⟨64*exp 2*(4/√e)/e^2,by positivity,?_⟩
  intro m hd v hv w hw t d hd' b q hq
  let P := G.law hd (hj hv)
  let Q := G.law hd (hj hw)
  have h := hb hd v hv
  have k := hb hd w hw
  have hr := h.reserve k
  apply (P.slab_tail Q t (pow_pos he 2) hr.1 hr.2 k.sep d hd' b q hq).trans
  have hm : P.tiltSum Q ≤ 4/√e := by
    have h1 (z : Boundary) : P.tilted Q t z ≤ 1/√e := by
      have hh : 0 < Q.oddsRoot t (toggle t z) := Q.root_pos _ _
      refine (mul_le_of_le_one_left hh.le (h.high z)).trans ?_
      change √(Q.atoms (toggle t z))/√(Q.atoms (toggle t (toggle t z))) ≤ _
      exact div_le_div₀ zero_le_one (sqrt_le_one.mpr (k.high _))
        (sqrt_pos.mpr he) (sqrt_le_sqrt (k.low _))
    rw [← P.tilted_sum Q t]
    exact (sum_le_sum fun i _ => h1 i).trans_eq (by simp [Boundary]; ring)
  gcongr

end
end RenewalQEC.Distance.Interval
