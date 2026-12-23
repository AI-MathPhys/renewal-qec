import RenewalQEC.GSlabPhysical

/-! # G.2. Exact mean gap against the other two translates -/
namespace RenewalQEC.Distance.SuppG.Margin
noncomputable section
open Real Finset Interval
variable {K m d : ℕ} {p e v w x y : ℝ} {P Q : Law K m p}


def remaining (t u : Bool) (i : Boundary) := if u then jointFlip i else toggle (!t) i

def meanGap (P : Law K m p) :=
  (√P.a-√P.c)/(2*(√P.a+√P.c))*log (P.a/P.c)

theorem mean_positive (P : Law K m p) : 0 < meanGap P := by
  have h : P.c < P.a := by linarith [P.hc',P.ha,P.hp]
  have ha := P.posA
  exact mul_pos (div_pos (sub_pos.mpr (sqrt_lt_sqrt P.hc.le h)) (by positivity))
    (log_pos ((lt_div_iff₀ P.hc).mpr (by simpa)))

theorem mean_exact (P : Law K m p) (t u : Bool) :
    (∑ i, P.sym t i * log (P.atoms i/P.atoms (remaining t u i))) = meanGap P := by
  have ha := P.posA
  have hb := P.hb
  have hc := P.hc
  have he := P.aff_pos
  have h1 : ∀ i j, log (P.atoms i/P.atoms j) = log (P.atoms i)-log (P.atoms j) :=
    fun i j => log_div (P.entry_pos i).ne' (P.entry_pos j).ne'
  simp_rw [h1]
  rw [meanGap,log_div ha.ne' hc.ne']
  cases t <;> cases u <;>
    simp [Fintype.sum_prod_type,Law.sym,Law.alt,Law.atoms,Law.aff,remaining,toggle,jointFlip,
      edgePair,sqrt_mul ha.le,sqrt_mul hb.le,sqrt_mul hc.le] <;>
    field_simp <;> ring

theorem opposite_mean (P Q : Law K m p) (t : Bool) :
    ∑ i, P.sym t i * Q.contrast t i = 0 := by
  let f := fun i => P.sym t i*Q.contrast t i
  let σ : Boundary ≃ Boundary :=
    (show Function.Involutive (toggle t) from Law.twice t).toPerm
  have he (i) : f (σ i) = -f i := by
    change f (toggle t i) = _
    simp only [f,Law.sym,Law.contrast,Law.alt,Function.comp_apply,Law.twice]
    rw [mul_comm (P.atoms (toggle t i))]
    ring
  have hh := σ.sum_comp f
  simp only [he,sum_neg_distrib] at hh
  change ∑ i, f i = 0
  linarith

end
end RenewalQEC.Distance.SuppG.Margin
