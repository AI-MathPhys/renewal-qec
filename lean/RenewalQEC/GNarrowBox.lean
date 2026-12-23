import RenewalQEC.GThree
import RenewalQEC.GListFloor

/-! # G.2. Closed rational boxes for checking the narrow-interval example -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

def J := Set.Icc (0.0004999:ℝ) 0.0005001
def B (a b x : ℝ) := a ≤ x ∧ x ≤ b

theorem interiorJ (hv : v ∈ J) : v ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨by linarith [hv.1],by linarith [hv.2]⟩

theorem B.cn (x : ℝ) : B x x x := ⟨le_rfl,le_rfl⟩

theorem B.widen (hx : B a b x) (ha : c ≤ a) (hb : b ≤ d) : B c d x :=
  ⟨ha.trans hx.1,hx.2.trans hb⟩

theorem B.add (hx : B a b x) (hy : B c d y) : B (a+c) (b+d) (x+y) :=
  ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem B.sub (hx : B a b x) (hy : B c d y) : B (a-d) (b-c) (x-y) :=
  ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem B.mul (hx : B a b x) (hy : B c d y) :
    B (min (min (a*c) (a*d)) (min (b*c) (b*d)))
      (max (max (a*c) (a*d)) (max (b*c) (b*d))) (x*y) := by
  have row (z : ℝ) : B (min (z*c) (z*d)) (max (z*c) (z*d)) (z*y) := by
    rcases le_total 0 z with h|h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans (le_max_right _ _)⟩
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 h),
      (mul_le_mul_of_nonpos_left hy.1 h).trans (le_max_left _ _)⟩
  rcases le_total 0 y with h|h
  · exact ⟨(min_le_left _ _).trans ((row a).1.trans (mul_le_mul_of_nonneg_right hx.1 h)),
      ((mul_le_mul_of_nonneg_right hx.2 h).trans (row b).2).trans (le_max_right _ _)⟩
  exact ⟨(min_le_right _ _).trans ((row b).1.trans (mul_le_mul_of_nonpos_right hx.2 h)),
    ((mul_le_mul_of_nonpos_right hx.1 h).trans (row a).2).trans (le_max_left _ _)⟩

theorem B.sqrt (hx : B a b x) (hc : 0 ≤ c) (hl : c^2 ≤ a) (hd : 0 ≤ d) (hu : b ≤ d^2) :
    B c d (√x) :=
  ⟨(le_sqrt hc ((sq_nonneg c).trans (hl.trans hx.1))).mpr (hl.trans hx.1),
    sqrt_le_iff.mpr ⟨hd,hx.2.trans hu⟩⟩

theorem B.div (hx : B a b x) (hy : B c d y) (hp : 0 < c)
    (hl : max (e*c) (e*d) ≤ a) (hu : b ≤ min (f*c) (f*d)) : B e f (x/y) := by
  have hh := hp.trans_le hy.1
  have h1 := ((B.cn e).mul hy).2
  have h2 := ((B.cn f).mul hy).1
  simp only [max_self,min_self] at h1 h2
  exact ⟨(le_div_iff₀ hh).mpr (h1.trans (hl.trans hx.1)),
    (div_le_iff₀ hh).mpr (hx.2.trans (hu.trans h2))⟩

end
end RenewalQEC.Distance.Narrow
