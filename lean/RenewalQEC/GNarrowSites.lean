import RenewalQEC.GNarrowExp

/-! # G.2. Exact site enclosures on the small interval -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

def α (v : ℝ) := 0.91+0.03*v
def β (v : ℝ) := 0.03*(1-v)
def χ (v : ℝ) := 0.03*v
def P (v : ℝ) := edgePair (α v) (β v) (χ v)
def E (v : ℝ) := 2*√(β v)*(√(α v)+√(χ v))
def T (v : ℝ) := √(α v * χ v)
def logP (v : ℝ) (z : Boundary) := log (P v z/E v)

theorem site_a (hv : v ∈ J) : B 0.910014997 0.910015003 (α v) := by
  unfold α; constructor <;> linarith [hv.1,hv.2]

theorem site_b (hv : v ∈ J) : B 0.029984997 0.029985003 (β v) := by
  unfold β; constructor <;> linarith [hv.1,hv.2]

theorem site_c (hv : v ∈ J) : B 0.000014997 0.000015003 (χ v) := by
  unfold χ; constructor <;> linarith [hv.1,hv.2]

theorem box_T (hv : v ∈ J) : B 0.00369425 0.003695 (T v) := by
  exact ((site_a hv).mul (site_c hv)).sqrt (by norm_num) (by norm_num [min_def])
    (by norm_num) (by norm_num [max_def])

theorem box_E (hv : v ∈ J) : B 0.33171548 0.33171580 (E v) := by
  have ha : B 0.953947061 0.953947066 (√(α v)) :=
    (site_a hv).sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb : B 0.173161765 0.173161783 (√(β v)) :=
    (site_b hv).sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc : B 0.003872596 0.003873371 (√(χ v)) :=
    (site_c hv).sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (((B.cn 2).mul hb).mul (ha.add hc)).widen (by norm_num [min_def,max_def])
    (by norm_num [min_def,max_def])

theorem active (hv : v ∈ J) : inner 2 0.03 v < outer 2 0.03 v := by
  rw [Interval.inner,outer,TwoRecords.quiet]
  have hu : √(0.03*α v) ≤ 0.1653 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith [(site_a hv).2]⟩
  change 2*√(0.03*α v) < E v
  linarith [(box_E hv).1]

theorem law (hv : v ∈ J) (z : Boundary) : A 2 0.03 v z = P v z/E v := by
  have h := active hv
  unfold Interval.inner outer at h
  rw [A,max_eq_right h.le,TwoRecords.quiet]
  rfl

theorem model : Model 2 0.03 := ⟨by decide,by norm_num,by norm_num⟩

theorem positive (hv : v ∈ J) (z : Boundary) : 0 < P v z := by
  have ha : 0 < α v := lt_of_lt_of_le (by norm_num) (site_a hv).1
  have hb : 0 < β v := lt_of_lt_of_le (by norm_num) (site_b hv).1
  have hc : 0 < χ v := lt_of_lt_of_le (by norm_num) (site_c hv).1
  unfold P edgePair
  split_ifs <;> assumption

end
end RenewalQEC.Distance.Narrow
