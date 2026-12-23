import RenewalQEC.GNarrowLogs

/-! # G.2. Scores of the atoms and the oracle normalizer -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

def sa (v : ℝ) := 0.03/α v
def sb (v : ℝ) := -0.03/β v
def sc (v : ℝ) := 0.03/χ v
def score (v : ℝ) := edgePair (sa v) (sb v) (sc v)
def first (v : ℝ) := sb v/2 + 0.015/T v
def second (v : ℝ) := -0.5*(sb v*sb v) - 0.0075*(sa v+sc v)/T v
def tilt (v w : ℝ) := 1/2+(-1.2)*(w-v)
def objective (v w : ℝ) (z : Boundary) :=
  tilt v w*logP v z+(1-tilt v w)*logP w (toggle true z)

theorem score_a (hv : v ∈ J) : B 0.03296648 0.03296650 (sa v) :=
  (B.cn 0.03).div (site_a hv) (by norm_num) (by norm_num [max_def]) (by norm_num [min_def])

theorem score_b (hv : v ∈ J) : B (-1.0005004) (-1.0005001) (sb v) :=
  (B.cn (-0.03)).div (site_b hv) (by norm_num) (by norm_num [max_def]) (by norm_num [min_def])

theorem score_c (hv : v ∈ J) : B 1999.6000 2000.4001 (sc v) :=
  (B.cn 0.03).div (site_c hv) (by norm_num) (by norm_num [max_def]) (by norm_num [min_def])

theorem first_box (hv : v ∈ J) : B 3.55928 3.56012 (first v) := by
  have h : B 4.059539 4.060365 (0.015/T v) :=
    (B.cn 0.015).div (box_T hv) (by norm_num) (by norm_num [max_def]) (by norm_num [min_def])
  unfold first; constructor <;> linarith [h.1,h.2,(score_b hv).1,(score_b hv).2]

theorem second_box (hv : v ∈ J) : B (-4061.75) (-4059.28) (second v) := by
  have h : B 4058.78 4061.249 (0.0075*(sa v+sc v)/T v) :=
    ((B.cn 0.0075).mul ((score_a hv).add (score_c hv))).div (box_T hv) (by norm_num)
      (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])
  exact (((B.cn (-0.5)).mul ((score_b hv).mul (score_b hv))).sub h).widen
    (by norm_num [min_def,max_def]) (by norm_num [min_def,max_def])

theorem tilt_box (hv : v ∈ J) (hw : w ∈ J) :
    B 0.49999976 0.50000024 (tilt v w) := by
  unfold tilt; constructor <;> linarith [hv.1,hv.2,hw.1,hw.2]

theorem reverse_box (hv : v ∈ J) (hw : w ∈ J) :
    B 0.49999976 0.50000024 (1-tilt v w) := by
  unfold tilt; constructor <;> linarith [hv.1,hv.2,hw.1,hw.2]

end
end RenewalQEC.Distance.Narrow
