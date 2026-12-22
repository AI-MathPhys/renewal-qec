import RenewalQEC.GSurface
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.StdSimplex

/-! # G.5 (P8). Simultaneous optimization of a finite menu of block profiles -/
namespace RenewalQEC.Distance.Surface
noncomputable section
open Real Finset
variable {ι : Type} [Fintype ι] [Nonempty ι]

def rangeT := Set.Icc (0:ℝ) 1
def profile (g : ι → ℝ → ℝ) (t : ℝ) (p : ι → ℝ) := ∑ i, p i*g i t
def envelope (g : ι → ℝ → ℝ) (t : ℝ) := univ.sup' univ_nonempty (fun i => g i t)

theorem P8 (g : ι → ℝ → ℝ) (hc : ∀ i, ContinuousOn (g i) rangeT)
    (hx : ∀ i, ConvexOn ℝ rangeT (g i)) :
    ∃ p ∈ stdSimplex ℝ ι, ∃ t ∈ rangeT,
      IsMinOn (envelope g) rangeT t ∧ IsMinOn (fun x => profile g x p) rangeT t ∧
      profile g t p = envelope g t := by
  classical
  have hp : (stdSimplex ℝ ι).Nonempty :=
    ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩
  have co : Convex ℝ rangeT := convex_Icc _ _
  have h1 (p : ι → ℝ) (_ : p ∈ stdSimplex ℝ ι) :
      ContinuousOn (fun t => profile g t p) rangeT :=
    continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (hc i))
  have h2 (p : ι → ℝ) (h : p ∈ stdSimplex ℝ ι) :
      ConvexOn ℝ rangeT (fun t => profile g t p) := by
    refine ⟨co,?_⟩
    intro t ht u hu a b ha hb hab
    simp only [profile,smul_eq_mul,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hh := mul_le_mul_of_nonneg_left ((hx i).2 ht hu ha hb hab) (h.1 i)
    simp only [smul_eq_mul] at hh
    linarith
  have h3 (t : ℝ) : Continuous (profile g t) := by unfold profile; fun_prop
  have h4 (t : ℝ) : ConcaveOn ℝ (stdSimplex ℝ ι) (profile g t) := by
    refine ⟨convex_stdSimplex _ _,?_⟩
    intro p _ q _ a b _ _ _
    simp only [profile,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  obtain ⟨t,ht,p,hp',hs⟩ := Sion.exists_isSaddlePointOn (f := profile g)
    (Set.nonempty_Icc.mpr zero_le_one) co isCompact_Icc
    (fun p h => (h1 p h).lowerSemicontinuousOn) (fun p h => (h2 p h).quasiconvexOn)
    (convex_stdSimplex _ _) hp (isCompact_stdSimplex _ _)
    (fun u _ => (h3 u).continuousOn.upperSemicontinuousOn) (fun u _ => (h4 u).quasiconcaveOn)
  have h5 (x : ℝ) : profile g x p ≤ envelope g x := by
    calc
      _ ≤ ∑ i, p i*envelope g x := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (le_sup' (fun j => g j x) (mem_univ i)) (hp'.1 i)
      _ = _ := by rw [← sum_mul,hp'.2,one_mul]
  have h6 (x : ℝ) (hx : x ∈ rangeT) : envelope g t ≤ profile g x p := by
    apply sup'_le
    intro i _
    have hh := hs x hx _ (single_mem_stdSimplex ℝ i)
    simpa [profile,Pi.single_apply] using hh
  exact ⟨p,hp',t,ht,fun x hx => (h6 x hx).trans (h5 x),fun x hx =>
    (h5 t).trans (h6 x hx),le_antisymm (h5 t) (h6 t ht)⟩

end
end RenewalQEC.Distance.Surface
