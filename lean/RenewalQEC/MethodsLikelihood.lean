import RenewalQEC.MethodsLocalExpansion

/-! # B.2. Local quadratic expansion of the exact multinomial log likelihood

Write the empirical frequencies as P + t w with t = N^(-1/2).
Neither the scaled perturbation w nor the local parameter direction
has to be constant. Both may vary in compact sets.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit

variable {ι : Type} {l : Filter ι} {t : ι → ℝ} {x : ι → Param} {v : Param}

def frequencies (b : Bool) (s : ℝ) (w : Table) := cells (center b) + s • w

def contrast (b : Bool) (P : Table) (a : Param) :=
  -2 * ∑ y, P y * Real.log (cells a y / cells (center b) y)

def localCost (b : Bool) (s : ℝ) (w : Table) (u : Param) :=
  contrast b (frequencies b s w) (center b + s • u) / s^2

def location (b : Bool) (w : Table) := ∑ y, w y • influence b y

theorem location_cont (b : Bool) : Continuous (location b) := by
  unfold location; fun_prop

theorem pairing (b : Bool) (w : Table) (u : Param) :
    info b (location b w) u = ∑ y, w y * gradient b y u := by
  change fisher b (location b w) u = _
  rw [location,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul (fisher b),LinearMap.smul_apply,smul_eq_mul]
  exact congrArg (w y * ·) (solve_eq b (gradient b y) u)

def limitCost (b : Bool) (w : Table) (u : Param) :=
  (exactMetric b).quad (location b w) u - info b (location b w) (location b w)

theorem completed (b : Bool) (w : Table) (u : Param) :
    limitCost b w u = info b u u - 2 * ∑ y, w y * gradient b y u := by
  let z := location b w
  rw [← pairing]
  change fisher b (u-z) (u-z) - fisher b z z = fisher b u u - 2*fisher b z u
  rw [map_sub (fisher b), LinearMap.sub_apply,map_sub,map_sub,
    show fisher b u z = fisher b z u from (exactMetric b).symm u z]
  ring

theorem limit_cont (b : Bool) : Continuous (fun p : Table × Param => limitCost b p.1 p.2) := by
  simp only [completed,info]
  have hg (y) : Continuous (gradient b y) := (gradient b y).continuous_of_finiteDimensional
  fun_prop

def part (b : Bool) (s : ℝ) (w : Table) (u : Param) (y : Record) :=
  let d := delta b y s u
  2 * cells (center b) y * ((d - Real.log (1+d))/s^2) - 2*w y*(Real.log (1+d)/s)

theorem decompose (b : Bool) (s : ℝ) (hs : 0 < s) (w : Table) (u : Param) :
    localCost b s w u = ∑ y, part b s w u y := by
  have hc : ∑ y, (cells (center b + s • u) y - cells (center b) y) = 0 := by
    rw [Finset.sum_sub_distrib,normalized,normalized,sub_self]
  have he (a : ℝ) : a = a + 2 * (∑ y,
      (cells (center b + s • u) y - cells (center b) y))/s^2 := by simp [hc]
  rw [he (localCost b s w u)]
  unfold localCost contrast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hp := positive b y
  have he : 1 + delta b y s u = cells (center b + s • u) y / cells (center b) y := by
    unfold delta; field_simp; ring
  unfold part
  simp only [he,frequencies,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold delta
  field_simp
  ring

theorem expansion (b : Bool) {w : ι → Table} {W : Table}
    (ht : Tendsto t l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 W)) (hx : Tendsto x l (𝓝 v)) :
    Tendsto (fun i => localCost b (t i) (w i) (x i)) l (𝓝 (limitCost b W v)) := by
  have h (y : Record) : Tendsto (fun i => part b (t i) (w i) (x i) y) l
      (𝓝 (2*cells (center b) y * (gradient b y v^2/2) - 2*W y*gradient b y v)) := by
    obtain ⟨h₁,h₂⟩ := log_path ht (delta_path b y ht hx)
    exact (h₁.const_mul _).sub ((((continuous_apply y).tendsto W).comp hw).const_mul 2 |>.mul h₂)
  have he := tendsto_finsetSum (s := Finset.univ) fun y _ => h y
  have hl : (∑ y, (2*cells (center b) y * (gradient b y v^2/2) - 2*W y*gradient b y v)) =
      limitCost b W v := by
    rw [completed,← information,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hl] at he
  exact he.congr' ((ht.eventually self_mem_nhdsWithin).mono fun i hi =>
    (decompose b (t i) hi _ _).symm)

end Fit
end
end RenewalQEC.Methods
