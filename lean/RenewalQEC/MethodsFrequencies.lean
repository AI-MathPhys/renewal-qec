import RenewalQEC.MethodsScores
import RenewalQEC.MethodsOptimizer

/-! # B.2. Empirical frequencies and the inverse-information score -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


variable {Ω : Type}

def step (n : ℕ) : ℝ := (√(n:ℝ))⁻¹

theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by unfold step; positivity

theorem step_limit : Tendsto step atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop,
      (eventually_gt_atTop 0).mono fun _ hn => step_pos hn⟩

def indicator (r : Record) : Table := fun y => if r = y then 1 else 0
def deviation (b : Bool) (r : Record) := indicator r - cells (center b)

def fluctuation (b : Bool) (R : ℕ → Ω → Record) (n : ℕ) (ω : Ω) : Table :=
  step n • ∑ i ∈ Finset.range n, deviation b (R i ω)

def observed (R : ℕ → Ω → Record) (n : ℕ) (ω : Ω) : Table :=
  (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, indicator (R i ω)

theorem observed_eq (b : Bool) (R : ℕ → Ω → Record) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    observed R n ω = frequencies b (step n) (fluctuation b R n ω) := by
  have hs : step n * step n = (n:ℝ)⁻¹ := by
    rw [← sq,step,inv_pow,Real.sq_sqrt (by positivity)]
  rw [frequencies,fluctuation,smul_smul,hs]
  simp only [deviation,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_sub,inv_smul_smul₀ (by positivity : (n:ℝ) ≠ 0),
    add_sub_cancel,observed]

theorem location_dev (b : Bool) (r : Record) : location b (deviation b r) = influence b r := by
  have h : (∑ y, cells (center b) y • influence b y) = 0 := by
    ext i
    rw [Finset.sum_apply]
    exact centered b (LinearMap.proj i)
  simp only [location,deviation,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib,h,sub_zero]
  simp [indicator,ite_smul]

theorem fluctuation_score (b : Bool) (R : ℕ → Ω → Record) (n : ℕ) (ω : Ω) :
    location b (fluctuation b R n ω) = coords (score (fun i => vector b ∘ R i) n ω) := by
  have he : location b (fluctuation b R n ω) =
      step n • ∑ i ∈ Finset.range n, location b (deviation b (R i ω)) := by
    simp only [location,fluctuation,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_smul,
      Finset.sum_smul,← Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [he]
  simp only [location_dev]
  let e := (WithLp.linearEquiv 2 ℝ Param).symm
  change step n • _ = e.symm (step n • ∑ i ∈ Finset.range n, e (influence b (R i ω)))
  rw [map_smul,map_sum]
  simp

end Fit
end
end RenewalQEC.Methods
