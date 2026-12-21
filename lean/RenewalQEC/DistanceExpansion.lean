import RenewalQEC.DistanceSlopes
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # F.2. The first nonintegral power in the spatial selection rate

After removing the zero of the two joint hit probabilities, the same-site
term has order p times sqrt p and the complementary term is smooth.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Expansion

def geom (w : ℕ) (c p : ℝ) := ∑ j ∈ Finset.range w, (1-c*p)^j
def g (w : ℕ) (p : ℝ) := geom w 2 p
def h (w : ℕ) (p : ℝ) := g w p - geom w 1 p / 4
def u (w : ℕ) (p : ℝ) := p * (g w p)^2
def denom (w : ℕ) (p : ℝ) := 1 + Real.sqrt ((1-p*u w p)*(1-p*h w p))
def smoothPart (w : ℕ) (p : ℝ) :=
  (u w p + h w p - p*u w p*h w p) / denom w p

theorem endpoints (w : ℕ) (p : ℝ) :
    endpoint w p 0 p = p*u w p ∧ endpoint w p 0 (3/4) = p*h w p := by
  have hg (c : ℝ) : geom w c p * (c*p) = 1 - (1-c*p)^w := by
    simpa [geom] using geom_sum_mul_neg (1-c*p) w
  have ht (c : ℝ) : (1-c*p)^w = 1 - geom w c p * (c*p) := by linarith [hg c]
  have ha : 1-4*p+4*p*p = (1-2*p)^2 := by ring
  have hb : 1-4*p+4*p*(3/4) = 1-1*p := by ring
  constructor
  · simp only [endpoint,ha,mul_zero,sub_zero,one_pow,mul_one,one_mul]
    rw [← pow_mul,mul_comm 2 w,pow_mul,ht 2]
    unfold u g
    ring
  · unfold endpoint
    rw [hb,ht 2,ht 1]
    unfold h g
    ring

theorem origin (w : ℕ) :
    g w 0 = w ∧ h w 0 = 3*w/4 ∧ smoothPart w 0 = 3*w/8 := by
  simp [smoothPart,denom,u,g,h,geom]
  constructor <;> ring

theorem smooth (w : ℕ) : DifferentiableAt ℝ (smoothPart w) 0 := by
  have hg : Differentiable ℝ (g w) := by unfold g geom; fun_prop
  have hh : Differentiable ℝ (h w) := by unfold h geom; fun_prop
  have hu : Differentiable ℝ (u w) := by unfold u; fun_prop
  have hd : DifferentiableAt ℝ (denom w) 0 := by
    unfold denom
    apply DifferentiableAt.const_add
    apply DifferentiableAt.sqrt
    · fun_prop
    · simp
  apply DifferentiableAt.div _ hd (by simp [denom])
  fun_prop

theorem separation (w : ℕ) {p : ℝ} (hp : 0 < p) (ha : p * u w p < 1)
    (hb : p * h w p < 1) :
    1-idealEta w p = p*smoothPart w p -
      p*Real.sqrt p*Real.sqrt ((g w p)^2*h w p) := by
  let r := Real.sqrt ((1-p*u w p)*(1-p*h w p))
  have hr : r^2 = (1-p*u w p)*(1-p*h w p) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hn : 0 < 1+r := add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  have he : 1-r = p*smoothPart w p := by
    change 1-r = p*((u w p+h w p-p*u w p*h w p)/(1+r))
    field_simp
    nlinarith
  rw [idealEta,affinity,(endpoints w p).1,(endpoints w p).2,← he]
  rw [show p*u w p*(p*h w p) = p^2*(p*((g w p)^2*h w p)) by unfold u; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le,Real.sqrt_mul hp.le]
  unfold r
  ring

end Expansion
end
end RenewalQEC.Distance
