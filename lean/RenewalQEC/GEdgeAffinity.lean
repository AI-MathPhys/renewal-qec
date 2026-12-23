import RenewalQEC.GLineGrowth
import RenewalQEC.GSigns

/-! # G.5. Exact cost of joining the noisy edge between two line pieces -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


theorem bern_nn (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (b : Bool) : 0 ≤ bern q b := by
  cases b <;> simp [bern] <;> linarith [hq.1,hq.2]

theorem bit_lower (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (a b c d : Bool) :
    2*√(q*(1-q)) ≤ ∑ i, √(bern q (i ^^ a ^^ b)*bern q (i ^^ c ^^ d)) := by
  have hp := hq.1.le
  have hm : 0 ≤ 1-q := by linarith [hq.2]
  have he : 2*√(q*(1-q)) ≤ 1 := by
    rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 2),sqrt_le_iff]
    exact ⟨by norm_num,by nlinarith [sq_nonneg (q-1/2)]⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [bern,sqrt_mul_self hp,sqrt_mul_self hm,mul_comm (1-q) q] <;> linarith

theorem edge_lower (hq : q ∈ Set.Ioc (0:ℝ) (1/2)) (a b c d : Mask 2) :
    bridge q ≤ ∑ y, √(edge q y a b*edge q y c d) := by
  have hp : 0 ≤ q*(1-q) := mul_nonneg hq.1.le (by linarith [hq.2])
  have he : bridge q = ∏ _ : Fin 2, 2*√(q*(1-q)) := by
    rw [Fin.prod_univ_two,← sq,mul_pow,sq_sqrt hp,bridge]
    ring
  rw [he]
  unfold edge
  simp only [← prod_mul_distrib]
  have hf (y : Mask 2) :
      √(∏ i, bern q (y i ^^ a i ^^ b i)*bern q (y i ^^ c i ^^ d i)) =
        ∏ i, √(bern q (y i ^^ a i ^^ b i)*bern q (y i ^^ c i ^^ d i)) := by
    rw [Fin.prod_univ_two,Fin.prod_univ_two,sqrt_mul (mul_nonneg (bern_nn hq _) (bern_nn hq _))]
  simp only [hf]
  rw [← Fintype.prod_sum (fun i : Fin 2 => fun x => √(bern q (x ^^ a i ^^ b i)*
    bern q (x ^^ c i ^^ d i)))]
  exact prod_le_prod (fun _ _ => by positivity) fun _ _ => bit_lower hq _ _ _ _

end
end RenewalQEC.Distance.Surface.Line
