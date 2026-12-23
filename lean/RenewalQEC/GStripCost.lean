import RenewalQEC.GNearestStrip
import RenewalQEC.GStripFloor

/-! # G.5. Uniform absolute and relative regret of the common decision -/
namespace RenewalQEC.Distance.Surface.Square.Strip
noncomputable section
open Real Finset Methods.Patch Column
open scoped Classical
variable {m n : ℕ} {p v w q r : ℝ}

variable {V : Finset ℝ} {t : ℝ}

theorem absolute_bound (s : Region m) (hV : V.Nonempty) (h : Good p v q r)
    (hv : v ∈ V) (ht : t ∈ Set.Ioc (0:ℝ) 1) (hg : Gap V p r t) :
    cost s hV p q r v ≤ 2*exp (-(t^2))^size s := by
  let a := mean p r v
  let n := size s
  have ha : a ∈ Set.Icc (0:ℝ) 1 := mean_prob h
  have hx (x : Fin n → Bool) : 0 ≤ trials n a x := by
    refine prod_nonneg fun i _ => ?_
    cases x i; exact sub_nonneg.mpr ha.2; exact ha.1
  let f (x : Fin n → Bool) := trials n a x * (oneTail a t x + oneTail a (-t) x)
  have hn (x) : 0 ≤ f x := mul_nonneg (hx x) (add_nonneg (exp_pos _).le (exp_pos _).le)
  have hb (y : Data m) (he : rule s hV p q r y ≠ ideal s p q r v y) :
      push (table s p v q r) (obs s) (obs s y) ≤ f (obs s y) := by
    have hd : nearest hV p r (obs s y) ≠ v := by
      intro e
      exact he (by rw [rule,e])
    rw [push_obs]
    exact le_mul_of_one_le_right (hx _) (both_tails _ ht.1 (far hV hg hv _ hd))
  refine (select_bound _ (table_nn h s) (obs s) _ _
    (fun y => (exists_eq_maxClassMass (table s p v q r) y).choose_spec) f hn hb).trans ?_
  simp only [f,mul_add,sum_add_distrib]
  have hh : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
  have h1 := tail_sum ha hh n
  have h2 := tail_sum ha (t := -t) (by rwa [abs_neg]) n
  rw [neg_sq] at h2
  rw [two_mul]
  exact add_le_add h1 h2

def excess (s : Region m) (hV : V.Nonempty) (p q r v : ℝ) :=
  cost s hV p q r v / bayesRisk (table s p v q r)

theorem relative_bound (s : Region m) (hV : V.Nonempty) (h : Good p v q r)
    (hv : v ∈ V) (ht : t ∈ Set.Ioc (0:ℝ) 1) (hg : Gap V p r t) :
    0 ≤ excess s hV p q r v ∧
      excess s hV p q r v ≤ 2*exp (-(t^2))^size s / 0.03^(2*m+1) := by
  have hl := oracle_floor h s
  have hp : (0:ℝ) < 0.03^(2*m+1) := by positivity
  exact ⟨div_nonneg (sub_nonneg.mpr (bayesRisk_le_risk _ _)) (hp.le.trans hl),
    div_le_div₀ (by positivity) (absolute_bound s hV h hv ht hg) hp hl⟩

end
end RenewalQEC.Distance.Surface.Square.Strip
