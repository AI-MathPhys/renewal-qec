import RenewalQEC.GRecurrenceLimit
import RenewalQEC.GGammaLip

/-! # G.5. Local continuity of the comparison exponent in both recurrence parameters -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {p v w q r x y a b : ℝ}

theorem gamma_recur (h : Params p v q r) (ha : 0 < a) (hb : b < 1)
    (hv : v ∈ Set.Icc a b) (hw : w ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    |gamma p v w q r - gamma p x y q r| ≤ 3*changeCost a b v w x y := by
  have hi : Params p x q r := {h with recur := interior_rate ha hb hx}
  have hj : Params p w q r := {h with recur := interior_rate ha hb hw}
  refine minimum_lip (gamma_cont_t h hj.recur hq hh hr)
    (gamma_cont_t hi (interior_rate ha hb hy) hq hh hr) ?_
  intro t ht
  have hs : (1/2:ℝ) ∈ rangeT := by constructor <;> norm_num
  have h1 := recur_limit h ha hb hv hw hx hy ht hq hh hr
  have h2 := recur_limit h ha hb hv hv hx hx hs hq hh hr
  have h3 := recur_limit hj ha hb hw hw hy hy hs hq hh hr
  have hu : changeCost a b v v x x ≤ changeCost a b v w x y := by
    rw [changeCost,changeCost,max_self]; exact le_max_left _ _
  have hl : changeCost a b w w y y ≤ changeCost a b v w x y := by
    rw [changeCost,changeCost,max_self]; exact le_max_right _ _
  exact (affine_lip ht h1 (h2.trans hu) (h3.trans hl)).trans_eq (by ring)

theorem gamma_q_cont (hp : valid p 0.03) (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hl : r ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) (ha : 0 < a) (hb : b < 1/2) :
    ContinuousOn (fun x => gamma p v w x r) (Set.Icc a b) := by
  obtain ⟨D,hD,h⟩ := gamma_q hp hv hw hl hh hr ha hb
  refine LipschitzOnWith.continuousOn (K := ⟨D,hD.le⟩) ?_
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq]
  exact h x hx y hy

theorem gamma_w_cont (h : Params p v q r) (ha : 0 < a) (hb : b < 1)
    (hv : v ∈ Set.Icc a b) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hh : bulk p r < 1/2) (hr : rho p r < 1) :
    ContinuousOn (fun y => gamma p v y q r) (Set.Icc a b) := by
  have hd : 0 < away a b := lt_min ha (sub_pos.mpr hb)
  refine LipschitzOnWith.continuousOn (K := ⟨3/away a b,by positivity⟩) ?_
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq]
  refine (gamma_recur h ha hb hv hx hv hy hq hh hr).trans_eq ?_
  change 3*changeCost a b v x v y = 3/away a b*|x-y|
  rw [changeCost,sub_self,abs_zero,zero_div,max_eq_right (by positivity)]
  ring

end
end RenewalQEC.Distance.Surface.Square
