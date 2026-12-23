import RenewalQEC.GContactSource

/-! # G.5. Untouched contact charge from the nonzero-mask probability -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

structure Prob {X : Type} [Fintype X] (a : X → ℝ) : Prop where
  nn : ∀ i, 0 ≤ a i
  total : ∑ i, a i = 1

variable {a b : Mask 2 → ℝ} {s : Mask 2}

def hitAffinity (a b : Mask 2 → ℝ) (s : Mask 2) := ∑ i, √(a i*b (i+s))

theorem affinity_unit (ha : Prob a) (hb : Prob b) (s : Mask 2) :
    hitAffinity a b s ≤ 1 := by
  have he := Line.cs_root ha.nn (fun i => hb.nn (i+s))
  rw [ha.total,show (∑ i, b (i+s)) = 1 from
    (Equiv.sum_comp (Equiv.addRight s) b).trans hb.total,one_mul,sqrt_one] at he
  exact he

def remnant (a : Mask 2 → ℝ) (i : Mask 2) := if i = 0 then 0 else a i

theorem remnant_total (ha : Prob a) : ∑ i, remnant a i = 1-a 0 := by
  have he (i : Mask 2) : remnant a i = a i-(if i = 0 then a 0 else 0) := by
    by_cases hi : i = 0 <;> simp [remnant,hi]
  simp only [he,sum_sub_distrib,ha.total,sum_ite_eq',mem_univ,ite_true]

theorem remnant_nn (ha : Prob a) (i : Mask 2) : 0 ≤ remnant a i :=
  ite_nonneg le_rfl (ha.nn i)

theorem atom_le (ha : Prob a) (i : Mask 2) : a i ≤ 1 :=
  (single_le_sum (f := a) (fun j _ => ha.nn j) (mem_univ i)).trans_eq ha.total

theorem other_atom (ha : Prob a) (hs : s ≠ 0) (h : 1-a 0 ≤ 4*p) : a s ≤ 4*p := by
  rw [show a s = remnant a s from (if_neg hs).symm]
  exact (single_le_sum (f := remnant a) (fun i _ => remnant_nn ha i)
    (mem_univ s)).trans ((remnant_total ha).le.trans h)

theorem shift_charge (ha : Prob a) (h : 1-a 0 ≤ 4*p) (hp : p ∈ Set.Icc (0:ℝ) (1/16))
    (hs : s ≠ 0) : hitAffinity a a s ≤ 5*√p := by
  have he := Line.cs_root (remnant_nn ha) (fun i => remnant_nn ha (i+s))
  rw [show (∑ i, remnant a (i+s)) = ∑ i, remnant a i from
    Equiv.sum_comp (Equiv.addRight s) (remnant a),remnant_total ha,
    sqrt_mul_self (sub_nonneg.mpr (atom_le ha 0))] at he
  have h4 : √(a 0*a s) ≤ 2*√p := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hp.1]
    exact (mul_le_of_le_one_left (ha.nn s) (atom_le ha _)).trans
      ((other_atom ha hs h).trans_eq (by ring))
  have hd : 4*p ≤ √p := (le_sqrt (by linarith [hp.1]) hp.1).mpr
    (by nlinarith [hp.1,hp.2])
  have hinv : -s = s := rfl
  have hh (i : Mask 2) : √(a i*a (i+s)) ≤
      (if i = 0 then 2*√p else 0)+(if i = s then 2*√p else 0)+
      √(remnant a i*remnant a (i+s)) := by
    by_cases hz : i = 0
    · subst i
      simpa [remnant,Ne.symm hs] using h4
    by_cases hy : i = s
    · subst i
      have h0 : s+s = 0 := by exact add_eq_zero_iff_eq_neg.mpr hinv.symm
      simpa [remnant,h0,hs,mul_comm (a s)] using h4
    have hn : i+s ≠ 0 := by rw [Ne,add_eq_zero_iff_eq_neg,hinv]; exact hy
    simp [remnant,hz,hy,hn]
  refine (sum_le_sum (s := univ) fun i _ => hh i).trans ?_
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  linarith

end
end RenewalQEC.Distance.Surface.Square.Column
