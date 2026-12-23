import RenewalQEC.GPatternUnion

/-! # G.5. The physical sum given a geometric family of exterior terminal assignments -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

structure Assignment (m : ℕ) where
  first : Pattern m
  second : Pattern m
  shift : Errors m
  count : ℕ
  paths : ℕ
  lo : Fin count → ℕ
  hi : Fin count → ℕ
  len : Fin count → ℕ
  bad : Finset (Fin (2*m))
  span : ∀ j, hi j-lo j ≤ len j
  support : ∀ i : Axis m, shift i = true → ∃ j, lo j ≤ i.val ∧ i.val < hi j
  card : bad.card ≤ 2*paths
  incident : ∀ i ∈ bad, (Line.covered lo hi i.val || Line.covered lo hi (i.val+1)) = true
  clear : ∀ i ∉ bad, ∀ t, first.1 (spoke (i,t)) = none ∧ second.1 (spoke (i,t)) = none

def charge (p q r : ℝ) (a : Assignment m) :=
  √(pinMass p r a.first*pinMass p r a.second) * 16^a.paths /
    (0.15^(∑ i, a.len i)*Surface.bridge q^(2*a.count))

theorem assigned_sum {I : Type} [Fintype I] (h : Params p v q r)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (hp : p ≤ 1/16) (hq : q ∈ Set.Ioc (0:ℝ) (1/2))
    (ha : v ≤ 0.75) (hb : w ≤ 0.75) (f : I → Assignment m)
    (hc : Covers (fun i => (f i).first) (fun i => (f i).second) (fun i => (f i).shift)) :
    H m p v w q r (1/2) ≤
      Line.H (side m) v w q 0 (1/2)*localFactor p q^(2*m)*∑ i, charge p q r (f i) := by
  refine (covered_P9 h hw hq hc).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  let a := f i
  refine (pattern_cost h hw hp hq ha hb a.first a.second a.shift a.lo a.hi a.len
    a.support a.span a.bad a.card a.incident a.clear).trans_eq ?_
  rw [Fintype.card_fin]
  simp only [charge,a,div_eq_mul_inv]
  ring

end
end RenewalQEC.Distance.Surface.Square.Column
