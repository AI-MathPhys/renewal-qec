import RenewalQEC.MathlibExt.BayesDecision
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Section F.2: disjoint noisy checks and common decoding

The observation space is arbitrary. The indicators are functions of the very
record being decoded. Only their pushforward distribution is constrained.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]

def relative (A B : Y → L → ℝ) (δ : RandomizedDecoder Y L) : ℝ :=
  max ((risk A δ - bayesRisk A) / bayesRisk A)
      ((risk B δ - bayesRisk B) / bayesRisk B)

def minimax (A B : Y → L → ℝ) : ℝ :=
  sInf (Set.range (relative A B))

theorem minimax_le (A B : Y → L → ℝ) (δ : RandomizedDecoder Y L)
    (ha : 0 ≤ bayesRisk A) :
    0 ≤ minimax A B ∧ minimax A B ≤ relative A B δ := by
  have h : ∀ t ∈ Set.range (relative A B), (0 : ℝ) ≤ t := by
    rintro _ ⟨d, rfl⟩
    exact le_trans (div_nonneg (sub_nonneg.mpr (bayesRisk_le_risk A d)) ha)
      (le_max_left _ _)
  exact ⟨le_csInf ⟨_, δ, rfl⟩ h, csInf_le ⟨0, h⟩ ⟨δ, rfl⟩⟩

/-- A disjoint-pair certificate indexed by the observed record. Each pair
supplies joint mass in two distinct classes, for any logical alphabet. -/
theorem paired_floor (A : Y → L → ℝ) (hA : ∀ y i, 0 ≤ A y i)
    (u : Y → ℝ) (pair : ∀ y, ∃ i j, i ≠ j ∧ u y ≤ A y i ∧ u y ≤ A y j) :
    ∑ y, u y ≤ bayesRisk A := by
  classical
  apply Finset.sum_le_sum
  intro y _
  obtain ⟨i, j, hij, hi, hj⟩ := pair y
  obtain ⟨k, hk⟩ := exists_eq_maxClassMass A y
  obtain ⟨l, hl, hu⟩ : ∃ l, l ≠ k ∧ u y ≤ A y l := by
    by_cases e : i = k
    · exact ⟨j, e ▸ hij.symm, hj⟩
    · exact ⟨i, e, hi⟩
  rw [← hk, ← Finset.sum_erase_eq_sub (Finset.mem_univ k)]
  exact hu.trans (Finset.single_le_sum (fun j _ => hA y j)
    (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩))

def bern (a : ℝ) (b : Bool) := if b then a else 1 - a
def trials (n : ℕ) (a : ℝ) (x : Fin n → Bool) := ∏ i, bern a (x i)
def affinity (a b : ℝ) := Real.sqrt (a*b) + Real.sqrt ((1-a)*(1-b))

theorem affinity_lt {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hne : a ≠ b) : affinity a b < 1 := by
  obtain ⟨ha0,ha1⟩ := ha
  obtain ⟨hb0,hb1⟩ := hb
  have h : Real.sqrt (a*b) < (a+b)/2 := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have h' : Real.sqrt ((1-a)*(1-b)) ≤ ((1-a)+(1-b))/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [sq_nonneg (a-b)]
  unfold affinity
  linarith

theorem product_affinity (n : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ∑ x, Real.sqrt (trials n a x * trials n b x) = affinity a b ^ n := by
  have hp {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (i : Bool) : 0 ≤ bern z i := by
    cases i
    · exact sub_nonneg.mpr hz.2
    · exact hz.1
  let f := fun (_ : Fin n) (i : Bool) => Real.sqrt (bern a i * bern b i)
  calc
    _ = ∑ x : Fin n → Bool, ∏ i, f i (x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold trials
      rw [← Finset.prod_mul_distrib, Real.sqrt_prod _ (fun i _ =>
        mul_nonneg (hp ha (x i)) (hp hb (x i)))]
    _ = _ := by rw [← Fintype.prod_sum f]; simp [f, affinity, bern]

/-- Marginal mass of a statistic, without any independence from the logical label. -/
def push {X : Type*} [DecidableEq X] (W : Y → L → ℝ) (obs : Y → X) (x : X) :=
  ∑ y, if obs y = x then ∑ l, W y l else 0

theorem select_bound {X : Type*} [Fintype X] [DecidableEq X] [DecidableEq L]
    (W : Y → L → ℝ) (hW : ∀ y i, 0 ≤ W y i) (obs : Y → X)
    (oracle f : Y → L) (best : ∀ y, W y (oracle y) = maxClassMass W y)
    (cost : X → ℝ) (hc : ∀ x, 0 ≤ cost x)
    (bad : ∀ y, f y ≠ oracle y → push W obs (obs y) ≤ cost (obs y)) :
    risk W (deterministicDecoder f) - bayesRisk W ≤ ∑ x, cost x := by
  classical
  have he : risk W (deterministicDecoder oracle) = bayesRisk W := by
    apply sub_eq_zero.mp
    rw [excessRisk_eq_sum]
    simp [recordExcessRisk, deterministicDecoder, best]
  rw [← he]
  apply (prop_S4_reference_disagreement_bound W hW oracle f).trans
  let loss (y : Y) := if f y ≠ oracle y then ∑ l, W y l else 0
  calc
    _ = ∑ x, ∑ y, if obs y = x then loss y else 0 := by
      rw [Finset.sum_comm]
      simp [loss]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h : ∃ y, obs y = x ∧ f y ≠ oracle y
      · obtain ⟨z,rfl,hz⟩ := h
        apply le_trans _ (bad z hz)
        refine Finset.sum_le_sum fun y _ => ?_
        unfold loss
        split_ifs <;> first | exact le_rfl | exact Finset.sum_nonneg fun i _ => hW y i
      · apply le_trans (b := 0) _ (hc x)
        apply Finset.sum_nonpos
        intro y _
        unfold loss
        split_ifs with h1 h2
        · exact (h ⟨y,h1,h2⟩).elim
        all_goals exact le_rfl

theorem min_le_root {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a*b) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha hb) ha

/-- Proposition S5 for arbitrary joint class tables with the indicated
product marginal and oracle floors. The common rule is constructed in the proof. -/
theorem disjoint_checks {n : ℕ} (A B : Y → L → ℝ)
    (hA : ∀ y l, 0 ≤ A y l) (hB : ∀ y l, 0 ≤ B y l)
    (obs : Y → Fin n → Bool) {a b s : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (pa : push A obs = trials n a)
    (pb : push B obs = trials n b)
    (hs : 0 < s) (fa : s ≤ bayesRisk A) (fb : s ≤ bayesRisk B) :
    0 ≤ minimax A B ∧ minimax A B ≤ affinity a b ^ n / s := by
  classical
  choose f hf using exists_eq_maxClassMass A
  choose g hg using exists_eq_maxClassMass B
  let d y := if trials n b (obs y) ≤ trials n a (obs y) then f y else g y
  let cost x := Real.sqrt (trials n a x * trials n b x)
  have hc : ∀ x, 0 ≤ cost x := fun x => Real.sqrt_nonneg _
  have hm (x) : min (trials n a x) (trials n b x) ≤ cost x := by
    apply min_le_root
    · rw [← pa]
      exact Finset.sum_nonneg fun y _ => ite_nonneg (Finset.sum_nonneg fun l _ => hA y l) le_rfl
    · rw [← pb]
      exact Finset.sum_nonneg fun y _ => ite_nonneg (Finset.sum_nonneg fun l _ => hB y l) le_rfl
  have ha' := select_bound A hA obs f d hf cost hc (by
    intro y h
    rw [pa]
    have ht : ¬ trials n b (obs y) ≤ trials n a (obs y) := fun he => h (if_pos he)
    simpa only [min_eq_left (le_of_not_ge ht)] using hm (obs y))
  have hb' := select_bound B hB obs g d hg cost hc (by
    intro y h
    rw [pb]
    have ht : trials n b (obs y) ≤ trials n a (obs y) := by
      by_contra he
      exact h (if_neg he)
    simpa only [min_eq_right ht] using hm (obs y))
  have hsum : ∑ x, cost x = affinity a b ^ n := product_affinity n ha hb
  rw [hsum] at ha' hb'
  have hp : 0 ≤ affinity a b ^ n := by unfold affinity; positivity
  obtain ⟨hl, hu⟩ := minimax_le A B (deterministicDecoder d) (hs.le.trans fa)
  exact ⟨hl, hu.trans (max_le (div_le_div₀ hp ha' hs fa) (div_le_div₀ hp hb' hs fb))⟩

/-- The superlinear checks condition in an integer formulation:
eventually at least c times d checks for every constant c. -/
theorem superlinear_decay {a s : ℝ} (ha : 0 ≤ a) (hu : a < 1) (hs : 0 < s)
    {M : ℕ → ℕ} (grow : ∀ c : ℕ, ∀ᶠ d in atTop, c*d ≤ M d)
    {D : ℕ → ℝ} (bound : ∀ᶠ d in atTop, 0 ≤ D d ∧ D d ≤ a ^ M d / s ^ d) :
    Tendsto D atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha hu).eventually_lt_const hs).exists
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (pow_nonneg ha c) hs.le) ((div_lt_one hs).mpr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (bound.mono fun _ h => h.1) ?_
  filter_upwards [bound, grow c] with d hd hm
  rw [div_pow, ← pow_mul]
  exact hd.2.trans (div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one ha hu.le hm) (pow_nonneg hs.le _))

/-- Noisy Bernoulli statistic from F.2. -/
def endpoint (w : ℕ) (p q v : ℝ) :=
  (1 - 2*(1-2*q)*(1-2*p)^w + (1-2*q)^2*(1-4*p+4*p*v)^w)/4

theorem endpoint_separation {p q : ℝ} {w : ℕ} (hw : w ≠ 0)
    (hp : 0 < p) (hp' : p < 1/3) (hq : q < 1/2) :
    endpoint w p q p < endpoint w p q (3/4) := by
  have h1 : 0 ≤ 1-4*p+4*p*p := by nlinarith [sq_nonneg (1-2*p)]
  have h2 : 1-4*p+4*p*p < 1-4*p+4*p*(3/4) := by nlinarith
  have h3 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h2 h1 hw)
    (sq_pos_of_pos (show 0 < 1-2*q by linarith))
  unfold endpoint
  linarith

/-- S5 with the readout parameters inserted. The space of syndromes, logical
alphabet and statistic may vary with distance. -/
theorem disjoint_limit {Y L : ℕ → Type} [∀ d, Fintype (Y d)] [∀ d, Fintype (L d)]
    [∀ d, Nonempty (L d)] {M : ℕ → ℕ}
    (A B : ∀ d, Y d → L d → ℝ) (obs : ∀ d, Y d → Fin (M d) → Bool)
    (hA : ∀ d y l, 0 ≤ A d y l) (hB : ∀ d y l, 0 ≤ B d y l)
    {w : ℕ} {p q s : ℝ} (hw : w ≠ 0) (hp : 0 < p) (hp' : p < 1/3)
    (hq : q < 1/2) (hs : 0 < s)
    (ha : endpoint w p q p ∈ Set.Icc (0:ℝ) 1)
    (hb : endpoint w p q (3/4) ∈ Set.Icc (0:ℝ) 1)
    (pa : ∀ d, push (A d) (obs d) = trials (M d) (endpoint w p q p))
    (pb : ∀ d, push (B d) (obs d) = trials (M d) (endpoint w p q (3/4)))
    (floorA : ∀ᶠ d in atTop, s^d ≤ bayesRisk (A d))
    (floorB : ∀ᶠ d in atTop, s^d ≤ bayesRisk (B d))
    (grow : ∀ c : ℕ, ∀ᶠ d in atTop, c*d ≤ M d) :
    Tendsto (fun d => minimax (A d) (B d)) atTop (𝓝 0) := by
  have ht := affinity_lt ha hb (endpoint_separation hw hp hp' hq).ne
  apply superlinear_decay (by unfold affinity; positivity) ht hs grow
  filter_upwards [floorA, floorB] with d h1 h2
  exact disjoint_checks (A d) (B d) (hA d) (hB d) (obs d) ha hb (pa d) (pb d)
    (pow_pos hs _) h1 h2

theorem square_checks_grow : ∀ c : ℕ, ∀ᶠ d : ℕ in atTop, c*d ≤ ((d-1)/2)^2 := by
  intro c
  filter_upwards [eventually_ge_atTop (max 6 (9*c))] with d hd
  have h : d ≤ 3*((d-1)/2) := by omega
  have h' : 9*c ≤ d := by omega
  nlinarith [Nat.mul_le_mul_right d h', Nat.mul_le_mul h h]

end
end RenewalQEC.Distance
