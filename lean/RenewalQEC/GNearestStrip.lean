import RenewalQEC.GStripDeviation

/-! # G.5. Separation and a uniform finite-list decoder -/
namespace RenewalQEC.Distance.Surface.Square.Strip
noncomputable section
open Real Finset Methods.Patch Column
open scoped Classical
variable {m n : ℕ} {p v w q r : ℝ}

variable {V : Finset ℝ} {t : ℝ}

def Gap (V : Finset ℝ) (p r t : ℝ) :=
  ∀ v ∈ V, ∀ w ∈ V, v ≠ w → 4*t ≤ |mean p r v-mean p r w|

theorem list_gap (hV : V.Nonempty) (hg : ∀ v ∈ V, Good p v q r) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, Gap V p r t := by
  let f (z : ℝ × ℝ) := if z.1 = z.2 then 1 else |mean p r z.1 - mean p r z.2|/4
  obtain ⟨⟨a,b⟩,h,hmin⟩ := exists_min_image (V ×ˢ V) f (hV.product hV)
  obtain ⟨ha,hb⟩ := mem_product.mp h
  have hp : 0 < f (a,b) := by
    by_cases he : a = b
    · simp [f,he]
    have hn : mean p r a ≠ mean p r b := fun e => he (separated (hg a ha) (hg b hb) e)
    simp only [f,if_neg he]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  refine ⟨f (a,b),⟨hp,?_⟩,?_⟩
  · simpa [f] using hmin (a,a) (mem_product.mpr ⟨ha,ha⟩)
  intro v hv w hw hne
  have hc := hmin (v,w) (mem_product.mpr ⟨hv,hw⟩)
  change _ ≤ (if v = w then 1 else |mean p r v - mean p r w|/4) at hc
  rw [if_neg hne] at hc
  linarith

def nearest (hV : V.Nonempty) (p r : ℝ) (x : Fin n → Bool) :=
  (exists_min_image V (fun v => |total x-n*mean p r v|) hV).choose

theorem far (hV : V.Nonempty) (hg : Gap V p r t) (hv : v ∈ V) (x : Fin n → Bool)
    (he : nearest hV p r x ≠ v) : 2*n*t ≤ |total x-n*mean p r v| := by
  let w := nearest hV p r x
  have hs : w ∈ V ∧ ∀ u ∈ V, |total x-n*mean p r w| ≤ |total x-n*mean p r u| :=
    (exists_min_image V (fun u => |total x-n*mean p r u|) hV).choose_spec
  have hl := mul_le_mul_of_nonneg_left (hg w hs.1 v hv he) (Nat.cast_nonneg (α := ℝ) n)
  have hu := abs_sub_le (n*mean p r w) (total x) (n*mean p r v)
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_sub_comm _ (total x)] at hu
  linarith [hs.2 v hv]

def ideal (s : Region m) (p q r v : ℝ) (y : Data m) :=
  (exists_eq_maxClassMass (table s p v q r) y).choose

def rule (s : Region m) (hV : V.Nonempty) (p q r : ℝ) (y : Data m) :=
  ideal s p q r (nearest hV p r (obs s y)) y

def cost (s : Region m) (hV : V.Nonempty) (p q r v : ℝ) :=
  risk (table s p v q r) (deterministicDecoder (rule s hV p q r)) -
    bayesRisk (table s p v q r)

end
end RenewalQEC.Distance.Surface.Square.Strip
