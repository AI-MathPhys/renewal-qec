import RenewalQEC.GWordTransfer

/-! # C.4. Enforcing common actions pointwise at no cost under either law -/
namespace RenewalQEC.Distance.TwoRecords.Words
noncomputable section
open Real Finset Interval
open scoped Classical
variable {v w : ℝ} {m k : ℕ}


variable {Y : Type} (P Q : Y → Bool → ℝ) (δ : RandomizedDecoder Y Bool)

def clamp : RandomizedDecoder Y Bool where
  prob y := if mapZero P y = mapZero Q y then (deterministicDecoder (mapZero P)).prob y
    else δ.prob y
  nonneg y b := by split; exact (deterministicDecoder _).nonneg _ _; exact δ.nonneg _ _
  sum_one y := by split; exact (deterministicDecoder _).sum_one _; exact δ.sum_one _

theorem swap : clamp P Q δ = clamp Q P δ := by
  unfold clamp
  congr 1
  funext y
  by_cases h : mapZero P y = mapZero Q y
  · rw [if_pos h,if_pos h.symm]; simp [deterministicDecoder,h]
  rw [if_neg h,if_neg (Ne.symm h)]

variable [Fintype Y]

theorem clamp_bounds :
    risk P (clamp P Q δ) ≤ risk P δ ∧
    risk P (clamp P Q δ) ≤ risk P (deterministicDecoder (mapZero Q)) := by
  have h (y : Y) :
      let f (D : RandomizedDecoder Y Bool) := ∑ l, P y l * (1-D.prob y l)
      f (clamp P Q δ) ≤ f δ ∧ f (clamp P Q δ) ≤ f (deterministicDecoder (mapZero Q)) := by
    have ht := δ.sum_one y
    rw [Fintype.sum_bool] at ht
    have h0 := δ.nonneg y false
    have h1 := δ.nonneg y true
    dsimp only
    simp only [Fintype.sum_bool,clamp,deterministicDecoder]
    by_cases hp : P y false < P y true <;> by_cases hq : Q y false < Q y true <;>
      simp [mapZero,hp,hq] <;> nlinarith [congrArg (P y true * ·) ht,congrArg (P y false * ·) ht]
  exact ⟨sum_le_sum fun y _ => (h y).1,sum_le_sum fun y _ => (h y).2⟩

def adjust (v w : ℝ) (f : Rule 2 m) :=
  clamp (table 2 m 0.03 v) (table 2 m 0.03 w) f

theorem adjusted (hv : v ∈ J) (w : ℝ) (f : Rule 2 m) :
    excess 0.03 (adjust v w f) v ≤ excess 0.03 f v ∧
    excess 0.03 (adjust v w f) v ≤ other m v w / optRisk m v := by
  obtain ⟨h1,h2⟩ := clamp_bounds (table 2 m 0.03 v) (table 2 m 0.03 w) f
  have hp := model.pos (Set.Ioo_subset_Ico_self (interiorJ hv)) m
  exact ⟨div_le_div_of_nonneg_right (sub_le_sub h1 le_rfl) hp.le,
    div_le_div_of_nonneg_right (le_trans (sub_le_self _ hp.le) h2) hp.le⟩

end
end RenewalQEC.Distance.TwoRecords.Words
