import RenewalQEC.GWordRate
import RenewalQEC.GWordFailure

/-! # C.4. Simulating a randomized full-word decision from calibration syndromes -/
namespace RenewalQEC.Distance.TwoRecords.Words
noncomputable section
open Real Finset Interval
open scoped Classical
variable {v w : ℝ} {m k : ℕ}


abbrev Advice (m k : ℕ) := (Fin k → Pattern 2 m) → Rule 2 m
def side (m k : ℕ) := samples (recordLaw 2 m 0.03) k
def useSyndromes (v w : ℝ) (f : Advice m k) (s : Fin k → Row 2 m) :=
  adjust v w (f (rebuilt s))

theorem measured (m k : ℕ) :
    Observes (full m k) (side m k) report :=
  (observes_map (samples (source 2 0.03) (2*m+1)) (clean (n := 2*m))).sample k

theorem bill (hv : v ∈ J) (hw : w ∈ J) (hm : 1 ≤ m) (hk : k ≤ 2) (f : Advice m k) :
    paid 0.03 (side m k) (useSyndromes v w f) v ≤
      paid 0.03 (full m k) f v + errorBar (2*m+1) := by
  have he := measured m k v (fun s => excess 0.03 (useSyndromes v w f s) v)
  have hp : 0 < optRisk m v := model.pos (Set.Ioo_subset_Ico_self (interiorJ hv)) m
  have hx := (mul_le_mul_of_nonneg_right (failure hv m hk)
    (div_nonneg (other_nn hv w m) hp.le)).trans (budget hv hw hm)
  unfold paid
  rw [← he]
  refine le_trans ?_ (add_le_add le_rfl hx)
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hu : 0 ≤ full m k v x :=
    (((model.source_sampling interiorJ).samples_ok _).samples_ok _ v hv).1 x
  by_cases ha : rebuilt (report x) = x
  · rw [if_neg (not_not.mpr ha),zero_mul,add_zero,useSyndromes,ha]
    exact mul_le_mul_of_nonneg_left (adjusted hv w _).1 hu
  rw [if_pos ha]
  refine le_add_of_nonneg_of_le (mul_nonneg hu ?_) (mul_le_mul_of_nonneg_left
    (adjusted hv w _).2 hu)
  exact (model.bounds (Set.Ioo_subset_Ico_self (interiorJ hv)) _).1

theorem either_bill (hv : v ∈ J) (hw : w ∈ J) (hm : 1 ≤ m) (hk : k ≤ 2)
    (f : Advice m k) {u : ℝ} (hu : u ∈ ({v,w} : Set ℝ)) :
    paid 0.03 (side m k) (useSyndromes v w f) u ≤
      paid 0.03 (full m k) f u + errorBar (2*m+1) := by
  rcases hu with rfl|hu
  · exact bill hv hw hm hk f
  have e : useSyndromes v w f = useSyndromes w v f := funext fun _ => swap _ _ _
  rw [e,Set.mem_singleton_iff.mp hu]
  exact bill hw hv hm hk f

end
end RenewalQEC.Distance.TwoRecords.Words
