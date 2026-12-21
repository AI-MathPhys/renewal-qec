import RenewalQEC.SpatiallyCorrelatedCSS
import Mathlib.Data.Fin.Rev

/-! # Time reversal for the dead-time source and cumulative CSS checks -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology

namespace Reversal

variable {n r K T : ℕ}

def backwards (Z : Fin n → Fin T → Bool) : Fin n → Fin T → Bool :=
  fun i t => Z i t.rev

theorem support (z : Fin T → Bool) :
    (wordSupport (fun t => z t.rev)).map Fin.revPerm.toEmbedding = wordSupport z := by
  ext t
  simp only [Finset.mem_map, wordSupport, Finset.mem_filter, Finset.mem_univ,
    true_and, Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.rev_eq_iff]
  simp

theorem word (hK : 2 ≤ K) (p v : ℝ) (z : Fin (K+1) → Bool) :
    wordProb p (cssDeadTimeRet K v) (fun t => z t.rev) = wordProb p (cssDeadTimeRet K v) z := by
  let f := (@Fin.revPerm (K+1)).toEmbedding
  have h (s : Finset (Fin (K+1))) :
      wordSupport (fun t => z t.rev) = s ↔ wordSupport z = s.map f := by
    rw [← support z]
    exact (Finset.map_injective f).eq_iff.symm
  have hc := congrArg Finset.card (support z)
  rw [Finset.card_map] at hc
  rw [wordProb_deadTime_succ hK p v (cssDeadTimeRet_zero K v) (cssDeadTimeRet_K hK v),
    wordProb_deadTime_succ hK p v (cssDeadTimeRet_zero K v) (cssDeadTimeRet_K hK v)]
  simp only [h, hc, f, Finset.map_empty, Finset.map_singleton, Finset.map_insert,
    Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.rev_zero, Fin.rev_last]
  simp only [or_comm, Finset.pair_comm]

theorem terminal (Z : Fin n → Fin T → Bool) :
    terminalErr (backwards Z) = terminalErr Z := by
  ext i
  have hc := congrArg Finset.card (support (Z i))
  rw [Finset.card_map] at hc
  simp only [wordSupport] at hc
  simp only [terminalErr,totalSymmDiff,roundSupp,backwards,Finset.mem_filter,
    Finset.mem_univ,true_and,hc]

theorem cumulative (Z : Fin n → Fin (K+1) → Bool) (t : Fin K) :
    cumErr (backwards Z) t.castSucc =
      symmDiff (terminalErr Z) (cumErr Z t.rev.castSucc) := by
  ext i
  let S := wordSupport (Z i)
  have h (u : Fin (K+1)) : u.rev ≤ t.castSucc ↔ ¬ u ≤ t.rev.castSucc := by
    simp only [Fin.le_def,Fin.val_rev,Fin.val_castSucc]
    omega
  have hm : (((Finset.univ.filter fun u : Fin (K+1) => u ≤ t.castSucc).filter
      fun u => Z i u.rev = true).map Fin.revPerm.toEmbedding) =
      S.filter (fun u => ¬ u ≤ t.rev.castSucc) := by
    ext u
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
      Equiv.toEmbedding_apply,Fin.revPerm_apply, Fin.rev_eq_iff,S,wordSupport]
    simp [h, and_comm]
  have hc := congrArg Finset.card hm
  rw [Finset.card_map] at hc
  have hpre : ((Finset.univ.filter fun u : Fin (K+1) => u ≤ t.rev.castSucc).filter
      fun u => Z i u = true) = S.filter (fun u => u ≤ t.rev.castSucc) := by
    ext u; simp [S, wordSupport,and_comm]
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun u => u ≤ t.rev.castSucc)
  simp only [cumErr,terminalErr,totalSymmDiff,roundSupp,backwards,Finset.mem_symmDiff,
    Finset.mem_filter,Finset.mem_univ,true_and,hpre,hc]
  unfold S wordSupport at *
  omega

def finalOnly (K : ℕ) (s : Fin r → Bool) : Fin (K+1) → Fin r → Bool :=
  fun t => if t = Fin.last K then s else fun _ => false

theorem flips (C : CSSCode n r) (Z : Fin n → Fin (K+1) → Bool) (s : Fin r → Bool)
    (hs : C.syndrome (terminalErr Z) = s) :
    interFlipCount (cumSyndromeRecord C (backwards Z)) (fun _ => s) =
      interFlipCount (cumSyndromeRecord C Z) (finalOnly K s) := by
  unfold interFlipCount
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro t
  simp only [cumSyndromeRecord, cumulative, C.syndrome_symmDiff, hs, finalOnly,
    Fin.revPerm_apply, if_neg (Fin.castSucc_ne_last _)]
  unfold flipCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases s i <;> cases C.syndrome (cumErr Z t.rev.castSucc) i <;> decide

theorem likelihood (C : CSSCode n r) (Z : Fin n → Fin (K+1) → Bool)
    (s : Fin r → Bool) (q : ℝ) :
    noisyReadoutProb q (cumSyndromeRecord C (backwards Z)) (fun _ => s) =
      noisyReadoutProb q (cumSyndromeRecord C Z) (finalOnly K s) := by
  have he : finalOnly K s (Fin.last K) = s := if_pos rfl
  unfold noisyReadoutProb
  rw [cumSyndromeRecord_last,terminal,cumSyndromeRecord_last,he]
  by_cases hs : C.syndrome (terminalErr Z) = s
  · rw [flips C Z s hs]
  · rw [if_neg hs, if_neg hs]

abbrev Sample (n T : ℕ) :=
  (Fin n → Fin T → Bool) × (Fin T → Finset (Fin n))

def reverseSample (x : Sample n T) : Sample n T :=
  (backwards x.1, fun t => x.2 t.rev)

theorem involution : Function.Involutive (reverseSample (n := n) (T := T)) := by
  rintro ⟨Z, ζ⟩
  simp [reverseSample]
  funext i t
  simp [backwards]

theorem reference (C : CSSCode n r) (P : C.WitnessPartition) (s : Fin r → Bool) :
    noisyRefCorr C P K (fun _ => s) = noisyRefCorr C P K (finalOnly K s) := by
  unfold noisyRefCorr
  simp only [show finalOnly K s (Fin.last K) = s from if_pos rfl]

theorem class_masses (C : CSSCode n r) (P : C.WitnessPartition) (hK : 2 ≤ K)
    (p v q : ℝ) (step : Finset (Fin n) → ℝ) (s : Fin r → Bool) (ℓ : C.LogicalClass) :
    combinedJointMass C P K p v q step (fun _ => s) ℓ =
      combinedJointMass C P K p v q step (finalOnly K s) ℓ := by
  classical
  unfold combinedJointMass
  rw [Finset.sum_filter,Finset.sum_filter]
  symm
  refine Fintype.sum_equiv (Function.Involutive.toPerm _ involution) _ _ ?_
  rintro ⟨Z,ζ⟩
  have hm : multiWordProb p (cssDeadTimeRet K v) (backwards Z) =
      multiWordProb p (cssDeadTimeRet K v) Z :=
    Finset.prod_congr rfl fun i _ => word hK p v (Z i)
  have hb : bgSeqProb step (fun t => ζ t.rev) = bgSeqProb step ζ :=
    Fintype.prod_equiv Fin.revPerm _ _ fun t => rfl
  have he : finalOnly K s (Fin.last K) = s := if_pos rfl
  have hr : totalTraj (backwards Z) (fun t => ζ t.rev) = backwards (totalTraj Z ζ) := rfl
  simp only [Function.Involutive.coe_toPerm,reverseSample,hr,cssTrajClass,
    terminal,he,hm,hb,reference,likelihood]

/-- Two disjoint records with identical masses for each law force twice the
single-record absolute minimax floor. The decoder may randomize differently
on the two records. -/
theorem twice {Y L : Type*} [Fintype Y] [Fintype L] [Nonempty L]
    (A B : Y → L → ℝ) (x y : Y) (hxy : x ≠ y) (hA : A x = A y) (hB : B x = B y)
    (i : L) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : ∀ l, l ≠ i → a ≤ maxClassMass A y - A y l)
    (h₂ : b ≤ maxClassMass B y - B y i) (δ : RandomizedDecoder Y L) :
    2 * (a*b/(a+b)) ≤ max (risk A δ - bayesRisk A) (risk B δ - bayesRisk B) := by
  classical
  have point (z : Y) (u : A z = A y) (v : B z = B y) :
      a*b ≤ b * recordExcessRisk A δ z + a * recordExcessRisk B δ z := by
    have h (l : L) : a*b ≤ b*(maxClassMass A y - A y l)+a*(maxClassMass B y - B y l) := by
      by_cases hl : l = i
      · subst l
        nlinarith [le_maxClassMass A y i]
      · nlinarith [h₁ l hl,le_maxClassMass B y l]
    unfold recordExcessRisk
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ l, a*b*δ.prob z l := by rw [← Finset.mul_sum, δ.sum_one,mul_one]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun l _ => ?_
        simp only [maxClassMass,u,v] at *
        simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right (h l) (δ.nonneg z l)
  have da := sum_recordExcessRisk_subset_le A δ {x,y}
  have db := sum_recordExcessRisk_subset_le B δ {x,y}
  rw [Finset.sum_pair hxy] at da db
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < a+b)]
  have ea := da.trans (le_max_left _ (risk B δ - bayesRisk B))
  have eb := db.trans (le_max_right (risk A δ - bayesRisk A) _)
  linarith only [point x hA hB,point y rfl rfl,mul_le_mul_of_nonneg_left ea hb.le,
    mul_le_mul_of_nonneg_left eb ha.le]

end Reversal
end
end RenewalQEC.Methods
