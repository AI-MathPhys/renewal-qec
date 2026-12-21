import RenewalQEC.MethodsAcquisition
import RenewalQEC.SequentialUncertain

/-! # C.4. The finite-library objective

Scores are negative losses on a singleton observation. This reduction
does not assume the library contains an unrestricted Bayes decoder.
-/
namespace RenewalQEC.Methods
noncomputable section
namespace Acquisition

variable {Θ J : Type} [Fintype Θ] [Fintype J] [Nonempty J]
open Sequential

def meanRisk (π : Θ → ℝ) (M : Θ → J → ℝ) (j : J) := ∑ i, π i * M i j

def library (π : Θ → ℝ) (M : Θ → J → ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (meanRisk π M) - ∑ i, π i * best M i

def scoreTable (M : Θ → J → ℝ) (i : Θ) (_ : Unit) (j : J) := - M i j

theorem negative_max (f : J → ℝ) :
    maxClassMass (fun (_ : Unit) j => - f j) () = -Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨k,hk⟩ := exists_eq_maxClassMass (fun (_ : Unit) j => - f j) ()
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ : Finset J).Nonempty) f
  refine le_antisymm ?_ ?_
  · rw [← hk]
    exact neg_le_neg (Finset.inf'_le f (Finset.mem_univ k))
  · rw [hj]; exact le_maxClassMass (fun (_ : Unit) j => - f j) () j

theorem library_identity (π : Θ → ℝ) (M : Θ → J → ℝ) :
    library π M = regret π (scoreTable M) := by
  have ht : meanMass π (scoreTable M) = fun (_ : Unit) j => - meanRisk π M j := by
    funext y j
    simp [meanMass,scoreTable,meanRisk]
  have he (i) : maxClassMass (scoreTable M i) () = -best M i := negative_max (M i)
  simp only [regret,Fintype.sum_unique,show (default : Unit) = () from rfl,row,ht,he,negative_max,mul_neg,Finset.sum_neg_distrib,
    library]
  ring

theorem library_optimum (π : Θ → ℝ) (hp : ∀ i, 0 ≤ π i) (M : Θ → J → ℝ) :
    (∃ j, (∀ k, meanRisk π M j ≤ meanRisk π M k) ∧
      (∑ i, π i * (M i j - best M i)) = library π M) ∧
    0 ≤ library π M ∧ (library π M = 0 ↔ ∃ j, ∀ i, 0 < π i → M i j = best M i) := by
  constructor
  · obtain ⟨j,_,h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (meanRisk π M)
    refine ⟨j,fun k => h.ge.trans (Finset.inf'_le _ (Finset.mem_univ k)),?_⟩
    rw [library,h]
    simp only [mul_sub,Finset.sum_sub_distrib,meanRisk]
  · rw [library_identity]
    refine ⟨Finset.sum_nonneg fun y _ => (row_test _ hp _ y).1,?_⟩
    rw [zero_iff _ hp]
    have he (i : Θ) (u : Unit) : maxClassMass (scoreTable M i) u = -best M i :=
      negative_max (M i)
    simp only [agree,he,scoreTable,neg_inj,forall_const]

end Acquisition
end
end RenewalQEC.Methods
