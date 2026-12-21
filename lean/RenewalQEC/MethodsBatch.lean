import RenewalQEC.MethodsLibrary
import RenewalQEC.MethodsValue

/-! # C.4. Acquisition for libraries and independent calibration batches -/
namespace RenewalQEC.Methods
noncomputable section
namespace Acquisition

variable {Θ Y Z L : Type} [Fintype Θ] [Fintype Z] [Fintype L] [Nonempty L]
variable {J : Type} [Fintype J] [Nonempty J]

theorem library_gain (π : Θ → ℝ) (P : Θ → Z → ℝ) (hp : ∀ i, 0 ≤ π i)
    (hP : ∀ i z, 0 ≤ P i z) (hn : ∀ i, ∑ z, P i z = 1) (M : Θ → J → ℝ) :
    let G := library π M - ∑ z, evidence π P z * library (posterior π P z) M
    0 ≤ G ∧ G ≤ library π M ∧
      (G = 0 ↔ ∃ j, ∀ z, 0 < evidence π P z →
        ∀ k, meanRisk (posterior π P z) M j ≤ meanRisk (posterior π P z) M k) := by
  have ht := decision_value π P hp hP hn (scoreTable M)
  have he (u : Θ → ℝ) : regret u (scoreTable M) = library u M := (library_identity u M).symm
  simp only [gain,he] at ht
  refine ⟨ht.1,ht.2.1,ht.2.2.trans ?_⟩
  have h (z : Z) (j : J) :
      after π P (scoreTable M) z () j = -meanRisk (posterior π P z) M j := by
    simp [after,meanMass,meanRisk,scoreTable]
  constructor
  · intro ha
    obtain ⟨j,hj⟩ := ha ()
    refine ⟨j,fun z hz k => neg_le_neg_iff.mp ?_⟩
    rw [← h,← h,hj z hz]
    exact le_maxClassMass _ _ _
  · rintro ⟨j,hj⟩ u
    cases u
    refine ⟨j,fun z hz => ?_⟩
    obtain ⟨k,hk⟩ := exists_eq_maxClassMass (after π P (scoreTable M) z) ()
    apply le_antisymm (le_maxClassMass _ _ _)
    rw [← hk,h,h]
    exact neg_le_neg (hj z hz k)

def iid (P : Θ → Z → ℝ) (n : ℕ) (i : Θ) (s : Fin n → Z) := ∏ k, P i (s k)

omit [Fintype Θ] in
theorem iid_normalized [DecidableEq Z] (P : Θ → Z → ℝ) (hn : ∀ i, ∑ z, P i z = 1)
    (n : ℕ) (i : Θ) : ∑ s, iid P n i s = 1 := by
  rw [show (∑ s, iid P n i s) = ∏ _ : Fin n, ∑ z, P i z from
    (Fintype.prod_sum (fun _ : Fin n => P i)).symm]
  simp [hn]

theorem batch_zero [Fintype Y] [DecidableEq Z] (π : Θ → ℝ) (hp : ∀ i, 0 ≤ π i)
    (hn : ∑ i, π i = 1) (P : Θ → Z → ℝ) (Q : Z → ℝ)
    (same : ∀ i, 0 < π i → P i = Q) (hq : ∑ z, Q z = 1) (n : ℕ) (W : Θ → Y → L → ℝ) :
    gain π (iid P n) W = 0 := by
  refine no_gain π hp hn _ (fun s => ∏ k : Fin n, Q (s k)) ?_ ?_ W
  · intro i hi
    funext s
    simp only [iid,same i hi]
  · exact iid_normalized (fun _ : Unit => Q) (fun _ => hq) n ()

theorem best_action {A : Type} [Fintype A] [Nonempty A] [Fintype Y] (π : Θ → ℝ)
    (hp : ∀ i, 0 ≤ π i) (P : A → Θ → Z → ℝ) (hP : ∀ a i z, 0 ≤ P a i z)
    (hn : ∀ a i, ∑ z, P a i z = 1) (W : Θ → Y → L → ℝ)
    (cost : A → ℝ) (hc : ∀ a, 0 < cost a) :
    ∃ a, (∀ d, gain π (P d) W / cost d ≤ gain π (P a) W / cost a) ∧
      (gain π (P a) W = 0 ↔ ∀ d y, agree (evidence π (P d)) (after π (P d) W) y) := by
  obtain ⟨a,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun d => gain π (P d) W / cost d) Finset.univ_nonempty
  have hu (d) := decision_value π (P d) hp (hP d) (hn d) W
  refine ⟨a,fun d => h d (Finset.mem_univ d),?_,fun hd => (hu a).2.2.mpr (hd a)⟩
  intro hz d
  apply (hu d).2.2.mp
  have hd := h d (Finset.mem_univ d)
  rw [hz,zero_div,div_le_iff₀ (hc d),zero_mul] at hd
  exact le_antisymm hd (hu d).1

end Acquisition
end
end RenewalQEC.Methods
