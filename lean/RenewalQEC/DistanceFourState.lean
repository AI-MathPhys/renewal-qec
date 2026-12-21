import RenewalQEC.DistanceMarkov
import RenewalQEC.DistanceCertificate

/-! # F.4. Instantiating the rational certificate on the actual record tables -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

def sourceA := renewal 2 0.94 0.03 0.03
def sourceB := renewal 2 0.94 0.03 (3/4)

def masks : Fin 4 ≃ Mask 2 :=
  Equiv.ofBijective mask4 ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro i j h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      fin_cases i <;> fin_cases j <;> simp [mask4] at *
    ,by simp [Mask]⟩)

theorem single_four (b p : ℝ) :
    (fun i => single b p (mask4 i)) = ![b,p,b,0] := by
  have h1 : interior (mask4 1) := by
    refine ⟨0,?_⟩; funext i; fin_cases i <;> rfl
  have h3 : ¬ interior (mask4 3) := fun h => by
    have he := (interior_ends h (by decide)).1; contradiction
  have ha : mask4 1 ≠ flat 2 false := fun h => by have := congrFun h 1; contradiction
  have hb : mask4 1 ≠ flat 2 true := fun h => by have := congrFun h 0; contradiction
  have hc : mask4 3 ≠ flat 2 false := fun h => by have := congrFun h 0; contradiction
  have hd : mask4 3 ≠ flat 2 true := fun h => by have := congrFun h 1; contradiction
  funext i
  fin_cases i
  · change single b p (mask4 0) = b
    simp [single,show mask4 0 = flat 2 true by funext j; fin_cases j <;> rfl]
  · change single b p (mask4 1) = p
    simp [single,ha,hb,h1]
  · change single b p (mask4 2) = b
    simp [single,show mask4 2 = flat 2 false by funext j; fin_cases j <;> rfl]
  · change single b p (mask4 3) = 0
    simp [single,hc,hd,h3]

theorem four_formula (a b c p a' b' c' p' : ℝ) (i : Fin 4) :
    oddAffinity (site 2 a b c p) (site 2 a' b' c' p') (mask4 i) =
    let E := Real.sqrt (a*b') + Real.sqrt (c*b') + (Real.sqrt (a'*b) + Real.sqrt (c'*b))
    ![E,Real.sqrt (a*p') + Real.sqrt (a'*p), E, Real.sqrt (c*p') + Real.sqrt (c'*p)] i := by
  have hc : complement (mask4 i) = mask4 (![2,3,0,1] i) := by
    funext j; fin_cases i <;> fin_cases j <;> rfl
  have hs (d e : ℝ) (j : Fin 4) : single d e (mask4 j) = ![d,e,d,0] j :=
    congrFun (single_four d e) j
  rw [affinity_formula (by decide),hc]
  simp_rw [hs]
  fin_cases i <;> simp

theorem cross_four (i : Fin 4) : oddAffinity sourceA sourceB (mask4 i) = cross4 i := by
  unfold sourceA sourceB renewal
  rw [four_formula]
  fin_cases i <;> norm_num [cross4] <;> ring

theorem four_pair {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    cross (experiment sourceA q n) (experiment sourceB q n) ≤
      ∑ i, cross4 i * walk (kernel4 q) n i := by
  have hA : ∀ z, 0 ≤ sourceA z := renew_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB : ∀ z, 0 ≤ sourceB z := renew_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let L := fun u v => edge (alpha q) u v * oddAffinity sourceA sourceB v
  have hw (d : ℕ) (i : Fin 4) : walk L d (mask4 i) = walk (kernel4 q) d i := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih =>
      rw [walk, walk, ← masks.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (edge (alpha q) _ (mask4 j)*oddAffinity sourceA sourceB (mask4 j)) *
        walk L d (mask4 j) = _
      rw [ih,cross_four]
      rfl
  apply (chain_transfer hA hB hq n).trans
  rw [← masks.sum_comp]
  exact Finset.sum_le_sum fun i _ => (congrArg₂ (· * ·) (cross_four i) (hw n i)).le

theorem four_floor {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ n in atTop, (0.33518:ℝ)^n ≤ Real.sqrt (oracle sourceA q n * oracle sourceB q n) := by
  have hA : ∀ z, 0 ≤ sourceA z := renew_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB : ∀ z, 0 ≤ sourceB z := renew_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha : 0.335855 < oddAffinity sourceA sourceA (mask4 0) := by
    have h1 : 0.1628102 ≤ Real.sqrt (0.9109*0.0291) := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : 0.0051176 ≤ Real.sqrt (0.0291*0.0009) := Real.le_sqrt_of_sq_le (by norm_num)
    unfold sourceA renewal
    rw [four_formula]
    norm_num at h1 h2 ⊢
    linarith
  have hb : 0.334514 < oddAffinity sourceB sourceB (mask4 1) := by
    have h1 : 0.1672572 ≤ Real.sqrt (0.03*0.9325) := Real.le_sqrt_of_sq_le (by norm_num)
    unfold sourceB renewal
    rw [four_formula]
    norm_num at h1 ⊢
    linarith
  filter_upwards [oracle_eventual hA hq (by norm_num) ha,
    oracle_eventual hB hq (by norm_num) hb] with n h1 h2
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul, mul_comm n, pow_mul]
  apply le_trans _ (mul_le_mul h1 h2 (by positivity) ((by positivity : 0 ≤ (0.335855:ℝ)^n).trans h1))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- No external history or asymptotic premises. Includes q = 0. -/
theorem four_state_convergence {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 0.0001) :
    Tendsto (fun n => minimax (experiment sourceA q n) (experiment sourceB q n)) atTop (𝓝 0) := by
  have hq : q ∈ Set.Icc (0:ℝ) 1 := ⟨h0,by linarith⟩
  have hA : ∀ z, 0 ≤ sourceA z := renew_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB : ∀ z, 0 ≤ sourceB z := renew_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact certified_decay _ _ (experiment_nn hA hq) (experiment_nn hB hq) h0 h1
    (Eventually.of_forall (four_pair hq)) (four_floor hq)

end
end RenewalQEC.Distance
