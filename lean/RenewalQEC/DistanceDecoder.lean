import RenewalQEC.DistanceSiteLaw
import RenewalQEC.DistanceBoundary

/-! # F.4. Clean records and the full noisy maximum-likelihood decoder -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

def chooseML (Q : Site K → ℝ) (q : ℝ) (n : ℕ) (y : Record K n) :=
  decide (experiment Q q n y false < experiment Q q n y true)

def deploy (P Q : Site K → ℝ) (q : ℝ) (n : ℕ) :=
  risk (experiment P q n) (deterministicDecoder (chooseML Q q n))

def clean (x : Fin (n+1) → Site K) : Record K n :=
  (( (terminalEquiv n).symm (fun i => (x i).2)).1, diff (fun i => (x i).1))

def label (x : Fin (n+1) → Site K) :=
  ((terminalEquiv n).symm (fun i => (x i).2)).2

theorem terminal_recover (x : Fin (n+1) → Site K) :
    terminalEquiv n ((clean x).1,label x) = fun i => (x i).2 :=
  (terminalEquiv n).apply_symm_apply (fun i => (x i).2)

theorem clean_channel (x : Chain K n) (q : ℝ) :
    channel q x (diff x) = (1-q)^(K*n) := by
  simp [channel,readout,pow_mul]

theorem relative_channel {q : ℝ} (hq : q < 1) (x g : Chain K n) :
    channel q (translate x g) (diff x) =
      (1-q)^(K*n) * pathCost (q/(1-q)) (increments K n g) := by
  rw [← clean_channel x, channel, channel, pathCost, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [diff_sum,readout,readout,edge,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (if (diff x j i ^^ diff g j i) = diff x j i then 1-q else q) =
    (if diff x j i = diff x j i then 1-q else q) *
    (if false = diff g j i then 1 else q/(1-q))
  cases hx : diff x j i <;> cases hg : diff g j i <;> simp <;> exact (mul_div_cancel₀ _ (sub_ne_zero.mpr hq.ne')).symm

theorem ml_forced (Q : Site K → ℝ) (q : ℝ) (y : Record K n) (b : Bool)
    (h : experiment Q q n y b < experiment Q q n y (!b)) : chooseML Q q n y ≠ b := by
  cases b
  · rw [show chooseML Q q n y = true from decide_eq_true h]; decide
  · rw [show chooseML Q q n y = false from decide_eq_false (not_lt.mpr h.le)]; decide

def wordLoss (P Q : Site K → ℝ) (q : ℝ) (x : Fin (n+1) → Site K) :=
  if chooseML Q q n (clean x) = label x then (0:ℝ) else (1-q)^(K*n)*iidMass P x

theorem wordLoss_nn {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (Q : Site K → ℝ)
    {q : ℝ} (hq : q ≤ 1) (x : Fin (n+1) → Site K) : 0 ≤ wordLoss P Q q x := by
  unfold wordLoss
  split
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hq) _) (Finset.prod_nonneg fun i _ => hp _)

theorem clean_le_deploy {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (Q : Site K → ℝ)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ∑ x : Fin (n+1) → Site K, wordLoss P Q q x ≤ deploy P Q q n := by
  let f (s : Fin n → Bool) (b : Bool) (x : Chain K n) (y : Fin n → Mask K) :=
    if chooseML Q q n (s,y) = b then 0 else history P q (s,y) b x
  have hf (s b x y) : 0 ≤ f s b x y := by
    unfold f; split; exact le_rfl; exact history_nn hp hq _ _ _
  have he (s b x) : wordLoss P Q q (unpack K n (terminalEquiv n (s,b),x)) = f s b x (diff x) := by
    have hu : (fun i => (unpack K n (terminalEquiv n (s,b),x) i).2) = terminalEquiv n (s,b) := rfl
    unfold wordLoss clean label f
    rw [hu, Equiv.symm_apply_apply]
    change (if chooseML Q q n (s,diff x) = b then 0 else
      (1-q)^(K*n) * prior P (terminalEquiv n (s,b)) x) = _
    rw [history, clean_channel, mul_comm]
  rw [← (unpack K n).sum_comp, Fintype.sum_prod_type, ← (terminalEquiv n).sum_comp,
    Fintype.sum_prod_type, deploy,risk,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun s _ => ?_
  calc
    _ ≤ ∑ b, ∑ x, ∑ y, f s b x y := by
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ => ?_
      rw [he]
      exact Finset.single_le_sum (fun y _ => hf s b x y) (Finset.mem_univ _)
    _ = _ := by
      conv_lhs => enter [2,b]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : chooseML Q q n (s,y) = b
      · simp [f,h,deterministicDecoder]
      · simp [f,h,Ne.symm h,deterministicDecoder,experiment]

theorem restrict_words {X : Type*} [Fintype X] {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z)
    (Q : Site K → ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    (w : X → Site K) (hw : Function.Injective w) :
    ∑ z : Fin (n+1) → X, wordLoss P Q q (fun i => w (z i)) ≤ deploy P Q q n := by
  let e : (Fin (n+1) → X) ↪ (Fin (n+1) → Site K) :=
    ⟨fun z i => w (z i),fun _ _ h => funext fun i => hw (congrFun h i)⟩
  apply le_trans _ (clean_le_deploy hp Q hq n)
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map e)) (f := wordLoss P Q q)
    (fun x _ _ => wordLoss_nn hp Q hq.2 x)
  rw [Finset.sum_map] at h
  exact h

def ratioAt {X : Type*} (w : X → Site K) (Q : Site K → ℝ) (v : Mask K) (z : X) (u : Mask K) :=
  Q (mx (w z).1 u,(w z).2) / Q (flipSite v (w z))

theorem class_exact {X : Type*} (w : X → Site K) (Q : Site K → ℝ) (v : Mask K)
    (hw : ∀ z, 0 < Q (flipSite v (w z))) {q : ℝ} (hq : q < 1) (z : Fin (n+1) → X) :
    experiment Q q n (clean (w ∘ z)) (label (w ∘ z)) =
      ((1-q)^(K*n) * ∏ i, Q (flipSite v (w (z i)))) *
        classRatio (ratioAt w Q v) (increments K n).symm (q/(1-q)) z := by
  let x : Chain K n := fun i => (w (z i)).1
  rw [experiment, ← (translate x).sum_comp, classRatio, ← (increments K n).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [history, terminal_recover, Equiv.symm_apply_apply]
  change prior Q _ (translate x g) * channel q (translate x g) (diff x) = _
  rw [relative_channel hq]
  have he : (∏ i, Q (flipSite v (w (z i)))) * (∏ i, ratioAt w Q v (z i) (g i)) =
      prior Q (fun i => (w (z i)).2) (translate x g) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold ratioAt
    exact mul_div_cancel₀ _ (hw _).ne'
  rw [mul_mul_mul_comm ((1-q)^(K*n)), he]
  exact mul_comm _ _

theorem class_competitor {X : Type*} (w : X → Site K) (Q : Site K → ℝ)
    (hQ : ∀ z, 0 ≤ Q z) (v : Mask K) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (z : Fin (n+1) → X) :
    (1-q)^(K*n) * (∏ i, Q (flipSite v (w (z i)))) ≤
      experiment Q q n (clean (w ∘ z)) (!(label (w ∘ z))) := by
  let x : Chain K n := fun i => (w (z i)).1
  let y := translate (n := n) (fun _ => v) x
  apply le_trans _ (Finset.single_le_sum (fun i _ => history_nn hQ hq _ _ i)
    (Finset.mem_univ y))
  have hy : channel q y (clean (w ∘ z)).2 = (1-q)^(K*n) := by
    rw [← clean_channel x]
    unfold channel y
    rw [constant_diff]
    rfl
  rw [history,hy,mul_comm]
  exact le_of_eq (congrArg (· * (1-q)^(K*n)) (Finset.prod_congr rfl fun i _ => by
    rw [terminal_flip,terminal_recover]; rfl))

theorem class_forces_error {X : Type*} (w : X → Site K) (Q : Site K → ℝ)
    (hQ : ∀ z, 0 ≤ Q z) (v : Mask K) (hw : ∀ z, 0 < Q (flipSite v (w z)))
    {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (z : Fin (n+1) → X)
    (hg : classRatio (ratioAt w Q v) (increments K n).symm (q/(1-q)) z < 1) :
    chooseML Q q n (clean (w ∘ z)) ≠ label (w ∘ z) := by
  apply ml_forced
  rw [class_exact w Q v hw h1]
  exact lt_of_lt_of_le (mul_lt_of_lt_one_right
    (mul_pos (pow_pos (sub_pos.mpr h1) _) (Finset.prod_pos fun i _ => hw _)) hg)
    (class_competitor w Q hQ v ⟨h0,h1.le⟩ z)

end
end RenewalQEC.Distance
