import RenewalQEC.DistanceMarkov

/-! # F.3. Exact ideal likelihood and a mismatched-decoding union bound -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

theorem noiseless (x : Chain K n) (y : Fin n → Mask K) :
    channel 0 x y = if diff x = y then 1 else 0 := by
  split
  · rename_i h; subst y; simp [clean_channel]
  · rename_i h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero
      (Finset.mem_univ i) (if_neg hi))

theorem ideal_score (Q : Site K → ℝ) (x : Fin (n+1) → Site K) (b : Bool) :
    experiment Q 0 n (clean x) b =
      ∑ u : Mask K, ∏ i, Q (mx u (x i).1, terminalEquiv n ((clean x).1,b) i) := by
  let a : Chain K n := fun i => (x i).1
  have he (g : Chain K n) : diff (translate g a) = diff a ↔ ∀ i, g i = g 0 := by
    constructor
    · intro h
      have ht : translate g a = translate (fun _ => g 0) a :=
        anchored_injective (Prod.ext rfl (h.trans (constant_diff _ _).symm))
      intro i
      have hi : mx (g i) (a i) = mx (g 0) (a i) := congrFun ht i
      funext j
      have := congrFun hi j
      simpa [mx] using this
    · intro h
      rw [show g = fun _ => g 0 from funext h]
      exact constant_diff a _
  let e : Mask K ↪ Chain K n := ⟨fun u _ => u, fun _ _ h => congrFun h 0⟩
  have ht (g : Chain K n) : translate a g = translate g a := by
    funext i j; simp [translate, mx, Bool.xor_comm]
  rw [experiment, ← (translate a).sum_comp]
  let f := fun g => history Q 0 (clean x) b (translate a g)
  change ∑ g, f g = _
  have hu : ∑ g, f g = ∑ g ∈ Finset.univ.map e, f g := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro g _ hg
    have hh : diff (translate g a) ≠ diff a := fun heq =>
      hg (Finset.mem_map.mpr ⟨g 0, Finset.mem_univ _, (funext ((he g).mp heq)).symm⟩)
    unfold f history
    rw [ht, noiseless, if_neg (show diff (translate g a) ≠ (clean x).2 from hh), mul_zero]
  rw [hu, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold f history
  rw [ht, noiseless, show diff (translate (e u) a) = diff a from constant_diff a u, if_pos (show diff a = (clean x).2 from rfl),mul_one]
  rfl

theorem ideal_loss_sum (P Q : Site K → ℝ) (n : ℕ) :
    deploy P Q 0 n = ∑ x : Fin (n+1) → Site K, wordLoss P Q 0 x := by
  let f (s : Fin n → Bool) (b : Bool) (x : Chain K n) (y : Fin n → Mask K) :=
    if chooseML Q 0 n (s,y) = b then 0 else history P 0 (s,y) b x
  rw [deploy,risk,Fintype.sum_prod_type,← (unpack K n).sum_comp,Fintype.sum_prod_type,
    ← (terminalEquiv n).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ y, ∑ b, ∑ x, f s b x y := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : chooseML Q 0 n (s,y) = b
      · simp [f,h,deterministicDecoder]
      · simp [f,h,Ne.symm h,deterministicDecoder,experiment]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_eq_single (diff x)]
      · have hu : (fun i => (unpack K n (terminalEquiv n (s,b),x) i).2) = terminalEquiv n (s,b) := rfl
        unfold wordLoss clean label f
        rw [hu, Equiv.symm_apply_apply]
        change _ = if chooseML Q 0 n (s,diff x) = b then 0 else
          (1-0:ℝ)^(K*n) * prior P (terminalEquiv n (s,b)) x
        rw [history,clean_channel,mul_comm]
      · intro y hy; simp [f,history,noiseless,Ne.symm hy]

def scoreRatio (P Q : Site K → ℝ) (u : Mask K) (t : ℝ) (z : Site K) :=
  P z * (Q (flipSite u z)/Q z)^t

theorem ideal_union {P Q : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (hq : ∀ z, 0 ≤ Q z)
    (hs : ∀ z, 0 < P z → 0 < Q z) (t : Mask K → ℝ) (ht : ∀ u, 0 < t u)
    {H : ℝ} (hu : ∀ u, ∑ z, scoreRatio P Q u (t u) z ≤ H)
    (n : ℕ) : deploy P Q 0 n ≤
      (∑ u, (Fintype.card (Mask K) : ℝ)^(t u)) * H^(n+1) := by
  let N := (Fintype.card (Mask K) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  let f := fun u => scoreRatio P Q u (t u)
  have hf (u z) : 0 ≤ f u z := mul_nonneg (hp _) (Real.rpow_nonneg
    (div_nonneg (hq _) (hq _)) _)
  have hpt (x : Fin (n+1) → Site K) : wordLoss P Q 0 x ≤
      ∑ u, (N^(t u)) * iidMass (f u) x := by
    have h0 (u) : 0 ≤ N^(t u) * iidMass (f u) x :=
      mul_nonneg (Real.rpow_nonneg hn.le _) (Finset.prod_nonneg fun _ _ => hf _ _)
    have hnn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => h0 i)
    unfold wordLoss
    split
    · exact hnn
    rename_i h
    simp only [sub_zero,one_pow,one_mul]
    by_cases hx : 0 < iidMass P x
    · have hx' (i) : 0 < Q (x i) := hs _ ((hp _).lt_of_ne fun he =>
        hx.ne' (Finset.prod_eq_zero (Finset.mem_univ i) he.symm))
      have hw : 0 < iidMass Q x := Finset.prod_pos fun i _ => hx' i
      have he : experiment Q 0 n (clean x) (label x) ≤ experiment Q 0 n (clean x) (!(label x)) := by
        cases hl : label x <;> rw [hl] at h
        · exact le_of_lt (of_decide_eq_true (Bool.eq_true_of_not_eq_false h))
        · exact le_of_not_gt (of_decide_eq_false (Bool.eq_false_of_not_eq_true h))
      rw [ideal_score,ideal_score,terminal_recover] at he
      have hh : iidMass Q x ≤ ∑ u, iidMass (shifted Q u) x := by
        apply le_trans _ (le_trans he _)
        · apply le_trans _ (Finset.single_le_sum
            (fun u _ => Finset.prod_nonneg fun _ _ => hq _) (Finset.mem_univ (flat K false)))
          have hz (m : Mask K) : mx (flat K false) m = m := by funext i; simp [flat,mx]
          simp only [hz,iidMass,Prod.mk.eta,le_refl]
        · exact le_of_eq (Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun i _ =>
            by rw [terminal_flip,terminal_recover]; rfl)
      obtain ⟨u,_,hm⟩ := Finset.exists_max_image Finset.univ
        (fun u => iidMass (shifted Q u) x) Finset.univ_nonempty
      have hv : iidMass Q x ≤ N * iidMass (shifted Q u) x := by
        simpa [N] using hh.trans (Finset.sum_le_sum hm)
      apply le_trans _ (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ u))
      have hg : 1 ≤ N*(iidMass (shifted Q u) x / iidMass Q x) := by
        rw [← mul_div_assoc]; exact (one_le_div hw).mpr hv
      have hg' := Real.one_le_rpow hg (ht u).le
      have hn' : 0 ≤ iidMass (shifted Q u) x := Finset.prod_nonneg fun _ _ => hq _
      rw [Real.mul_rpow hn.le (div_nonneg hn' hw.le)] at hg'
      apply (le_mul_of_one_le_right hx.le hg').trans
      unfold f iidMass scoreRatio
      rw [Finset.prod_mul_distrib, ← fractional_product _ (fun i =>
        div_nonneg (hq _) (hq _)), Finset.prod_div_distrib]
      exact le_of_eq (mul_left_comm _ _ _)
    · exact (le_of_not_gt hx).trans hnn
  rw [ideal_loss_sum]
  apply (Finset.sum_le_sum (fun x _ => hpt x)).trans
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ u : Mask K, N^(t u)*H^(n+1) := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hn.le _)
      unfold iidMass
      rw [← Fintype.prod_sum (fun (_ : Fin (n+1)) => f u)]
      simpa using pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hf u i) (hu u) (n+1)
    _ = _ := by rw [← Finset.sum_mul]

end
end RenewalQEC.Distance
