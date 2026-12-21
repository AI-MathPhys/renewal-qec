import RenewalQEC.DistanceOrbit

/-! # F.2–3. Exact decisions on the interior pairs and the zero syndrome -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ} {p : ℝ}

theorem product_by_set {I : Type} [Fintype I] [DecidableEq I] (R : Finset I)
    (f : I → ℝ) (a b : ℝ) (ha : ∀ i ∈ R, f i = a) (hb : ∀ i ∉ R, f i = b) :
    ∏ i, f i = a^R.card * b^(Fintype.card I-R.card) := by
  rw [← Finset.prod_sdiff (Finset.subset_univ R),mul_comm]
  have g : ∏ i ∈ R, f i = ∏ _i ∈ R, a := Finset.prod_congr rfl ha
  have h : ∏ i ∈ Finset.univ \ R, f i = ∏ _i ∈ Finset.univ \ R, b :=
    Finset.prod_congr rfl fun i hi => hb i (Finset.mem_sdiff.mp hi).2
  rw [g,h,Finset.prod_const,Finset.prod_const,Finset.card_sdiff_of_subset
    (Finset.subset_univ _),Finset.card_univ]

theorem spoke_prod (u : Mask K) (e : Bool) (R : Finset (Places m)) (f : Site K → ℝ) :
    (∏ i, f (spoke u e R i)) = f (u,true)^R.card * f (flat K e,false)^(2*m+1-R.card) := by
  simpa only [Fintype.card_fin] using product_by_set R (fun i => f (spoke u e R i))
    (f (u,true)) (f (flat K e,false)) (fun i hi => by simp [spoke,hi])
    (fun i hi => by simp [spoke,hi])

theorem not_complement (hk : 0 < K) {u : Mask K} (hi : interior u) (b p : ℝ) :
    single b p (complement u) = 0 := by
  classical
  have h := no_other hk hi
  simp [singles] at h
  simp [single,h.1,h.2.1,h.2.2]

theorem mx_opp (u : Mask K) (a b : Bool) :
    mx (mx u (flat K a)) (flat K b) = if a = b then u else complement u := by
  cases a <;> cases b <;> funext i <;> simp [mx,flat,complement]

theorem mx_diag (u : Mask K) : mx u u = flat K false := by funext i; simp [mx,flat]

theorem sum_normals (hk : 0 < K) (u : Mask K) (f : Mask K → ℝ)
    (hh : ∀ v, mx v u ≠ flat K false → mx v u ≠ flat K true → f v = 0) :
    ∑ v, f v = f (mx u (flat K false)) + f (mx u (flat K true)) := by
  let e : Mask K ≃ Mask K := ⟨mx u,mx u,mx_cancel u,mx_cancel u⟩
  rw [← e.sum_comp f]
  apply sum_flats hk
  intro v h1 h2
  apply hh
  · rw [mx_comm,show e v = mx u v from rfl,mx_cancel]; exact h1
  · rw [mx_comm,show e v = mx u v from rfl,mx_cancel]; exact h2

namespace Law
variable (P Q : Law K m p)

def even (e : Bool) := if e then P.c else P.a

theorem prob_even (e) : P.prob (flat K e,false) = P.even e := by
  cases e <;> simp [prob,site,even,flat_ne P.posK]

theorem prob_single {u : Mask K} (hi : interior u) : P.prob (u,true) = p := by
  obtain ⟨h1,h2⟩ := interior_not_flat hi P.posK
  simp [prob,site,single,h1,h2,hi]

theorem prob_end (e : Bool) : P.prob (flat K e,true) = P.b := by
  cases e <;> simp [prob,site,single]

theorem invalid_even {u : Mask K} (h : u ≠ flat K false) (h' : u ≠ flat K true) :
    P.prob (u,false) = 0 := by simp [prob,site,h,h']

theorem single_power (d : ℕ) (hd : 0 < d) :
    ∑ u, P.prob (u,true)^d = 2*P.b^d + (K-1:ℝ)*p^d := by
  classical
  have h (u : Mask K) :
      P.prob (u,true)^d = (if u = flat K false then P.b^d else 0) +
        (if u = flat K true then P.b^d else 0) + (if interior u then p^d else 0) := by
    by_cases hi : interior u
    · obtain ⟨h1,h2⟩ := interior_not_flat hi P.posK
      simp [P.prob_single hi,h1,h2,hi]
    by_cases h1 : u = flat K false
    · rw [if_pos h1,if_neg hi,h1,P.prob_end,if_neg (flat_ne P.posK).symm]; ring
    by_cases h2 : u = flat K true
    · rw [if_neg h1,if_neg hi,if_pos h2,h2,P.prob_end]; ring
    simp [prob,site,single,h1,h2,hi,zero_pow hd.ne']
  simp only [h,Finset.sum_add_distrib,mid_sum (K := K) (fun _ => p^d)]
  simp [Nat.cast_sub P.posK]; ring

theorem constant_opt (z : Site K) : P.opt (clean (fun _ => z)) = false := by
  let x : Pattern K m := fun _ => z
  have he (l : Bool) : P.tab (clean x) l = ∑ u, P.prob (u,l)^(2*m+1) := by
    let e : Mask K ≃ Mask K := ⟨mx z.1,mx z.1,mx_cancel z.1,mx_cancel z.1⟩
    have ht : l = ((l ^^ z.2) ^^ label x) := by
      change l = ((l ^^ z.2) ^^ z.2)
      simp
    calc
      _ = P.tab (clean x) ((l ^^ z.2) ^^ label x) := congrArg _ ht
      _ = _ := by
        rw [shifted_score,← e.sum_comp (fun u => P.prob (u,l)^(2*m+1))]
        apply Finset.sum_congr rfl
        intro u _
        simp [x,move,mx_comm u z.1,e]
  have hf : P.a^(2*m+1) ≤ P.tab (clean x) false := by
    rw [he]
    apply le_trans _ (Finset.single_le_sum (fun i _ => pow_nonneg (P.prob_nn _) _)
      (Finset.mem_univ (flat K false)))
    rw [prob_even]; exact le_rfl
  have hg : P.tab (clean x) true < P.a^(2*m+1) := by
    rw [he,P.single_power _ (by omega)]
    have hp := P.hp
    calc
      _ ≤ (K+1:ℝ)*p^(2*m+1) := by nlinarith [pow_le_pow_left₀ P.hb.le P.hb' (2*m+1)]
      _ < 2^(2*m+1)*p^(2*m+1) := mul_lt_mul_of_pos_right P.hd (by positivity)
      _ < _ := by rw [← mul_pow]; exact pow_lt_pow_left₀ P.ha (by positivity) (by omega)
  exact decide_eq_false (not_lt.mpr (hg.le.trans hf))

theorem spoke_same {u : Mask K} (hi : interior u) (e : Bool) {R : Finset (Places m)}
    (hr : R.Nonempty) (ht : R ≠ Finset.univ) :
    P.tab (clean (spoke u e R)) (label (spoke u e R)) = p^R.card * P.even e^(2*m+1-R.card) := by
  have h := P.shifted_score (spoke u e R) false
  simp only [Bool.false_xor] at h
  rw [h,sum_flats P.posK]
  · have he : mx (flat K true) u = complement u := by funext i; simp [mx,flat,complement]
    have hz : mx (flat K false) u = u := by funext i; simp [mx,flat]
    have hn : P.prob (complement u,true) = 0 := not_complement P.posK hi _ _
    rw [spoke_prod u e R (fun z => P.prob (move (flat K false) false z)),
      spoke_prod u e R (fun z => P.prob (move (flat K true) false z))]
    simp [move,hz,he,hn,flat_mx,P.prob_single hi,P.prob_even,
      zero_pow (Finset.card_pos.mpr hr).ne']
  · intro v h1 h2
    obtain ⟨i,hi'⟩ := Finset.not_subset.mp
      (show ¬Finset.univ ⊆ R from fun hh => ht (Finset.eq_univ_of_forall fun j => hh (Finset.mem_univ _)))
    apply Finset.prod_eq_zero hi'.1
    simp only [spoke,if_neg hi'.2,move,Bool.false_xor,prob,flat_bad v e h1 h2]

theorem spoke_flip {u : Mask K} (hi : interior u) (e : Bool) {R : Finset (Places m)}
    (hr : R.Nonempty) (ht : R ≠ Finset.univ) :
    P.tab (clean (spoke u e R)) (!label (spoke u e R)) = P.even e^R.card * p^(2*m+1-R.card) := by
  have h := P.shifted_score (spoke u e R) true
  simp only [Bool.true_xor] at h
  have hd : 0 < 2*m+1-R.card := by
    have hc := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ht)
    rw [Finset.card_univ,Fintype.card_fin] at hc; omega
  rw [h,sum_normals P.posK u]
  · have hg (t) : (∏ i, P.prob (move (mx u (flat K t)) true (spoke u e R i))) =
        if t = e then P.even e^R.card * p^(2*m+1-R.card) else 0 := by
      have h0 : mx (mx u (flat K t)) u = flat K t := by rw [mx_comm _ u,mx_cancel]
      have hn : P.prob (complement u,true) = 0 := not_complement P.posK hi _ _
      rw [spoke_prod u e R (fun z => P.prob (move (mx u (flat K t)) true z))]
      by_cases ht' : t = e
      · subst t; simp [move,h0,mx_opp,P.prob_even,P.prob_single hi]
      simp [move,h0,mx_opp,ht',hn,zero_pow hd.ne']
    rw [hg,hg]; cases e <;> simp
  · intro v h1 h2
    obtain ⟨i,hi'⟩ := hr
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa only [spoke,if_pos hi',move,Bool.true_xor,Bool.not_true] using P.invalid_even h1 h2

theorem opt_wrong (x : Pattern K m)
    (h : P.tab (clean x) (label x) < P.tab (clean x) (!label x)) : P.opt (clean x) ≠ label x :=
  ml_forced P.prob 0 _ _ h

theorem opt_right (x : Pattern K m)
    (h : P.tab (clean x) (!label x) < P.tab (clean x) (label x)) : P.opt (clean x) = label x := by
  have h' := ml_forced P.prob 0 (clean x) (!label x) (by rw [Bool.not_not]; exact h)
  change P.opt (clean x) ≠ !label x at h'
  revert h'; cases P.opt (clean x) <;> cases label x <;> decide

theorem pow_gap {a b : ℝ} (hb : 0 < b) (ha : b < a) {k j : ℕ} (hk : k < j) :
    a^k*b^j < b^k*a^j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk.le
  have h0 : 0 < a := hb.trans ha
  have hi : i ≠ 0 := by omega
  rw [pow_add,pow_add]
  nlinarith only [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha hb.le hi)
    (show 0 < b^k*a^k by positivity)]

def wrongSpoke (m : ℕ) (e : Bool) (k : ℕ) : Prop := if e then k ≤ m else m < k

theorem spoke_error {u : Mask K} (hi : interior u) {e : Bool} {R : Finset (Places m)}
    (hr : R.Nonempty) (ht : R = Finset.univ → e = false) :
    P.opt (clean (spoke u e R)) ≠ label (spoke u e R) ↔ wrongSpoke m e R.card := by
  by_cases hu : R = Finset.univ
  · rw [ht hu,hu,show spoke u false (Finset.univ : Finset (Places m)) = fun _ => (u,true)
      by funext i; simp [spoke],P.constant_opt]
    simp [wrongSpoke,show label (fun _ : Places m => ((u,true) : Site K)) = true from rfl]
    omega
  have hh : p < P.a := by linarith [P.ha,P.hp]
  by_cases hc : m < R.card
  · have h : 2*m+1-R.card < R.card := by omega
    cases e
    · refine iff_of_true (P.opt_wrong _ ?_) hc
      rw [spoke_same P hi _ hr hu,spoke_flip P hi _ hr hu,mul_comm (p ^ R.card),mul_comm (P.even false ^ R.card)]
      exact pow_gap P.hp hh h
    · refine iff_of_false (not_not.mpr (P.opt_right _ ?_)) (not_le.mpr hc)
      rw [spoke_same P hi _ hr hu,spoke_flip P hi _ hr hu,mul_comm (P.even true ^ R.card),mul_comm (p ^ R.card)]
      exact pow_gap P.hc P.hc' h
  · have h : R.card < 2*m+1-R.card := by omega
    cases e
    · refine iff_of_false (not_not.mpr (P.opt_right _ ?_)) hc
      rw [spoke_same P hi _ hr hu,spoke_flip P hi _ hr hu]
      exact pow_gap P.hp hh h
    · refine iff_of_true (P.opt_wrong _ ?_) (le_of_not_gt hc)
      rw [spoke_same P hi _ hr hu,spoke_flip P hi _ hr hu]
      exact pow_gap P.hc P.hc' h

end Law


end
end RenewalQEC.Distance
