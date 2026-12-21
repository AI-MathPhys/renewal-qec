import RenewalQEC.DistanceEndpoints

/-! # Supplement F. The waiting-time law in cumulative coordinates

Take differences of successive cumulative parities, starting from zero.
The last cumulative parity is the logical bit of the site.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

def prefixWord (z : Site K) : Fin (K+1) → Bool := Fin.snoc z.1 z.2

def faults (z : Site K) : Fin (K+1) → Bool :=
  Fin.cons (prefixWord z 0) (fun i => prefixWord z i.castSucc ^^ prefixWord z i.succ)

theorem faults_injective (K : ℕ) : Function.Injective (faults (K := K)) := by
  intro x y h
  have ht (i : Fin (K+1)) : prefixWord x i = prefixWord y i := by
    induction i using Fin.induction with
    | zero => simpa [faults] using congrFun h 0
    | succ j ih =>
      have hh := congrFun h j.succ
      simpa [faults,ih] using hh
  exact Prod.ext (funext fun i => by simpa [prefixWord] using ht i.castSucc)
    (by simpa [prefixWord] using ht (Fin.last K))

def wordEquiv (K : ℕ) : Site K ≃ (Fin (K+1) → Bool) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨faults_injective K, by simp [Site,Mask,pow_succ]⟩)

def support (z : Site K) := wordSupport (faults z)

theorem support_injective (K : ℕ) : Function.Injective (support (K := K)) := by
  intro x y h
  apply faults_injective
  simpa [support,subsetWord_wordSupport] using congrArg subsetWord h

theorem boundary_support (hk : 0 < K) (t : Bool) (b : Bool) :
    support (flat K t,b) = (if t then {0} else ∅) ∪
      (if t ^^ b then {Fin.last K} else ∅) := by
  have h (i : Fin (K+1)) :
      prefixWord (flat K t,b) i = if i = Fin.last K then b else t := by
    cases i using Fin.lastCases <;> simp [prefixWord,flat]
  ext i
  cases i using Fin.cases with
  | zero =>
    have hh : (0 : Fin (K+1)) ≠ Fin.last K := by simp [Fin.ext_iff]; omega
    cases t <;> cases b <;>
      simp [support,wordSupport,faults,h,hh]
  | succ j =>
    simp only [support,wordSupport,Finset.mem_filter,Finset.mem_univ,true_and,faults,Fin.cons_succ,h]
    cases t <;> cases b <;> by_cases hh : j.succ = Fin.last K <;>
      simp [hh,hk.ne']

theorem step_support (t : Fin (K+1)) :
    support (stepMask K t.val,true) = {t} := by
  have h (i : Fin (K+1)) :
      prefixWord (stepMask K t.val,true) i = decide (t.val ≤ i.val) := by
    cases i using Fin.lastCases with
    | last => simp [prefixWord,show t.val ≤ K by omega]
    | cast j => simp [prefixWord,stepMask]
  ext i
  cases i using Fin.cases with
  | zero =>
    simp only [support,wordSupport,Finset.mem_filter,Finset.mem_univ,true_and,faults,
      Fin.cons_zero,h,Finset.mem_singleton,decide_eq_true_eq,Fin.ext_iff,Fin.val_zero]
    omega
  | succ j =>
    simp only [support,wordSupport,Finset.mem_filter,Finset.mem_univ,true_and,
      faults,Fin.cons_succ,h,Finset.mem_singleton,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
    by_cases ht : t.val ≤ j.val <;> by_cases hu : t.val ≤ j.val+1 <;> simp [ht,hu] <;> omega

theorem word_law (hk : 2 ≤ K) (p v : ℝ) {r : ℕ → ℝ}
    (hz : ∀ k, 1 ≤ k → k < K → r k = 0) (hr : r K = v) (z : Site K) :
    wordProb p r (wordEquiv K z) = source K p v z := by
  classical
  have hk' : 0 < K := by omega
  have ha : support (flat K false,false) = ∅ := by simp [boundary_support hk']
  have hb : support (flat K true,true) = {0} := by simp [boundary_support hk']
  have hc : support (flat K false,true) = {Fin.last K} := by simp [boundary_support hk']
  have hd : support (flat K true,false) = {0,Fin.last K} := by simp [boundary_support hk']
  rw [wordProb_deadTime_succ hk p v hz hr]
  change (if support z = ∅ then 1-((K:ℝ)+1)*p+p*v else
    if support z = {0} ∨ support z = {Fin.last K} then p*(1-v) else
    if (support z).card = 1 then p else if support z = {0,Fin.last K} then p*v else 0) = _
  split
  · rename_i h; have hx := support_injective K (h.trans ha.symm)
    rw [hx]; simp [source,renewal,site]; ring
  rename_i he
  split
  · rename_i h
    rcases h with h|h
    · rw [support_injective K (h.trans hb.symm)]; simp [source,renewal,site,single]
    · rw [support_injective K (h.trans hc.symm)]; simp [source,renewal,site,single]
  rename_i hn
  split
  · rename_i h
    obtain ⟨t,ht⟩ := Finset.card_eq_one.mp h
    have ht0 : t ≠ 0 := fun e => hn (Or.inl (by rw [ht,e]))
    have ht1 : t ≠ Fin.last K := fun e => hn (Or.inr (by rw [ht,e]))
    have hi : interior (stepMask K t.val) := by
      have hl : t.val ≠ 0 := fun he => ht0 (Fin.ext he)
      have hu : t.val ≠ K := fun he => ht1 (Fin.ext he)
      refine ⟨⟨t.val-1,by omega⟩,?_⟩
      simp [Nat.sub_add_cancel (show 1 ≤ t.val by omega)]
    obtain ⟨h1,h2⟩ := interior_not_flat hi hk'
    rw [support_injective K (ht.trans (step_support t).symm)]
    simp [source,renewal,site,single,h1,h2,hi]
  rename_i hs
  split
  · rename_i h
    rw [support_injective K (h.trans hd.symm)]; simp [source,renewal,site,flat_ne hk']
  rename_i hf
  rcases z with ⟨u,_|_⟩
  · have h1 : u ≠ flat K false := by rintro rfl; exact he ha
    have h2 : u ≠ flat K true := by rintro rfl; exact hf hd
    simp [source,renewal,site,h1,h2]
  · have h1 : u ≠ flat K false := by rintro rfl; exact hn (Or.inr hc)
    have h2 : u ≠ flat K true := by rintro rfl; exact hn (Or.inl hb)
    have hi : ¬interior u := by
      rintro ⟨i,rfl⟩
      have ht := step_support (K := K) ⟨i.val+1,by omega⟩
      exact hs (by rw [show support (stepMask K (i.val+1),true) = _ from ht]; simp)
    simp [source,renewal,site,single,h1,h2,hi]

theorem waiting_source (hk : 2 ≤ K) {p v : ℝ} (hp : 0 < p)
    (hr : p < 1/((K:ℝ)+1)) (hv : 0 ≤ v) (hv' : v < 1) (z : Site K) :
    let L := deadTimeWaitingLaw hk hp hr hv hv'
    wordProb L.rate (returnProb L.pmf) (wordEquiv K z) = source K p v z := by
  obtain ⟨h1,h2⟩ := deadTimeWaitingLaw_returnProb hk hp hr hv hv'
  simpa only [deadTimeWaitingLaw_rate] using word_law hk p v h1 h2 z


end
end RenewalQEC.Distance
