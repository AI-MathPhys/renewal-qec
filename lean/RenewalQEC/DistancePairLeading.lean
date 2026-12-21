import RenewalQEC.DistancePairModel

/-! # Supplement A.6. First-order expansion at arbitrary readout scaling -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace LinearPair


variable {K : ℕ}

variable {ι : Type} {l : Filter ι} {p v q : ι → ℝ} {w : ℝ}

def degree (x : Hist K) := x.1.isSome.toNat + x.2.1.isSome.toNat +
  x.2.2.1.isSome.toNat + x.2.2.2.card

def factor (p v : ℝ) : Atom K → ℝ
  | none => quietMass K p v
  | some none => v
  | some (some t) => rate v t

def amplitude (p v : ℝ) (x : Hist K) :=
  factor p v x.1 * factor p v x.2.1 * factor p v x.2.2.1 *
    ((1/2)^x.2.2.2.card * (1-p/2)^(K+1-x.2.2.2.card))

theorem factorized (p v : ℝ) (x : Hist K) : joint p v x = p^degree x * amplitude p v x := by
  have he (a : Atom K) : mass p v a = p^a.isSome.toNat * factor p v a := by
    rcases a with _|_|t <;> simp [factor,mass]
  simp only [joint,he,degree,amplitude,pow_add,show p/2 = p*(1/2) by ring,mul_pow]
  ring

theorem amplitude_limit (hp : Tendsto p l (𝓝 0)) (hv : Tendsto v l (𝓝 w)) (x : Hist K) :
    Tendsto (fun i => amplitude (p i) (v i) x) l (𝓝 (amplitude 0 w x)) := by
  have hf (a : Atom K) : Tendsto (fun i => factor (p i) (v i) a) l (𝓝 (factor 0 w a)) := by
    rcases a with _|_|t
    · exact ((hp.const_mul (K:ℝ)).const_sub 1).sub (hp.mul (hv.const_sub 1))
    · exact hv
    · simp only [factor,rate]; split_ifs
      · exact hv.const_sub 1
      · exact tendsto_const_nhds
  exact (((hf _).mul (hf _)).mul (hf _)).mul (tendsto_const_nhds.mul
    (((hp.div_const 2).const_sub 1).pow _))

theorem read_limit (hq : Tendsto q l (𝓝 0)) (u z : Mask K) :
    Tendsto (fun i => readout (q i) u z) l (𝓝 (if u = z then 1 else 0)) := by
  have he : readout 0 u z = if u = z then 1 else 0 := by
    split
    · rename_i h; subst z; simp [readout]
    · rename_i h; obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  rw [← he]
  unfold readout
  refine tendsto_finsetProd _ fun _ _ => ?_
  split_ifs
  · exact hq.const_sub 1
  · exact hq

theorem emission_limit (hq : Tendsto q l (𝓝 0)) (x : Hist K) (y : Rec K) (d : Bool) :
    Tendsto (fun i => emission (q i) x y d) l (𝓝 (if observe x = (y,d) then 1 else 0)) := by
  have ht := (read_limit hq (observe x).1.2.1 y.2.1).mul
    (read_limit hq (observe x).1.2.2 y.2.2)
  simp only [emission]
  split_ifs with h g
  · simpa [g] using ht
  · have he : (observe x).1.2.1 ≠ y.2.1 ∨ (observe x).1.2.2 ≠ y.2.2 :=
      or_iff_not_imp_left.mpr fun hn he => g (Prod.ext (Prod.ext h.2
        (Prod.ext (not_not.mp hn) he)) h.1)
    rcases he with he|he <;> simpa [he] using ht
  · rename_i g; exact False.elim (h (by rw [g]; simp))
  · exact tendsto_const_nhds

def coeff (w : ℝ) (x : Hist K) (y : Rec K) (d : Bool) :=
  if degree x = 1 ∧ observe x = (y,d) then amplitude 0 w x else 0

def regular (y : Rec K) (d : Bool) := y.1 ≠ (false,false) ∨ d = true

theorem contribution (hk : 0 < K) (hp : Tendsto p l (𝓝[>] 0))
    (hv : Tendsto v l (𝓝 w)) (hq : Tendsto q l (𝓝 0)) (x : Hist K)
    (y : Rec K) (d : Bool) (hr : regular y d) :
    Tendsto (fun i => joint (p i) (v i) x * emission (q i) x y d / p i) l
      (𝓝 (coeff w x y d)) := by
  by_cases he : degree x = 0
  · rcases x with ⟨a,b,c,F⟩
    have ha : a = none ∧ b = none ∧ c = none ∧ F = ∅ := by
      cases a <;> cases b <;> cases c <;> simp [degree] at he ⊢; tauto
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ha
    have hn : ¬(d = false ∧ (false,false) = y.1) := by unfold regular at hr; grind
    simp [emission,observe,state,pair_empty hk,hn,coeff,he]
    exact tendsto_const_nhds
  have h0 := hp.mono_right nhdsWithin_le_nhds
  have ht := ((h0.pow (degree x - 1)).mul (amplitude_limit h0 hv x)).mul
    (emission_limit hq x y d)
  have hl : (0:ℝ)^(degree x-1) * amplitude 0 w x *
      (if observe x = (y,d) then 1 else 0) = coeff w x y d := by
    by_cases hg : degree x = 1
    · by_cases hu : observe x = (y,d) <;> simp [coeff,hg,hu]
    · simp [coeff,hg,zero_pow (by omega : degree x-1 ≠ 0)]
  rw [hl] at ht
  refine ht.congr' ?_
  filter_upwards [hp.eventually self_mem_nhdsWithin] with i hi
  have hp' : 0 < p i := hi
  simp only [factorized,pow_sub₀ _ hp'.ne' (by omega : 1 ≤ degree x),pow_one]
  ring

theorem leading (hk : 0 < K) (hp : Tendsto p l (𝓝[>] 0))
    (hv : Tendsto v l (𝓝 w)) (hq : Tendsto q l (𝓝 0))
    (y : Rec K) (d : Bool) (hr : regular y d) :
    Tendsto (fun i => table K (p i) (v i) (q i) y d / p i) l
      (𝓝 (∑ x, coeff w x y d)) := by
  simp only [table,Finset.sum_div]
  exact tendsto_finsetSum _ fun x _ => contribution hk hp hv hq x y d hr

end LinearPair

end
end RenewalQEC.Distance
