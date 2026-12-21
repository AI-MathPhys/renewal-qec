import RenewalQEC.DistanceDecoder

/-! # F.4. The matched Markov prior and the noisy gap for law B -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

def boundaryWord (K : ℕ) (z : Boundary) : Site K := (flat K z.1, z.1 ^^ z.2)

def markov (K : ℕ) (h p : ℝ) := renewal K h p (p/(h+p))

theorem boundary_injective (hk : 0 < K) : Function.Injective (boundaryWord K) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h1 : a = c := congrFun (congrArg Prod.fst h) ⟨0,hk⟩
  have h2 : (a ^^ b) = (c ^^ d) := congrArg Prod.snd h
  subst c
  simp at h2
  exact Prod.ext rfl h2

theorem boundary_B (hk : 0 < K) {h p : ℝ} (hp : 0 < p) (hh : p < h) (z : Boundary) :
    renewal K h p (3/4) (boundaryWord K z) = boundaryMass h p z := by
  have hh0 := hp.trans hh
  rcases z with ⟨_ | _,_ | _⟩ <;>
    simp [renewal,site,single,boundaryWord,boundaryMass,bern,flat_ne hk] <;>
    field_simp <;> ring

theorem markov_nn {h p : ℝ} (hp : 0 < p) (hh : p < h) (z : Site K) :
    0 ≤ markov K h p z :=
  renew_nn hp hh (div_pos hp (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)) z

def bitMass (h p : ℝ) (b : Bool) := if b then p else h

theorem markov_boundary (hk : 0 < K) {h p : ℝ} (hp : 0 < p) (hh : p < h) (z : Boundary) :
    markov K h p (boundaryWord K z) = bitMass h p z.1 * bitMass h p z.2 / (h+p) := by
  have hh0 := hp.trans hh
  rcases z with ⟨_ | _,_ | _⟩ <;>
    simp [markov,renewal,site,single,boundaryWord,bitMass,flat_ne hk] <;>
    field_simp <;> ring

theorem first_flipped (K : ℕ) (z : Boundary) :
    flipSite (flat K true) (boundaryWord K z) = boundaryWord K (!z.1,z.2) := by
  rcases z with ⟨_ | _,_ | _⟩ <;> rfl

theorem competitor_pos (hk : 0 < K) {h p : ℝ} (hp : 0 < p) (hh : p < h) (z : Boundary) :
    0 < markov K h p (flipSite (flat K true) (boundaryWord K z)) := by
  rw [first_flipped, markov_boundary hk hp hh]
  have hh0 := hp.trans hh
  unfold bitMass
  split_ifs <;> positivity

def markovRatio (K : ℕ) (h p : ℝ) :=
  ratioAt (boundaryWord K) (markov K h p) (flat K true)

theorem classify_even (hk : 0 < K) {h p : ℝ} (hp : 0 < p) (hh : p < h) (u : Mask K) :
    (fun z => markovRatio K h p z u) = zeroShift h p ∨
    (fun z => markovRatio K h p z u) = bothShift h p ∨
    ∃ z, markovRatio K h p z u = 0 := by
  have hh0 := hp.trans hh
  by_cases h0 : u = flat K false
  · left
    subst u
    funext z
    rw [markovRatio,ratioAt,first_flipped,(mx_const _).1]
    change markov K h p (boundaryWord K z) / _ = _
    rw [markov_boundary hk hp hh,markov_boundary hk hp hh]
    rcases z with ⟨_ | _,_ | _⟩ <;> simp [bitMass,zeroShift] <;> field_simp
  by_cases h1 : u = flat K true
  · right; left
    subst u
    funext z
    have he : (mx (boundaryWord K z).1 (flat K true),(boundaryWord K z).2) =
        boundaryWord K (!z.1,!z.2) := by rcases z with ⟨_ | _,_ | _⟩ <;> rfl
    rw [markovRatio,ratioAt,first_flipped,he,markov_boundary hk hp hh,markov_boundary hk hp hh]
    rcases z with ⟨_ | _,_ | _⟩ <;> simp [bitMass,bothShift] <;> field_simp
  right; right
  refine ⟨(false,false),?_⟩
  have he : mx (flat K false) u = u := by funext i; simp [mx,flat]
  simp [markovRatio,ratioAt,boundaryWord,he,markov,renewal,site,h0,h1]

/-- S12 for nearest-neighbor noisy checks, with all finite likelihood
estimates discharged. The edge count n is d-1. -/
theorem noisy_markov_gap (hk : 2 ≤ K) {p : ℝ} (hp : 0 < p)
    (hr : p < 1/((K:ℝ)+2)) :
    let h := 1-K*p
    let B := renewal K h p (3/4)
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 ≤ q → q < q₀ →
      PositiveGap (deploy B (markov K h p) q) (oracle B q) := by
  let h := 1-K*p
  let B := renewal K h p (3/4)
  let Q := markov K h p
  have hk' : 0 < K := by omega
  have hh : p < h := by
    have := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+2)).mp hr
    unfold h; nlinarith
  have hb : ∀ z, 0 ≤ B z := renew_nn hp hh (by norm_num) (by norm_num)
  have hq : ∀ z, 0 ≤ Q z := markov_nn hp hh
  have hc := competitor_pos hk' hp hh
  have hR : ∀ z u, 0 ≤ markovRatio K h p z u :=
    fun z u => div_nonneg (hq _) (hc z).le
  apply lawB_noisy_gap hp hh hR (classify_even hk' hp hh)
    (fun n => (increments K n).symm) (deploy B Q) (oracle B)
    (fun q _ z => wordLoss B Q q (boundaryWord K ∘ z))
  intro q h0 h1
  have hq' : q ∈ Set.Icc (0:ℝ) 1 := ⟨h0,by linarith⟩
  constructor
  · have ha : 0 < h-p/4 := by linarith
    have hm := affinity_max (b := p*(1-3/4)) hk
      (show 0 ≤ h-p*(1-3/4) by linarith) (show 0 ≤ p*(3/4) by linarith) hp.le (by linarith)
    have he : idealBase (h-p*(1-3/4)) (p*(1-3/4)) (p*(3/4)) p =
        2*Real.sqrt ((h-p/4)*p) := by
      rw [show p*(1-3/4) = p/4 by ring, show p*(3/4) = 3*p/4 by ring, lawB_base hp hh]
    rw [he] at hm
    obtain ⟨hu,u,hu'⟩ := hm
    have he' : 0 < oddAffinity B B u := hu'.symm ▸ (by positivity : 0 < 2*Real.sqrt ((h-p/4)*p))
    exact ⟨_,fun n => ⟨oracle_positive hb he' hq' n,
      chain_oracle_upper hb hq' (by positivity) hu n⟩⟩
  · intro n
    refine ⟨restrict_words hb Q hq' n _ (boundary_injective hk'),fun _ =>
      wordLoss_nn hb Q hq'.2 _,fun z hz => ?_⟩
    have hw := class_forces_error (boundaryWord K) Q hq (flat K true) hc h0 (by linarith) z hz
    rw [wordLoss,if_neg hw]
    unfold iidMass
    exact le_of_eq (congrArg ((1-q)^(K*n) * ·) (Finset.prod_congr rfl fun i _ =>
      (boundary_B hk' hp hh (z i)).symm))

end
end RenewalQEC.Distance
