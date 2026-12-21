import RenewalQEC.DistanceChainFloor
import RenewalQEC.DistanceExponents

/-! # F.3. Exact law of one site in prefix coordinates

A singleton in round t+1 produces the step t ≤ i at intermediate time i.
The two endpoint singles give the constant masks. The two even words are
the zero history and the double endpoint fault.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

def flat (K : ℕ) (b : Bool) : Mask K := fun _ => b

def stepMask (K t : ℕ) : Mask K := fun i => decide (t ≤ i.val)

def interior (u : Mask K) : Prop := ∃ t : Fin (K-1), u = stepMask K (t.val+1)

open scoped Classical in
def single (b p : ℝ) (u : Mask K) :=
  if u = flat K false ∨ u = flat K true then b else if interior u then p else 0

def site (K : ℕ) (a b c p : ℝ) (z : Site K) :=
  if z.2 then single b p z.1 else
    if z.1 = flat K false then a else if z.1 = flat K true then c else 0

def renewal (K : ℕ) (h p v : ℝ) := site K (h-p*(1-v)) (p*(1-v)) (p*v) p

theorem flat_ne (hk : 0 < K) : flat K true ≠ flat K false :=
  fun h => (show true ≠ false by decide) (congrFun h ⟨0,hk⟩)

theorem interior_ends {u : Mask K} (hi : interior u) (hk : 0 < K) :
    u ⟨0,hk⟩ = false ∧ u ⟨K-1,by omega⟩ = true := by
  obtain ⟨t,rfl⟩ := hi
  simp [stepMask]

theorem interior_not_flat {u : Mask K} (hi : interior u) (hk : 0 < K) :
    u ≠ flat K false ∧ u ≠ flat K true := by
  obtain ⟨a,b⟩ := interior_ends hi hk
  constructor
  · intro he; rw [he] at b; contradiction
  · intro he; rw [he] at a; contradiction

theorem interior_first (hk : 2 ≤ K) : interior (stepMask K 1) :=
  ⟨⟨0,by omega⟩,rfl⟩

theorem site_nn {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (z : Site K) : 0 ≤ site K a b c p z := by
  unfold site single
  split_ifs <;> first | assumption | exact le_rfl

theorem renew_nn {h p v : ℝ} (hp : 0 < p) (hh : p < h) (hv : 0 < v) (hv' : v < 1)
    (z : Site K) : 0 ≤ renewal K h p v z :=
  site_nn (by nlinarith) (mul_nonneg hp.le (by linarith)) (mul_nonneg hp.le hv.le) hp.le z

theorem even_sum (hk : 0 < K) (a c : ℝ) (f : Mask K → ℝ) :
    ∑ u : Mask K, Real.sqrt ((if u = flat K false then a else
      if u = flat K true then c else 0) * f u) =
    Real.sqrt (a*f (flat K false)) + Real.sqrt (c*f (flat K true)) := by
  have hs (u : Mask K) : Real.sqrt ((if u = flat K false then a else
      if u = flat K true then c else 0) * f u) =
      (if u = flat K false then Real.sqrt (a*f u) else 0) +
      (if u = flat K true then Real.sqrt (c*f u) else 0) := by
    by_cases h : u = flat K false
    · simp [h,(flat_ne hk).symm]
    · by_cases g : u = flat K true <;> simp [h,g,flat_ne hk]
  simp_rw [hs, Finset.sum_add_distrib]
  simp

def complement (u : Mask K) : Mask K := fun i => !u i

theorem mx_const (u : Mask K) :
    mx u (flat K false) = u ∧ mx u (flat K true) = complement u := by
  constructor <;> funext i <;> simp [mx,flat,complement]

theorem affinity_formula (hk : 0 < K) (a b c p a' b' c' p' : ℝ) (u : Mask K) :
    oddAffinity (site K a b c p) (site K a' b' c' p') u =
      Real.sqrt (a*single b' p' u) + Real.sqrt (c*single b' p' (complement u)) +
      (Real.sqrt (a'*single b p u) + Real.sqrt (c'*single b p (complement u))) := by
  let e : Mask K ≃ Mask K :=
    ⟨mx u, mx u, mx_cancel u, mx_cancel u⟩
  let A := site K a b c p
  let B := site K a' b' c' p'
  let f := fun x => Real.sqrt (A (x,false) * B (mx u x,true))
  let g := fun x => Real.sqrt (A (x,true) * B (mx u x,false))
  have he : oddAffinity A B u = (∑ x, f x) + ∑ x, g (e x) := by
    rw [e.sum_comp, ← Finset.sum_add_distrib, oddAffinity, siteAffinity, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_bool, add_comm]; rfl
  have hg (x) : g (e x) = Real.sqrt (B (x,false)*A (mx u x,true)) := by
    simp [g,e,mx_cancel,mul_comm]
  rw [he]
  simp_rw [hg]
  exact congrArg₂ (· + ·)
    (by simpa only [(mx_const u).1,(mx_const u).2] using
      even_sum hk a c (fun x => single b' p' (mx u x)))
    (by simpa only [(mx_const u).1,(mx_const u).2] using
      even_sum hk a' c' (fun x => single b p (mx u x)))

theorem affinity_max (hk : 2 ≤ K) {a b c p : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hca : c ≤ a) :
    (∀ u, oddAffinity (site K a b c p) (site K a b c p) u ≤ idealBase a b c p) ∧
    ∃ u, oddAffinity (site K a b c p) (site K a b c p) u = idealBase a b c p := by
  have hk' : 0 < K := by omega
  let H := oddAffinity (site K a b c p) (site K a b c p)
  have he (u : Mask K) (h : u = flat K false ∨ u = flat K true) :
      H u = 2*Real.sqrt b*(Real.sqrt a+Real.sqrt c) := by
    have h1 : single b p u = b := by simp [single,h]
    have h2 : single b p (complement u) = b := by
      rcases h with rfl|rfl
      · change single b p (flat K true) = b; simp [single]
      · change single b p (flat K false) = b; simp [single]
    unfold H
    rw [affinity_formula hk',h1,h2,Real.sqrt_mul ha,Real.sqrt_mul hc]; ring
  have hi (u : Mask K) (h : interior u) : H u = 2*Real.sqrt (a*p) := by
    obtain ⟨hf,ht⟩ := interior_not_flat h hk'
    obtain ⟨h0,h1⟩ := interior_ends h hk'
    have h2 : ¬ interior (complement u) := by
      intro he'
      have ht' := (interior_ends he' hk').1
      simp [complement,h0] at ht'
    have h3 : complement u ≠ flat K false := fun he' => by
      have := congrFun he' ⟨0,hk'⟩; simp [complement,h0,flat] at this
    have h4 : complement u ≠ flat K true := fun he' => by
      have := congrFun he' ⟨K-1,by omega⟩; simp [complement,h1,flat] at this
    unfold H
    rw [affinity_formula hk']
    simp [single,hf,ht,h,h2,h3,h4]; ring
  constructor
  · intro u
    by_cases h : u = flat K false ∨ u = flat K true
    · exact (he u h).le.trans (le_max_right _ _)
    by_cases hj : interior u
    · exact (hi u hj).le.trans (le_max_left _ _)
    have h1 : single b p u = 0 := by simp [single,h,hj]
    have h2 : ¬ (complement u = flat K false ∨ complement u = flat K true) := by
      rintro (hx|hx)
      · exact h (Or.inr (by funext i; have := congrFun hx i; simpa [complement,flat] using this))
      · exact h (Or.inl (by funext i; have := congrFun hx i; simpa [complement,flat] using this))
    apply le_trans _ (le_max_left _ _)
    rw [affinity_formula hk',h1]
    have hl := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hca hp)
    by_cases hj' : interior (complement u) <;> simp [single,h2,hj']; linarith [Real.sqrt_nonneg (a*p)]
  · rcases le_total (2*Real.sqrt (a*p)) (2*Real.sqrt b*(Real.sqrt a+Real.sqrt c)) with hl|hl
    · exact ⟨_,(he _ (Or.inl rfl)).trans (max_eq_right hl).symm⟩
    · exact ⟨_,(hi _ (interior_first hk)).trans (max_eq_left hl).symm⟩

set_option maxHeartbeats 500000 in
/-- The S10 oracle root, including the finite shift maximization, for the
actual noiseless syndrome table. Distance d = n+1 need not be odd. -/
theorem ideal_oracle_root (hk : 2 ≤ K) {h p v : ℝ} (hp : 0 < p) (hh : p < h)
    (hv : 0 < v) (hv' : v < 1) :
    Tendsto (fun n : ℕ => (oracle (renewal K h p v) 0 n)^(((n+1:ℕ):ℝ)⁻¹))
      atTop (𝓝 (idealBase (h-p*(1-v)) (p*(1-v)) (p*v) p)) := by
  let P := renewal K h p v
  let H := idealBase (h-p*(1-v)) (p*(1-v)) (p*v) p
  have hP : ∀ z, 0 ≤ P z := renew_nn hp hh hv hv'
  have ha : 0 < h-p*(1-v) := by nlinarith
  have hH : 0 < H := lt_of_lt_of_le (by positivity : 0 < 2*Real.sqrt ((h-p*(1-v))*p))
    (le_max_left _ _)
  obtain ⟨hu,u,he⟩ := affinity_max (b := p*(1-v)) hk ha.le (mul_pos hp hv).le hp.le
    (by linarith)
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  let D (d : ℕ) := oracle P 0 (d-1)
  have ht : Tendsto (fun d : ℕ => (D d)^((d:ℝ)⁻¹)) atTop (𝓝 H) := by
    apply sandwich_root (C := (∑ i, oddAffinity P P i) / H) hH
    · filter_upwards [eventually_ge_atTop 1] with d hd
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have h1 := chain_oracle_upper hP h0 hH.le hu n
      simp only [oracleRate, zero_mul, Real.sqrt_zero, mul_zero, add_zero, one_pow, mul_one] at h1
      apply h1.trans
      rw [pow_succ]
      exact le_of_eq (by field_simp)
    · intro a ha0 ha'
      have hu' : a < oddAffinity P P u := ha'.trans_eq he.symm
      refine ⟨1/a,by positivity,?_⟩
      have hl := (tendsto_sub_atTop_nat 1).eventually (oracle_eventual hP h0 ha0 hu')
      filter_upwards [hl,eventually_ge_atTop 1] with d h1 hd
      refine le_trans ?_ h1
      rw [show a^d = a^(d-1)*a from by rw [← pow_succ, Nat.sub_add_cancel hd]]
      exact le_of_eq (by field_simp)
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, D, Nat.add_sub_cancel] using ht'

end
end RenewalQEC.Distance
