import RenewalQEC.DistanceReduction
import RenewalQEC.DistanceSpectral
import RenewalQEC.DistanceSpatial
import RenewalQEC.DistanceTiltedSite
import RenewalQEC.DistanceFourState
import RenewalQEC.DistanceWaiting

/-! # Supplement F. Main results instantiated at the manuscript parameters

The number of edges n is one less than the code distance. The exponent
results hold on the full sequence and therefore along odd distances.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

def H (K : ℕ) (p v : ℝ) :=
  idealBase (1-K*p-p*(1-v)) (p*(1-v)) (p*v) p

theorem H_max (hk : 2 ≤ K) {p v : ℝ} (hp : 0 < p) (hr : p < 1/((K:ℝ)+1))
    (hv : 0 < v) (_hv' : v < 1) :
    0 < H K p v ∧ (∀ u, oddAffinity (source K p v) (source K p v) u ≤ H K p v) ∧
      ∃ u, oddAffinity (source K p v) (source K p v) u = H K p v := by
  have hh := (source_regime hk hp hr).2.1
  have ha : 0 < 1-K*p-p*(1-v) := by nlinarith
  exact ⟨lt_of_lt_of_le (by positivity : 0 < 2*Real.sqrt ((1-K*p-p*(1-v))*p))
    (le_max_left _ _),affinity_max hk ha.le (mul_pos hp hv).le hp.le (by linarith)⟩

theorem S10 (hk : 2 ≤ K) {p v : ℝ} (hp : 0 < p) (hr : p < 1/((K:ℝ)+2))
    (hv : 0 < v) (hv' : v < 1) :
    let h := 1-K*p
    let P := source K p v
    let Q := markov K h p
    Tendsto (rateRoot (oracle P 0)) atTop (𝓝 (H K p v)) ∧
    Tendsto (rateRoot (deploy P Q 0)) atTop (𝓝 (2*Real.sqrt (h*p))) ∧
    (H K p v < 2*Real.sqrt (h*p) ↔ v ≠ p/(h+p)) := by
  have hh : 2*p < 1-K*p := by
    have := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+2)).mp hr
    nlinarith
  have ht : p < 1-K*p := by linarith
  exact ⟨ideal_oracle_root hk hp ht hv hv',markov_root hk hp hh hv hv',
    markov_exception hp ht hv hv'⟩

theorem S11 (hk : 2 ≤ K) {p q v : ℝ} (hp : 0 < p) (hr : p < 1/((K:ℝ)+1))
    (hv : 0 < v) (hv' : v < 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    let P := source K p v
    let A := source K p p
    let B := source K p (3/4)
    let G := Real.sqrt (H K p p * H K p (3/4))
    limsup (rateRoot (oracle P q)) atTop ≤ radius (transfer P P q) ∧
    limsup (rateRoot (commonRisk A B q)) atTop ≤ radius (transfer A B q) / G ∧
    (radius (transfer A B q) < G → Tendsto (commonRisk A B q) atTop (𝓝 0)) := by
  obtain ⟨h1,hh,_⟩ := source_regime hk hp hr
  have hp1 : p < 1 := by linarith
  have ha : ∀ z, 0 ≤ source K p p z := renew_nn hp hh hp hp1
  have hb : ∀ z, 0 ≤ source K p (3/4) z := renew_nn hp hh (by norm_num) (by norm_num)
  obtain ⟨hA,_,u,hu⟩ := H_max hk hp hr hp hp1
  obtain ⟨hB,_,w,hw⟩ := H_max hk hp hr (v := 3/4) (by norm_num) (by norm_num)
  refine ⟨oracle_spectral (renew_nn hp hh hv hv') hq,?_⟩
  dsimp only
  rw [← hu,← hw]
  rw [← hu] at hA
  rw [← hw] at hB
  exact ⟨common_spectral ha hb hq hA hB,spectral_decay ha hb hq hA hB⟩

theorem S12 (hk : 2 ≤ K) {p : ℝ} (hp : 0 < p) (hr : p < 1/((K:ℝ)+2)) :
    let B := source K p (3/4)
    let Q := markov K (1-K*p) p
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 ≤ q → q < q₀ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
        ε ≤ Real.log (deploy B Q q n / oracle B q n) / ((n:ℝ)+1) :=
  noisy_markov_gap hk hp hr

/-- Package the structural hypotheses of Proposition S5. Each family member
has its own sites, observations, labels, and remaining noise space. -/
structure Geometry (K M w d : ℕ) where
  I : Type
  Y : Type
  L : Type
  U : Type
  V : Type
  W : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  [fy : Fintype Y]
  [dy : DecidableEq Y]
  [fl : Fintype L]
  [dl : DecidableEq L]
  [nl : Nonempty L]
  [fu : Fintype U]
  [fv : Fintype V]
  [dv : DecidableEq V]
  [fw : Fintype W]
  [dw : DecidableEq W]
  N : U → ℝ
  nn : ∀ z, 0 ≤ N z
  norm : ∑ z, N z = 1
  e : (Fin M × Fin w) ⊕ V ≃ I
  g : Fin d ⊕ W ≃ I
  r : Raw K M I U → Y
  l : Raw K M I U → L
  obs : Y → Fin M → Bool
  view : ∀ (hk : 0 < K) x j, obs (r x) j = hit hk (fun i => x.1 (e (.inl (j,i))),x.2.1 j)
  same : ∀ x y, r (joinData g (fun _ => quiet K) x,y) = r (joinData g (fun _ => pulse K) x,y)
  opp : ∀ x y, l (joinData g (fun _ => quiet K) x,y) ≠ l (joinData g (fun _ => pulse K) x,y)

attribute [local instance] Geometry.fi Geometry.di Geometry.fy Geometry.dy Geometry.fl Geometry.dl
  Geometry.nl Geometry.fu Geometry.fv Geometry.dv Geometry.fw Geometry.dw

def GeoRisk {M w d : ℕ} (G : Geometry K M w d) (p q : ℝ) :=
  minimax (joint (rawMass (source K p p) q G.N) G.r G.l)
    (joint (rawMass (source K p (3/4)) q G.N) G.r G.l)

theorem S5 (hk : 2 ≤ K) {w : ℕ} (hw : 0 < w) {p q : ℝ} (hp : 0 < p)
    (hr : p < 1/((K:ℝ)+1)) (h0 : 0 ≤ q) (hq : q < 1/2)
    {M : ℕ → ℕ} (G : ∀ d, 0 < d → Geometry K (M d) w d) :
    (∀ d (hd : 0 < d), GeoRisk (G d hd) p q ≤
      affinity (endpoint w p q p) (endpoint w p q (3/4)) ^ M d / (floorBase K p)^d) ∧
    ((∀ c : ℕ, ∀ᶠ d in atTop, c*d ≤ M d) → Tendsto (fun d => if hd : 0 < d then GeoRisk (G d hd) p q else 0) atTop (𝓝 0)) := by
  have hq' : q ∈ Set.Icc (0:ℝ) 1 := ⟨h0,by linarith⟩
  have hk' : 0 < K := by omega
  have hh (d) (hd : 0 < d) := spatial_bound hk hd hp hr hq' (G d hd).nn (G d hd).norm
    (G d hd).e (G d hd).g (G d hd).r (G d hd).l (G d hd).obs ((G d hd).view hk') (G d hd).same (G d hd).opp
  refine ⟨fun d hd => (hh d hd).2,fun grow => ?_⟩
  obtain ⟨h1,h2,h3⟩ := source_regime hk hp hr
  have ha := endpoint_probability hk' w (p := p) (v := p)
    (renew_nn hp h2 hp (by linarith)) hq'
  have hb := endpoint_probability hk' w (p := p) (v := 3/4)
    (renew_nn hp h2 (by norm_num) (by norm_num)) hq'
  apply superlinear_decay (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (affinity_lt ha hb (endpoint_separation hw.ne' hp h1 hq).ne) h3 grow
  filter_upwards [eventually_gt_atTop 0] with d hd
  simpa only [dif_pos hd] using hh d hd


end
end RenewalQEC.Distance
