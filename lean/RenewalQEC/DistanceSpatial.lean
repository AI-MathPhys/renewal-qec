import RenewalQEC.DistanceDisjoint

/-! # F.2. The disjoint-check bound from full independent source histories -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {I Y L U V W : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [Fintype L] [DecidableEq L] [Nonempty L] [Fintype U] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] {M w d : ℕ}

def quiet (K : ℕ) : Site K := (flat K false,false)
def pulse (K : ℕ) : Site K := (stepMask K 1,true)
def quietMass (K : ℕ) (p v : ℝ) := 1-K*p-p*(1-v)
def floorBase (K : ℕ) (p : ℝ) := min p (min (quietMass K p p) (quietMass K p (3/4)))

theorem source_pulse (hk : 2 ≤ K) (p v : ℝ) : source K p v (pulse K) = p := by
  obtain ⟨a,b⟩ := interior_not_flat (interior_first hk) (by omega)
  simp [source,renewal,site,pulse,single,a,b,interior_first hk]

theorem endpoint_probability (hk : 0 < K) (w : ℕ) {p v q : ℝ}
    (h : ∀ z, 0 ≤ source K p v z) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    endpoint w p q v ∈ Set.Icc (0:ℝ) 1 := by
  have h0 (b) : 0 ≤ bern (endpoint w p q v) b := by
    rw [← block_endpoint hk]
    have h1 (c) : 0 ≤ bern q c := by cases c; exact sub_nonneg.mpr hq.2; exact hq.1
    exact Finset.sum_nonneg fun z _ => ite_nonneg
      (mul_nonneg (Finset.prod_nonneg fun _ _ => h _) (mul_nonneg (h1 _) (h1 _))) le_rfl
  exact ⟨h0 true,sub_nonneg.mp (h0 false)⟩

theorem source_regime (hk : 2 ≤ K) {p : ℝ} (hp : 0 < p) (hr : p < 1/((K:ℝ)+1)) :
    p < 1/3 ∧ p < 1-K*p ∧ 0 < floorBase K p := by
  have h1 := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp hr
  have h2 : (2:ℝ) ≤ K := by exact_mod_cast hk
  unfold floorBase quietMass
  rw [lt_min_iff,lt_min_iff]
  constructor
  · nlinarith
  constructor
  · linarith
  exact ⟨hp,by nlinarith,by nlinarith⟩

/-- The structural hypotheses express a measured collection of disjoint Z
checks and an undetectable nontrivial logical X. No independence of the
selector from the rest of the record, no distributional pushforward, and
no risk estimate are assumed. -/
theorem spatial_bound (hk : 2 ≤ K) (hd : 0 < d) {p q : ℝ} (hp : 0 < p)
    (hr : p < 1/((K:ℝ)+1)) (hq : q ∈ Set.Icc (0:ℝ) 1)
    {N : U → ℝ} (hn : ∀ z, 0 ≤ N z) (hn' : ∑ z, N z = 1)
    (e : (Fin M × Fin w) ⊕ V ≃ I) (g : Fin d ⊕ W ≃ I)
    (r : Raw K M I U → Y) (l : Raw K M I U → L) (obs : Y → Fin M → Bool)
    (view : ∀ x j, obs (r x) j =
      hit (by omega : 0 < K) (fun i => x.1 (e (.inl (j,i))),x.2.1 j))
    (same : ∀ x y, r (joinData g (fun _ => quiet K) x,y) = r (joinData g (fun _ => pulse K) x,y))
    (opp : ∀ x y, l (joinData g (fun _ => quiet K) x,y) ≠ l (joinData g (fun _ => pulse K) x,y)) :
    let D := minimax (joint (rawMass (source K p p) q N) r l)
      (joint (rawMass (source K p (3/4)) q N) r l)
    0 ≤ D ∧ D ≤ affinity (endpoint w p q p) (endpoint w p q (3/4)) ^ M / (floorBase K p)^d := by
  have hk0 : 0 < K := by omega
  obtain ⟨h1,h2,h3⟩ := source_regime hk hp hr
  have ha : ∀ z, 0 ≤ source K p p z := renew_nn hp h2 hp (by linarith)
  have hb : ∀ z, 0 ≤ source K p (3/4) z := renew_nn hp h2 (by norm_num) (by norm_num)
  have hf (v) (hv : ∀ z, 0 ≤ source K p v z) (hu : floorBase K p ≤ quietMass K p v) :
      (floorBase K p)^d ≤ bayesRisk (joint (rawMass (source K p v) q N) r l) := by
    apply support_floor hd g hv (source_one hk0 p v) hq hn hn' r l (quiet K) (pulse K)
      (by intro h; have := congrArg Prod.snd h; contradiction) h3.le _ _ same opp
    · simpa [source,renewal,site,quiet,quietMass] using hu
    · rw [source_pulse hk]; exact min_le_left _ _
  exact disjoint_checks _ _ (joint_nn (raw_nn ha hq hn) r l) (joint_nn (raw_nn hb hq hn) r l)
    obs (endpoint_probability hk0 w ha hq) (endpoint_probability hk0 w hb hq)
    (block_push hk0 p p q hn' e r l obs view) (block_push hk0 p _ q hn' e r l obs view)
    (pow_pos h3 _) (hf _ ha ((min_le_right _ _).trans (min_le_left _ _)))
    (hf _ hb ((min_le_right _ _).trans (min_le_right _ _)))

/-- Explicit lower-left corners (2i,2j). The offsets select the four
qubits. The injection proves disjointness, even at the boundary. -/
def checkerboard (m : ℕ) (x : (Fin m × Fin m) × (Fin 2 × Fin 2)) :
    Fin (2*m+1) × Fin (2*m+1) :=
  (⟨2*x.1.1.val+x.2.1.val,by omega⟩,⟨2*x.1.2.val+x.2.2.val,by omega⟩)

theorem checkerboard_injective (m : ℕ) : Function.Injective (checkerboard m) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨x,y⟩,⟨z,t⟩⟩ h
  simp [checkerboard,Fin.ext_iff] at h
  simp [Fin.ext_iff]; omega

end
end RenewalQEC.Distance
