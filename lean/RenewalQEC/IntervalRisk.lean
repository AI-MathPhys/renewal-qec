import RenewalQEC.Transition
import RenewalQEC.DistanceUniform

/-! # The continuous minimax problem on ideal repetition-code records -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Filter Topology

variable {K m : ℕ} {p v : ℝ} {V : Set ℝ}

/-- Physical hypotheses of Theorem 3. -/
structure Model (K : ℕ) (p : ℝ) : Prop where
  hk : 2 ≤ K
  hp : 0 < p
  rate : p ≤ 1 / ((K:ℝ)+17)

theorem Model.room (G : Model K p) : 17*p ≤ 1-K*p := by
  have h := (le_div_iff₀ (by positivity : 0 < (K:ℝ)+17)).mp G.rate
  linarith

theorem Model.quiet (G : Model K p) (hv : 0 ≤ v) : 2*p < quietMass K p v := by
  unfold quietMass
  nlinarith [G.hp,G.room]

abbrev Rule (K m : ℕ) := RandomizedDecoder (Row K m) Bool
def table (K m : ℕ) (p v : ℝ) := experiment (source K p v) 0 (2*m)
def design (K m : ℕ) (p v : ℝ) : Rule K m := deterministicDecoder (mapZero (table K m p v))
def excess (p : ℝ) (δ : Rule K m) (v : ℝ) :=
  (risk (table K m p v) δ - bayesRisk (table K m p v)) / bayesRisk (table K m p v)
def worst (V : Set ℝ) (p : ℝ) (δ : Rule K m) := sSup (excess p δ '' V)
def penalty (K m : ℕ) (p : ℝ) (V : Set ℝ) := sInf (Set.range (worst (K := K) (m := m) V p))

theorem Model.nn (G : Model K p) (hv : v ∈ Set.Ico (0:ℝ) 1) (z) :
    0 ≤ source K p v z := by
  have hp := G.hp
  exact site_nn (le_trans (by positivity) (G.quiet hv.1).le) (mul_nonneg hp.le
    (sub_nonneg.mpr hv.2.le)) (mul_nonneg hp.le hv.1) hp.le z

/-- A strictly positive, uniform finite-distance denominator, including v = 0.
Pair the all-quiet history with the constant interior singleton. -/
theorem Model.floor (G : Model K p) (hv : v ∈ Set.Ico (0:ℝ) 1) (m : ℕ) :
    p^(2*m+1)/2 ≤ bayesRisk (table K m p v) := by
  let u := stepMask K 1
  let z : Site K := (flat K false,false)
  let P := source K p v
  have ht := interior_not_flat (interior_first G.hk) (by have := G.hk; omega)
  have h1 : p ≤ P z := by
    have hh := G.quiet hv.1
    simp [P,z,source,renewal,site]
    unfold quietMass at hh
    linarith [G.hp]
  have he : flipSite u z = (u,true) := by
    simp [flipSite,z]
    funext i
    simp [mx,flat]
  have h2 : shifted P u z = p := by
    rw [shifted,he]
    simp [P,source,renewal,site,single,u,ht.1,ht.2,interior_first G.hk]
  have h0 : ∀ x, 0 ≤ P x := G.nn hv
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm (bayesRisk _)]
  refine le_trans ?_ (chain_floor P u ⟨le_refl (0:ℝ),zero_le_one⟩ (2*m))
  unfold overlap
  refine le_trans ?_ (Finset.single_le_sum (f := fun x : Fin (2*m+1) → Site K =>
    min (iidMass P x) (iidMass (shifted P u) x))
    (fun _ _ => le_min (Finset.prod_nonneg fun _ _ => h0 _)
      (Finset.prod_nonneg fun _ _ => h0 _)) (Finset.mem_univ (fun _ => z)))
  simp [iidMass,h2,pow_le_pow_left₀ G.hp.le h1 (2*m+1)]

theorem Model.pos (G : Model K p) (hv : v ∈ Set.Ico (0:ℝ) 1) (m : ℕ) :
    0 < bayesRisk (table K m p v) := by
  have := G.hp
  exact lt_of_lt_of_le (by positivity) (G.floor hv m)

theorem Model.bounds (G : Model K p) (hv : v ∈ Set.Ico (0:ℝ) 1) (δ : Rule K m) :
    0 ≤ excess p δ v ∧ excess p δ v ≤ 1 / (p^(2*m+1)/2) := by
  have ho := G.pos hv m
  have hp := G.hp
  have hu : risk (table K m p v) δ ≤ 1 := by
    refine le_trans ?_ (experiment_one (source_one (by have := G.hk; omega : 0 < K) p v)
      0 (2*m)).le
    exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b _ =>
      mul_le_of_le_one_right (experiment_nn (G.nn hv) ⟨le_rfl,zero_le_one⟩ _ y b)
        (sub_le_self _ (δ.nonneg y b))
  exact ⟨div_nonneg (sub_nonneg.mpr (bayesRisk_le_risk _ _)) ho.le,
    div_le_div₀ zero_le_one (by linarith) (by positivity) (G.floor hv m)⟩

theorem Model.le_worst (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (hv : v ∈ V) (δ : Rule K m) : excess p δ v ≤ worst V p δ :=
  le_csSup ⟨_,Set.forall_mem_image.mpr fun _ hu => (G.bounds (hV hu) δ).2⟩
    (Set.mem_image_of_mem _ hv)

theorem Model.penalty_bounds (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (hn : V.Nonempty) (δ : Rule K m) :
    0 ≤ penalty K m p V ∧ penalty K m p V ≤ worst V p δ := by
  obtain ⟨u,hu⟩ := hn
  have hl : ∀ r ∈ Set.range (worst (K := K) (m := m) V p), 0 ≤ r := by
    rintro _ ⟨d,rfl⟩
    exact (G.bounds (hV hu) d).1.trans (G.le_worst hV hu d)
  exact ⟨le_csInf ⟨_,δ,rfl⟩ hl,csInf_le ⟨0,hl⟩ ⟨δ,rfl⟩⟩

theorem Model.pair_lower (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    {w : ℝ} (hv : v ∈ V) (hw : w ∈ V) (m : ℕ) :
    minimax (table K m p v) (table K m p w) ≤ penalty K m p V := by
  refine le_csInf ⟨_,design K m p v,rfl⟩ ?_
  rintro _ ⟨δ,rfl⟩
  exact (minimax_le _ _ δ (G.pos (hV hv) m).le).2.trans
    (max_le (G.le_worst hV hv δ) (G.le_worst hV hw δ))

end
end RenewalQEC.Distance.Interval
