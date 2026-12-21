import RenewalQEC.DistanceUniformRows

/-! # F.1. Collecting contributions across the full record space -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

variable {m : ℕ}

def Nrows (m : ℕ) : ℝ := (2*m+1).choose (m+1)
def Jrows (m : ℕ) : ℝ := ((m+1) * if m = 1 then 1 else 2 : ℕ)
def xB (m : ℕ) : ℝ := (1/4)^(m+1)
def cB (m : ℕ) : ℝ := 3 * mult m

theorem sum_frac (hk : 0 < K) (m : ℕ) (w : ℝ) :
    ∑ u ∈ singles K, frac w u ^ (m+1) = (K:ℝ)-1+2*(1-w)^(m+1) := by
  classical
  have h (u : Mask K) :
      (if u = flat K false ∨ u = flat K true ∨ interior u then frac w u ^ (m+1) else 0) =
      (if u = flat K false then (1-w)^(m+1) else 0) +
      (if u = flat K true then (1-w)^(m+1) else 0) +
      (if interior u then (1:ℝ) else 0) := by
    by_cases hi : interior u
    · obtain ⟨a,b⟩ := interior_not_flat hi hk
      simp [hi,a,b,frac,single]
    by_cases ha : u = flat K false
    · have hh : ¬ interior (flat K false) := ha ▸ hi
      simp [ha,hh,frac,single,(flat_ne hk).symm]
    by_cases hb : u = flat K true
    · have hh : ¬ interior (flat K true) := hb ▸ hi
      simp [hb,hh,frac,single,flat_ne hk]
    simp [ha,hb,hi]
  unfold singles
  rw [Finset.sum_filter]
  simp only [h, Finset.sum_add_distrib,mid_sum (K := K) (fun _ => 1)]
  simp [Nat.cast_sub hk]
  ring

theorem sum_groups (hk : 0 < K) (hm : 0 < m)
    (F : ℝ → Record K (2*m) → ℝ) (f : Mask K → ℝ) (s : ℝ)
    (hu : ∀ R ∈ majorSets m, ∀ u ∈ singles K,
      Tendsto (fun p => F p (clean (two R u))) (𝓝[>] 0) (𝓝 (f u)))
    (hs : ∀ y ∈ splits K m, Tendsto (fun p => F p y) (𝓝[>] 0) (𝓝 s))
    (hr : ∀ y, y ∉ unis K m → y ∉ splits K m →
      Tendsto (fun p => F p y) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun p => ∑ y, F p y) (𝓝[>] 0)
      (𝓝 (Nrows m * ((∑ u ∈ singles K, f u) + Jrows m * s))) := by
  let U := unis K m
  let S := splits K m
  have ht : Tendsto (fun p => ∑ y ∈ U, F p y) (𝓝[>] 0)
      (𝓝 (Nrows m * ∑ u ∈ singles K, f u)) := by
    simp only [U,unis,Finset.sum_image (uni_injective hm),Finset.sum_product]
    have hl := tendsto_finsetSum (majorSets m) fun R hR =>
      tendsto_finsetSum (singles K) fun u h => hu R hR u h
    simpa [majorSets,Finset.card_powersetCard,Nrows,uniMap] using hl
  have hg : Tendsto (fun p => ∑ y ∈ S, F p y) (𝓝[>] 0) (𝓝 (Nrows m*Jrows m*s)) := by
    have hh := tendsto_finsetSum S hs
    have he : (S.card : ℝ) = Nrows m*Jrows m := by
      rw [show S.card = _ from split_count hk hm,Nrows,Jrows,Nat.cast_mul]
    simpa only [Finset.sum_const,nsmul_eq_mul,he] using hh
  have he : Tendsto (fun p => ∑ y ∈ Finset.univ \ (U ∪ S), F p y) (𝓝[>] 0) (𝓝 0) := by
    have hzero : (∑ _y ∈ Finset.univ \ (U ∪ S), (0:ℝ)) = 0 := by simp
    nth_rw 3 [← hzero]
    refine tendsto_finsetSum (f := fun y p => F p y) _ ?_
    intro y hy
    have hn := (Finset.mem_sdiff.mp hy).2
    exact hr y (fun h => hn (Finset.mem_union_left _ h)) (fun h => hn (Finset.mem_union_right _ h))
  have h := he.add (ht.add hg)
  rw [zero_add] at h
  simp only [← Finset.sum_union (show Disjoint U S from uni_disjoint hk hm),
    Finset.sum_sdiff (Finset.subset_univ (U ∪ S))] at h
  convert h using 2
  ring

abbrev Row (K m : ℕ) := Record K (2*m)
def tableA (K m : ℕ) (p : ℝ) := scaled K m p p
def tableB (K m : ℕ) (p : ℝ) := scaled K m p (3/4)
def mixture {Y : Type} (A B : Y → Bool → ℝ) (a b : ℝ) (y : Y) (l : Bool) :=
  a * A y l + b * B y l
def combo (K m : ℕ) (a b p : ℝ) := mixture (tableA K m p) (tableB K m p) a b

theorem combo_nn (K m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ y l, 0 ≤ combo K m a b p y l := by
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (by positivity : (0:ℝ) < 1/(K+1))]
    with p hp h
  have h0 : 0 < p := hp
  have hh : p < 1-K*p := by
    have := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp h.2
    nlinarith
  have hp1 : p < 1 := by nlinarith [show 0 ≤ (K:ℝ)*p by positivity]
  have he (v : ℝ) (hv : 0 < v) (hv' : v < 1) (y l) : 0 ≤ scaled K m p v y l :=
    div_nonneg (experiment_nn (renew_nn h0 hh hv hv') ⟨le_rfl,zero_le_one⟩ _ y l) (by positivity)
  exact fun y l => add_nonneg (mul_nonneg ha (he p h0 hp1 y l))
    (mul_nonneg hb (he (3/4) (by norm_num) (by norm_num) y l))


end
end RenewalQEC.Distance
