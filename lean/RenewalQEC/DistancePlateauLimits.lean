import RenewalQEC.DistancePlateauBounds

/-! # Supplement A. From the path bounds to class likelihood limits -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Plateau


def raw (c : ℝ) (v : ℝ → ℝ) (p : ℝ) := experiment (source 2 p (v p)) (c*p) 2
def scaledRow (c : ℝ) (v : ℝ → ℝ) (p : ℝ) (y : Obs) (b : Bool) := raw c v p y b / p^2

def Bracket (f : ℝ → ℝ) (a : ℝ) : Prop := ∃ g : ℝ → ℝ, ∃ l : ℝ,
  Tendsto g (𝓝[>] 0) (𝓝 l) ∧ a ≤ l ∧ ∀ᶠ p in 𝓝[>] (0:ℝ), g p ≤ f p

theorem row_interval {c : ℝ} (hc : 1 ≤ c) {v : ℝ → ℝ} {w : ℕ} (hw : w ≤ 4)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 (w/4:ℝ))) (hr : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < v p ∧ v p < 1)
    (y : Obs) (b : Bool) :
    Bracket (fun p => scaledRow c v p y b) ((rowLo w y b : ℝ)/64) ∧
    (rowCap w y b < 4096 → Tendsto (fun p => scaledRow c v p y b) (𝓝[>] 0)
      (𝓝 ((rowLo w y b : ℝ)/64))) := by
  choose l hl hu he using fun x => clip_limit hc hw hv y b x
  have ht := tendsto_finsetSum Finset.univ (fun x _ => hl x)
  have hf (p) : scaledRow c v p y b = ∑ x, scaledPath c v y b x p := by
    rw [scaledRow,raw,experiment,Finset.sum_div]; rfl
  constructor
  · refine ⟨_,_,ht,?_,?_⟩
    · rw [rowLo,Nat.cast_sum,Finset.sum_div]
      exact Finset.sum_le_sum fun _ _ => hu _
    · have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      filter_upwards [self_mem_nhdsWithin,hr,hp.eventually (gt_mem_nhds
        (by norm_num : (0:ℝ)<1/64)),(hp.const_mul c).eventually
        (gt_mem_nhds (by simp : c*0 < 1))] with p hp0 hv' hs hq
      have h0 : 0 < p := hp0
      have h1 : p ≤ 1/64 := le_of_lt hs
      rw [hf]
      refine Finset.sum_le_sum fun x _ => clip_le c v y b x p h0 h1 ?_
      have h2 : 0 ≤ c := by linarith
      have hn := history_nn (P := source 2 p (v p))
        (renew_nn h0 (by norm_num; linarith) hv'.1 hv'.2)
        (show c*p ∈ Set.Icc (0:ℝ) 1 from ⟨mul_nonneg h2 h0.le,le_of_lt hq⟩) y b x
      rw [factorization] at hn
      exact nonneg_of_mul_nonneg_right hn (pow_pos h0 _)
  · intro h
    have hj (x) := he x (lt_of_le_of_lt (Finset.single_le_sum
      (fun z _ => Nat.zero_le (cap w y b z)) (Finset.mem_univ x)) h)
    have hz : ∑ x, l x = (rowLo w y b : ℝ)/64 := by
      rw [rowLo,Nat.cast_sum,Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => (hj _).1
    rw [← hz]
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_all.mpr (fun x => (hj x).2)] with p hp
    rw [hf]
    exact Finset.sum_congr rfl fun x _ => hp x

theorem min_of_bracket {f g : ℝ → ℝ} {a b : ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 a))
    (hg : Bracket g b) (h : a ≤ b) :
    Tendsto (fun p => min (f p) (g p)) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨k,l,hk,hl,hg⟩ := hg
  have hh := hf.min hk
  rw [min_eq_left (h.trans hl)] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hf
    (hg.mono fun _ h' => min_le_min le_rfl h') (Eventually.of_forall fun _ => min_le_left _ _)

end Plateau

end
end RenewalQEC.Distance
