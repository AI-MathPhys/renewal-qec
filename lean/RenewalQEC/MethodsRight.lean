import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Right-hand limits of finite expressions with analytic inputs

Real meromorphic germs have a fixed sign on a sufficiently small positive
interval. This makes any finite minimum or maximum locally a single branch.
A finite right limit removes the pole and gives a linear error estimate.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Rate

def Germ (f : ℝ → ℝ) : Prop := ∃ g, MeromorphicAt g 0 ∧ f =ᶠ[𝓝[>] 0] g

variable {f g : ℝ → ℝ}

theorem of_meromorphic (h : MeromorphicAt f 0) : Germ f := ⟨f,h,.rfl⟩

theorem sign (h : MeromorphicAt f 0) :
    (∀ᶠ x in 𝓝[>] (0:ℝ), f x ≤ 0) ∨ (∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ f x) := by
  obtain ⟨n,hn⟩ := h
  simp only [sub_zero,smul_eq_mul] at hn
  by_cases hz : ∀ᶠ x in 𝓝 (0:ℝ), x^n*f x = 0
  · left
    filter_upwards [nhdsWithin_le_nhds hz,self_mem_nhdsWithin] with x hx hp
    exact ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero n (show 0 < x from hp).ne')).le
  obtain ⟨m,u,hu,hu0,he⟩ := hn.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  simp only [sub_zero,smul_eq_mul] at he
  rcases lt_or_gt_of_ne hu0 with h|h
  · left
    filter_upwards [nhdsWithin_le_nhds he,nhdsWithin_le_nhds
      (hu.continuousAt.tendsto.eventually_lt_const h),self_mem_nhdsWithin] with x hx h' hp
    have hp' : 0 < x := hp
    exact nonpos_of_mul_nonpos_right (hx.le.trans
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp'.le _) h'.le)) (pow_pos hp' _)
  · right
    filter_upwards [nhdsWithin_le_nhds he,nhdsWithin_le_nhds
      (hu.continuousAt.tendsto.eventually_const_lt h),self_mem_nhdsWithin] with x hx h' hp
    have hp' : 0 < x := hp
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (pow_nonneg hp'.le _) h'.le).trans hx.ge)
      (pow_pos hp' _)

theorem Germ.sub (hf : Germ f) (hg : Germ g) : Germ (fun p => f p - g p) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hf⟩ := hg
  exact ⟨_,ha.sub hb,he.sub hf⟩

theorem Germ.div (hf : Germ f) (hg : Germ g) : Germ (fun p => f p / g p) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hf⟩ := hg
  exact ⟨_,ha.div hb,he.div hf⟩

theorem Germ.ordered (hf : Germ f) (hg : Germ g) :
    (∀ᶠ p in 𝓝[>] (0:ℝ), f p ≤ g p) ∨ (∀ᶠ p in 𝓝[>] (0:ℝ), g p ≤ f p) := by
  obtain ⟨a,ha,he⟩ := hf.sub hg
  rcases sign ha with h|h
  · left; filter_upwards [he,h] with p hp hh; exact sub_nonpos.mp (hp.le.trans hh)
  · right; filter_upwards [he,h] with p hp hh; exact sub_nonneg.mp (hh.trans hp.ge)

theorem Germ.congr (hf : Germ f) (he : g =ᶠ[𝓝[>] 0] f) : Germ g := by
  obtain ⟨a,ha,h⟩ := hf
  exact ⟨_,ha,he.trans h⟩

theorem Germ.min (hf : Germ f) (hg : Germ g) : Germ (fun p => min (f p) (g p)) := by
  rcases hf.ordered hg with h|h
  · exact hf.congr (h.mono fun _ he => min_eq_left he)
  · exact hg.congr (h.mono fun _ he => min_eq_right he)

theorem Germ.max (hf : Germ f) (hg : Germ g) : Germ (fun p => max (f p) (g p)) := by
  rcases hf.ordered hg with h|h
  · exact hg.congr (h.mono fun _ he => max_eq_right he)
  · exact hf.congr (h.mono fun _ he => max_eq_left he)

theorem sum {ι : Type*} (s : Finset ι) {w : ι → ℝ → ℝ} (h : ∀ i, Germ (w i)) :
    Germ (fun p => ∑ i ∈ s, w i p) := by
  classical
  choose g hg he using h
  refine ⟨_,MeromorphicAt.fun_sum (s := s) (fun i _ => hg i),?_⟩
  filter_upwards [s.eventually_all.mpr (fun i _ => he i)] with p hp
  exact Finset.sum_congr rfl hp

end Rate
end
end RenewalQEC.Methods
