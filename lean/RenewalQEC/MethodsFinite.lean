import RenewalQEC.MethodsRemovable
import RenewalQEC.MethodsPrice

/-! # Local analytic structure of a finite two-law decoding problem -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Rate

open Distance AuditF

variable {Y : Type*} {f g : ℝ → ℝ}

theorem Germ.add (hf : Germ f) (hg : Germ g) : Germ (fun p => f p + g p) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hf⟩ := hg
  exact ⟨_,ha.add hb,he.add hf⟩

theorem Germ.mul (hf : Germ f) (hg : Germ g) : Germ (fun p => f p * g p) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hf⟩ := hg
  exact ⟨_,ha.mul hb,he.mul hf⟩

theorem Germ.abs (hf : Germ f) : Germ (fun p => |f p|) := by
  simpa [abs_eq_max_neg] using hf.max ((of_meromorphic (MeromorphicAt.const 0 0)).sub hf)

theorem Germ.lt (hf : Germ f) (hg : Germ g) :
    (∀ᶠ p in 𝓝[>] (0:ℝ), f p < g p) ∨ (∀ᶠ p in 𝓝[>] (0:ℝ), g p ≤ f p) := by
  obtain ⟨u,hu,he⟩ := hf.sub hg
  have hl : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsGT_le_nhdsNE _
  rcases hf.ordered hg with h|h
  · rcases hu.eventually_eq_zero_or_eventually_ne_zero with h₀|h₀
    · right; filter_upwards [he,hl h₀] with p hp hz
      exact (sub_eq_zero.mp (hp.trans hz)).ge
    left; filter_upwards [he,hl h₀,h] with p hp hn hw
    exact hw.lt_of_ne (fun e => hn (hp.symm.trans (sub_eq_zero.mpr e)))
  · exact Or.inr h

theorem maximum (s : Finset Y) (hs : s.Nonempty) (v : ℝ → Y → ℝ)
    (hv : ∀ i, Germ (fun p => v p i)) :
    Germ (fun p => s.sup' hs (v p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    rcases s.eq_empty_or_nonempty with he|hn
    · subst s; simpa using hv i
    · exact ((hv i).max (ih hn)).congr
        (Eventually.of_forall fun p => Finset.sup'_insert hn _)

variable [Fintype Y] {A B : ℝ → Table Y}

def Regular (A : ℝ → Table Y) := ∀ y b, Germ (fun p => A p y b)

theorem Regular.bayes (ha : Regular A) : Germ (fun p => bayesRisk (A p)) := by
  simp_rw [bayesRisk_bool]
  exact sum _ (fun i => (ha i false).min (ha i true))

theorem Regular.margin (ha : Regular A) (i : Y) : Germ (fun p => gap (A p) i) :=
  ((ha i true).sub (ha i false)).abs.div ha.bayes

theorem stable (ha : Regular A) (hb : Regular B) :
    ∃ s : Finset Y, ∀ᶠ p in 𝓝[>] (0:ℝ), conflicts (A p) (B p) = s := by
  classical
  have h (i : Y) : (∀ᶠ p in 𝓝[>] (0:ℝ), disagree (A p) (B p) i) ∨
      (∀ᶠ p in 𝓝[>] (0:ℝ), ¬ disagree (A p) (B p) i) := by
    let f := fun p => (A p i true-A p i false)*(B p i true-B p i false)
    have h₀ : Germ f := ((ha i true).sub (ha i false)).mul ((hb i true).sub (hb i false))
    have he (p) : disagree (A p) (B p) i ↔ f p < 0 := by
      unfold disagree f
      rw [mul_neg_iff]
      simp only [sub_pos,sub_neg]
    simp_rw [he,not_lt]
    exact h₀.lt (of_meromorphic (.const _ _))
  refine ⟨Finset.univ.filter (fun i => ∀ᶠ p in 𝓝[>] (0:ℝ), disagree (A p) (B p) i),?_⟩
  have hw (i : Y) : ∀ᶠ p in 𝓝[>] (0:ℝ), disagree (A p) (B p) i ↔
      ∀ᶠ t in 𝓝[>] (0:ℝ), disagree (A t) (B t) i := by
    rcases h i with e|e
    · exact e.mono fun _ hi => iff_of_true hi e
    · exact e.mono fun _ hi => iff_of_false hi (fun hg =>
        (e.and hg).exists.elim fun _ hh => hh.1 hh.2)
  filter_upwards [eventually_all.mpr hw] with p hp
  ext i
  simp only [conflicts,Finset.mem_filter,hp i]

theorem minimax_germ (ha : Regular A) (hb : Regular B)
    (hpos : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < bayesRisk (A p) ∧ 0 < bayesRisk (B p)) :
    Germ (fun p => minimax (A p) (B p)) := by
  obtain ⟨s,h⟩ := stable ha hb
  rcases s.eq_empty_or_nonempty with he|hn
  · apply (of_meromorphic (MeromorphicAt.const 0 0)).congr
    filter_upwards [hpos,h] with p hp hw
    exact no_conflict hp.1 (hw.trans he)
  have hv (k : Y) : Germ (fun p => price s (gap (A p)) (gap (B p)) k) := by
    exact (sum s fun i => ((hb.margin k).mul (ha.margin i)).min
      ((ha.margin k).mul (hb.margin i))).div ((hb.margin k).add (ha.margin k))
  apply (maximum s hn (fun p => price s (gap (A p)) (gap (B p))) hv).congr
  filter_upwards [hpos,h] with p hp hw
  subst s
  exact dual_price hp.1 hp.2 hn

end Rate
end
end RenewalQEC.Methods
