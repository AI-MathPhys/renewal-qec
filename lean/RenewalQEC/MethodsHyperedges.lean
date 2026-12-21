import RenewalQEC.MethodsBackground

/-! # A.6. From independent hyperedge firings to critical spatial scaling -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Spatial

variable {n r K : ℕ} {p q : ℕ → ℝ}

abbrev Edges (n : ℕ) := Finset (Finset (Fin n))

variable (E : Edges n)

def families (s : Finset (Fin n)) : Finset (Edges n) :=
  E.powerset.filter (fun F => totalSymmDiff F id = s)

def degree (F : Edges n) := ∑ e ∈ F, e.card

def fired (g : Step n) (s : Finset (Fin n)) :=
  ∑ F ∈ families E s, (∏ e ∈ F, g e) * ∏ e ∈ E \ F, (1 - g e)

def amplitude (c : Step n) (s : Finset (Fin n)) :=
  ∑ F ∈ families E s, if degree F = s.card then ∏ e ∈ F, c e else 0

theorem normalized (g : Step n) : ∑ s, fired E g s = 1 := by
  unfold fired families
  rw [← Finset.sum_biUnion]
  · have hbi : (Finset.univ : Edges n).biUnion
        (fun s => E.powerset.filter (fun F => totalSymmDiff F id = s)) = E.powerset := by
      ext F
      simp
    rw [hbi,← Finset.prod_add]
    exact Finset.prod_eq_one fun _ _ => by ring
  · intro s₁ _ s₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    exact fun _ h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

theorem fired_nonnegative {g : Step n} (hg : ∀ e ∈ E, g e ∈ Set.Icc (0 : ℝ) 1) (s) :
    0 ≤ fired E g s := by
  refine Finset.sum_nonneg fun F hF => ?_
  have hf := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
  exact mul_nonneg (Finset.prod_nonneg fun e he => (hg e (hf he)).1)
    (Finset.prod_nonneg fun e he => sub_nonneg.mpr (hg e (Finset.mem_sdiff.mp he).1).2)

theorem degree_bound {F : Edges n} {s : Finset (Fin n)} (h : F ∈ families E s) :
    s.card ≤ degree F := by
  have he := (Finset.mem_filter.mp h).2
  have hsub : s ⊆ F.biUnion id := by
    intro i hi
    rw [← he] at hi
    have hp := (Finset.mem_filter.mp hi).2
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega :
      0 < (F.filter fun e => i ∈ id e).card)
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mp he⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

theorem degree_two (hE : ∀ e ∈ E, 2 ≤ e.card) {F : Edges n} {s : Finset (Fin n)}
    (h : F ∈ families E s) (hne : F ≠ ∅) : 2 ≤ degree F := by
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hf := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  exact (hE _ (hf he)).trans (Finset.single_le_sum (f := Finset.card)
    (fun _ _ => Nat.zero_le _) he)

theorem amplitudes (hE : ∀ e ∈ E, 2 ≤ e.card) (c : Step n) :
    amplitude E c ∅ = 1 ∧ (∀ s : Finset (Fin n), s.card = 1 → amplitude E c s = 0) ∧
    ((∀ e ∈ E, 0 ≤ c e) → (∀ s, 0 ≤ amplitude E c s)) := by
  constructor
  · unfold amplitude
    rw [Finset.sum_eq_single ∅]
    · simp [degree]
    · intro F hF hne
      exact if_neg (by have := degree_two E hE hF hne; simp; omega)
    · simp [families,totalSymmDiff_empty]
  constructor
  · intro s hs
    refine Finset.sum_eq_zero fun F hF => if_neg ?_
    by_cases h : F = ∅
    · simp [degree,h,hs]
    · have := degree_two E hE hF h
      omega
  · intro hc s
    refine Finset.sum_nonneg fun F hF => ?_
    have hf := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    split
    · exact Finset.prod_nonneg fun e he => hc _ (hf he)
    · exact le_rfl

theorem weak {c : Step n} (hc : ∀ e ∈ E, c e = 0) (s : Finset (Fin n)) (hs : 2 ≤ s.card) :
    amplitude E c s = 0 := by
  refine Finset.sum_eq_zero fun F hF => ?_
  split
  · rename_i he
    have hf := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    have hne : F ≠ ∅ := by
      intro h
      simp [degree,h] at he
      omega
    obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact Finset.prod_eq_zero he (hc _ (hf he))
  · rfl

theorem independent (hE : ∀ e ∈ E, 2 ≤ e.card)
    {c : Step n} {g : ℕ → Step n}
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0))
    (hg : ∀ e ∈ E, Tendsto (fun j => g j e / p j ^ e.card) atTop (𝓝 (c e))) :
    Scales (K := K) p (fun j _ => fired E (g j)) (amplitude E c) := by
  intro _ s
  have h0 (e) (he : e ∈ E) : Tendsto (fun j => g j e) atTop (𝓝 0) := by
    have hn : e.card ≠ 0 := by have := hE e he; omega
    have h := (hg _ he).mul (hp0.pow e.card)
    rw [zero_pow hn,mul_zero] at h
    apply h.congr'
    filter_upwards [hp] with j hj
    exact div_mul_cancel₀ _ (pow_pos hj _).ne'
  unfold fired amplitude
  simp only [Finset.sum_div]
  refine tendsto_finsetSum _ fun F hF => ?_
  have hf := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
  have H := tendsto_finsetProd F (fun e he => hg e (hf he))
  have H' : Tendsto (fun j => ∏ e ∈ E \ F, (1 - g j e)) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (E \ F)
      (fun e he => (h0 e (Finset.mem_sdiff.mp he).1).const_sub 1)
  have h := (H.mul H').mul (hp0.pow (degree F - s.card))
  have hle := degree_bound E hF
  rw [mul_one] at h
  have he : (∏ e ∈ F, c e) * (0 : ℝ) ^ (degree F - s.card) =
      if degree F = s.card then ∏ e ∈ F, c e else 0 := by
    split
    · rename_i hh
      simp [hh]
    · rw [zero_pow (by omega : degree F - s.card ≠ 0),mul_zero]
  rw [he] at h
  apply h.congr'
  filter_upwards [hp] with j hj
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
  change ((∏ e ∈ F, g j e) / p j ^ degree F * _) * _ = _
  rw [pow_sub₀ _ hj.ne' hle]
  field_simp

theorem critical (hE : ∀ e ∈ E, 2 ≤ e.card) (c : Step n)
    (hp : ∀ᶠ j in atTop, 0 < p j) (hp0 : Tendsto p atTop (𝓝 0)) :
    Scales (K := K) p (fun j _ => fired E (fun e => c e * p j ^ e.card)) (amplitude E c) := by
  refine independent E hE hp hp0 fun e _ => tendsto_const_nhds.congr' ?_
  filter_upwards [hp] with j hj
  exact (mul_div_cancel_right₀ _ (pow_pos hj _).ne').symm

end Spatial
end
end RenewalQEC.Methods
