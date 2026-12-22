import RenewalQEC.GAffinity

/-! # G.3. Necessity for regular calibration experiments -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset Filter Topology
variable {K m : ℕ} {p : ℝ} {V : Set ℝ}
variable {X : Type} [Fintype X] {A : ℝ → X → ℝ}

def widthD (m : ℕ) : ℝ := 2*(m:ℝ)+1

theorem width_pos (m : ℕ) : 0 < widthD m := by unfold widthD; positivity

theorem Model.budget_lower (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (ho : Set.OrdConnected V) (hn : ∃ a ∈ V, ∃ b ∈ V, a < b)
    (h : sInf V < cutoff K p) (ha : Sampling A V) (hr : Regular A V) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∀ N : ℕ, (N:ℝ) ≤ B*widthD m →
      c ≤ cost K m p V (samples A N) := by
  obtain ⟨v,hv,hi⟩ := G.interior hV ho hn h
  obtain ⟨u,c,hu,hc,hp⟩ := G.moving_pair_floor hV hv hi
  obtain ⟨L,hL,hl⟩ := hr
  let C := L*(2*u)^2
  have hC : 0 < C := by unfold C; positivity
  have hbig : Tendsto widthD atTop atTop := tendsto_atTop_mono
    (f := fun n : ℕ => (n:ℝ)) (fun n => by unfold widthD; linarith [Nat.cast_nonneg (α := ℝ) n])
    tendsto_natCast_atTop_atTop
  refine ⟨exp (-(2*C*B))^2*c/4,by positivity,?_⟩
  filter_upwards [hp,hbig.eventually (eventually_ge_atTop (2*C))] with m hm hd
  intro N hN
  let a := v+displacement u m
  let b := v-displacement u m
  obtain ⟨ha',hb',hm'⟩ := hm
  have hw := width_pos m
  have hh : L*(a-b)^2 = C/widthD m := by
    rw [show a-b=2*u/√(widthD m) by unfold a b displacement widthD; ring,
        div_pow,sq_sqrt hw.le]
    unfold C
    ring
  have hq : exp (-(2*C*B)) ≤ siteAffinity (samples A N a) (samples A N b) := by
    unfold samples
    rw [product_affinity (ha a ha').1 (ha b hb').1]
    exact affinity_power hC hw hd (by rw [← hh]; exact hl a ha' b hb') hN
  have hs := ha.samples_ok N
  have ht := (pow_le_pow_left₀ (exp_pos _).le hq 2).trans
    (affinity_min (hs a ha').1 (hs b hb').1 (hs a ha').2 (hs b hb').2)
  have hx := G.cost_pair hV hs ha' hb' m
  change c ≤ minimax (table K m p a) (table K m p b) at hm'
  have hy := mul_le_mul ht hm' hc.le (le_trans (sq_nonneg _) ht)
  linarith only [hy,hx]

theorem Model.budget_necessary (G : Model K p) (hV : V ⊆ Set.Ico 0 1)
    (ho : Set.OrdConnected V) (hn : ∃ a ∈ V, ∃ b ∈ V, a < b)
    (h : sInf V < cutoff K p) (ha : Sampling A V) (hr : Regular A V)
    (N : ℕ → ℕ) (ht : Tendsto (fun m => cost K m p V (samples A (N m))) atTop (𝓝 0)) :
    Tendsto (fun m => (N m:ℝ)/widthD m) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨c,hc,he⟩ := G.budget_lower hV ho hn h ha hr B
  filter_upwards [he,ht.eventually_lt_const hc] with m hm hu
  exact le_of_not_gt fun h' => hu.not_ge (hm (N m) ((div_lt_iff₀ (width_pos m)).mp h').le)

end
end RenewalQEC.Distance.Interval
