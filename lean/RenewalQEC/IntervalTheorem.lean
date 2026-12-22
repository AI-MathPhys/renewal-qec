import RenewalQEC.IntervalCutoff
import RenewalQEC.DistanceSeparation

/-! # Theorem 3 in the manuscript notation -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Filter Topology
variable {K m : ℕ} {p v : ℝ} {V : Set ℝ}

/-- The quotient in the manuscript uses a strictly positive oracle
denominator even when the interval contains zero. -/
theorem Model.quotient (G : Model K p) (hv : v ∈ Set.Ico (0:ℝ) 1) (δ : Rule K m) :
    excess p δ v = risk (table K m p v) δ / oracle (source K p v) 0 (2*m) - 1 := by
  change _ = risk (table K m p v) δ / bayesRisk (table K m p v) - 1
  rw [excess,sub_div,div_self (G.pos hv m).ne']

def D (K m : ℕ) (p : ℝ) (V : Set ℝ) :=
  ⨅ δ : RandomizedDecoder (Record K (2*m)) Bool,
    ⨆ v : V, risk (experiment (source K p v.val) 0 (2*m)) δ /
      oracle (source K p v.val) 0 (2*m) - 1

theorem Model.paper_penalty (G : Model K p) (hV : V ⊆ Set.Ico 0 1) (m : ℕ) :
    D K m p V = penalty K m p V := by
  unfold D iInf penalty
  congr 2
  funext δ
  unfold iSup worst
  congr 1
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val,v.property,G.quotient (hV v.property) δ⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,(G.quotient (hV hv) δ).symm⟩

/-- The same minimax functional on the two calibrated examples of the paper. -/
theorem Model.pair_eq (G : Model K p) (m : ℕ) :
    D K m p {p,3/4} = idealPenalty K m p := by
  have hp : p < 1 := G.rate.trans_lt ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) K]))
  have hS : ({p,3/4} : Set ℝ) ⊆ Set.Ico 0 1 := by
    intro v hv
    rcases Set.mem_insert_iff.mp hv with h|h
    · exact h.symm ▸ (show p ∈ Set.Ico (0:ℝ) 1 from ⟨G.hp.le,hp⟩)
    · rw [Set.mem_singleton_iff.mp h]
      norm_num
  rw [G.paper_penalty hS]
  unfold penalty idealPenalty minimax
  congr 2
  funext δ
  rw [worst,Set.image_insert_eq,Set.image_singleton,csSup_pair]
  rfl

/-- The full continuous-family statement, with the critical decoder, strict
converse and the Markov exponent under exactly the stated rate hypothesis. -/
theorem theorem3 (hk : 2 ≤ K) (hp : 0 < p) (hr : p ≤ 1/((K:ℝ)+17))
    (hV : V ⊆ Set.Ico 0 1) (ho : Set.OrdConnected V)
    (hn : ∃ a ∈ V, ∃ b ∈ V, a < b) :
    let h := 1-K*p
    let L := h/p
    let x := 4/(L+√(L^2+8*L))
    let w := 1-1/(1+x)^2
    (Tendsto (fun m => D K m p V) atTop (𝓝 0) ↔ w ≤ sInf V) ∧
    Tendsto (fun m => worst (Set.Ico w 1) p (design K m p w)) atTop (𝓝 0) ∧
    (sInf V < w → 0 < liminf (fun m => ENNReal.ofReal (D K m p V)) atTop) ∧
    Tendsto (fun m => D K m p {p,3/4}) atTop (𝓝 0) ∧
    ∀ v ∈ Set.Ioo (0:ℝ) 1,
      let P := source K p v
      let Q := markov K h p
      let c := log (2*√(h*p)/H K p v)
      Tendsto (fun m : ℕ => log (deploy P Q 0 (2*m)/oracle P 0 (2*m)) /
        ((2*m+1:ℕ):ℝ)) atTop (𝓝 c) ∧
      (0 < c ↔ v ≠ p/(h+p)) := by
  have G : Model K p := ⟨hk,hp,hr⟩
  obtain ⟨hs,hd,hl⟩ := sharp_cutoff hk hp hr hV ho hn
  simp only [G.paper_penalty hV]
  have hpair : Tendsto (fun m => D K m p {p,3/4}) atTop (𝓝 0) := by
    simp only [G.pair_eq]
    exact (distance_separation hk hp hr).1
  refine ⟨hs,hd,hl,hpair,fun v hv => ?_⟩
  exact recurrence_log_ratio hk hp (hr.trans_lt (one_div_lt_one_div_of_lt
    (by positivity : 0 < (K:ℝ)+2) (by linarith))) hv.1 hv.2

end
end RenewalQEC.Distance.Interval
