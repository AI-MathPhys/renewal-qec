import RenewalQEC.GShortCalibration
import RenewalQEC.GWidening

/-! # D.2. Relative minimax excess on a known widening strip. -/
namespace RenewalQEC.Distance.Surface.Square.Strip
noncomputable section
open Real Filter Topology Finset
open scoped Classical
variable {V : Finset ℝ} {p q r : ℝ} {m : ℕ}

def relative (s : Region m) (p q r : ℝ) (δ : RandomizedDecoder (Data m) Bool) (v : ℝ) :=
  (risk (table s p v q r) δ - bayesRisk (table s p v q r)) / bayesRisk (table s p v q r)

def penalty (s : Region m) (hV : V.Nonempty) (p q r : ℝ) :=
  ⨅ δ, V.sup' hV (relative s p q r δ)

theorem strip_minimax (S : ∀ m, Region m) (hw : Tendsto (fun m => width (S m)) atTop atTop)
    (hV : V.Nonempty) (h : ∀ v ∈ V, Good p v q r) :
    Tendsto (fun m => penalty (S m) hV p q r) atTop (𝓝 0) := by
  obtain ⟨_,_,_,ht⟩ := widening S hw hV h
  let u := hV.choose
  have hu := hV.choose_spec
  let f (m) := deterministicDecoder (rule (S m) hV p q r)
  have h0 (m) (δ) : 0 ≤ V.sup' hV (relative (S m) p q r δ) :=
    le_trans (show 0 ≤ relative (S m) p q r δ u from
      div_nonneg (sub_nonneg.mpr (bayesRisk_le_risk _ _))
        (le_trans (by positivity) (oracle_floor (h u hu) _))) (le_sup' _ hu)
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun m => ?_,?_⟩
  · letI : Nonempty (RandomizedDecoder (Data m) Bool) := ⟨f m⟩
    exact hb.trans_le (le_ciInf (h0 m))
  intro b hb
  filter_upwards [ht b hb] with m hm
  refine lt_of_le_of_lt (ciInf_le
    (show BddBelow (Set.range (fun δ => V.sup' hV (relative (S m) p q r δ))) from
      ⟨0,Set.forall_mem_range.mpr (h0 m)⟩) (f m)) ?_
  obtain ⟨v,hv,he⟩ := exists_mem_eq_sup' hV (relative (S m) p q r (f m))
  rw [he]
  exact (hm v hv).2

end
end RenewalQEC.Distance.Surface.Square.Strip
