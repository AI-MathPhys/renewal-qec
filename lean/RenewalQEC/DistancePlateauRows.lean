import RenewalQEC.DistancePlateauLimits
import RenewalQEC.DistancePlateauGrid

/-! # Supplement A. Limits for every nonnegative mixture of laws A and B -/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology
namespace Plateau


def A (c : ℝ) := scaledRow c (fun p => p)
def B (c : ℝ) := scaledRow c (fun _ => 3/4)
def combined (c a b p : ℝ) := mixture (A c p) (B c p) a b

variable {c a b : ℝ}

theorem both_rows (hc : 1 ≤ c) (y : Obs) (d : Bool) :
    (Bracket (fun p => A c p y d) ((rowLo 0 y d : ℝ)/64) ∧
      (rowCap 0 y d < 4096 → Tendsto (fun p => A c p y d) (𝓝[>] 0) (𝓝 ((rowLo 0 y d : ℝ)/64)))) ∧
    (Bracket (fun p => B c p y d) ((rowLo 3 y d : ℝ)/64) ∧
      (rowCap 3 y d < 4096 → Tendsto (fun p => B c p y d) (𝓝[>] 0) (𝓝 ((rowLo 3 y d : ℝ)/64)))) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨row_interval hc (by decide : 0 ≤ (4:ℕ)) (by simpa using hp)
    (v := fun p => p) ?_ y d,
    row_interval hc (by decide : (3:ℕ) ≤ 4) (v := fun _ => 3/4)
      (by norm_num) (Eventually.of_forall fun _ => by norm_num) y d⟩
  exact (eventually_mem_nhdsWithin.and (hp.eventually (gt_mem_nhds zero_lt_one)))

def mixValue (a b : ℝ) (k l : ℕ) := a*((k:ℝ)/64) + b*((l:ℝ)/64)

theorem winner_value (hc : 1 ≤ c) (a b : ℝ) (y : Obs) (d : Bool) (k l : ℕ)
    (h : wins (counts y d 0) (counts y d 3) k l) :
    Tendsto (fun p => combined c a b p y d) (𝓝[>] 0) (𝓝 (mixValue a b k l)) := by
  simp only [wins,counts_exact,usable,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h1,h2⟩,rfl,rfl⟩ := h
  obtain ⟨hu,hv⟩ := both_rows hc y d
  exact ((hu.2 h1).const_mul a).add ((hv.2 h2).const_mul b)

theorem loser_bound (hc : 1 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (y : Obs) (d : Bool) (k l : ℕ)
    (h : below (counts y d 0) (counts y d 3) k l) :
    Bracket (fun p => combined c a b p y d) (mixValue a b k l) := by
  simp only [below,counts_exact,decide_eq_true_eq] at h
  obtain ⟨⟨⟨f,u,hu,hu',hf⟩,_⟩,⟨⟨g,v,hv,hv',hg⟩,_⟩⟩ := both_rows hc y d
  refine ⟨_,_,(hu.const_mul a).add (hv.const_mul b),?_,?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
      (Nat.cast_le.mpr h.1) (by norm_num : (0:ℝ) ≤ 64)).trans hu') ha)
      (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
      (Nat.cast_le.mpr h.2) (by norm_num : (0:ℝ) ≤ 64)).trans hv') hb)
  · filter_upwards [hf,hg] with p h1 h2
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

def lossAt (c a b : ℝ) (t : Code) (p : ℝ) :=
  min (combined c a b p (obsOf t) false) (combined c a b p (obsOf t) true)

theorem common_row (hc : 1 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (t : Code) (k l : ℕ) (h : check t k l false) :
    Tendsto (lossAt c a b t) (𝓝[>] 0) (𝓝 (mixValue a b k l)) := by
  simp only [check,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact min_of_bracket (winner_value hc a b _ _ _ _ h1) (loser_bound hc ha hb _ _ _ _ h2) le_rfl
  · exact (min_of_bracket (winner_value hc a b _ _ _ _ h1) (loser_bound hc ha hb _ _ _ _ h2)
      le_rfl).congr (fun _ => min_comm _ _)

theorem split_row (hc : 1 ≤ c) (a b : ℝ) (t : Code) (h : check t 0 4 true) :
    Tendsto (lossAt c a b t) (𝓝[>] 0) (𝓝 (min (mixValue a b 64 4) (mixValue a b 0 24))) := by
  simp only [check,↓reduceIte,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact (winner_value hc a b _ _ _ _ h1).min (winner_value hc a b _ _ _ _ h2)
  · exact ((winner_value hc a b _ _ _ _ h1).min (winner_value hc a b _ _ _ _ h2)).congr
      (fun _ => min_comm _ _)

def value (a b : ℝ) : Group → ℝ
  | .empty => mixValue a b 0 0
  | .edge => mixValue a b 64 4
  | .middle => mixValue a b 64 64
  | .split => min (mixValue a b 64 4) (mixValue a b 0 24)
  | .collision => mixValue a b 64 16

theorem row_limit (hc : 1 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (t : Code) :
    Tendsto (lossAt c a b t) (𝓝[>] 0) (𝓝 (value a b (group t))) := by
  have h := all_records t
  unfold verified at h
  cases ht : group t <;> rw [ht] at h
  · exact common_row hc ha hb t 0 0 h
  · exact common_row hc ha hb t 64 4 h
  · exact common_row hc ha hb t 64 64 h
  · exact split_row hc a b t h
  · exact common_row hc ha hb t 64 16 h

end Plateau

end
end RenewalQEC.Distance
