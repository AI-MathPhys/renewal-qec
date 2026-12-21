import RenewalQEC.DistanceRemainder
import RenewalQEC.MethodsPairDerivative

/-! # Why the three-site absolute floors are asymptotic

At every sufficiently small positive u, p = u² and q = u, the same
randomized decision on both boundary records has strictly smaller
excess under both laws than the leading p/6 per record.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology Distance Distance.LinearPair
namespace PairFloors


def advantage (b : Bool) (t : Time 2) (u : ℝ) :=
  scaled b t b u - scaled b t (!b) u

def first (b : Bool) : ℝ := if b then 1/4 else 1/2

theorem advantage_deriv (b : Bool) (t : Time 2) (ht : t = 0 ∨ t = Fin.last 2) :
    HasDerivAt (advantage b t) (-3/2) 0 := by
  have h := (mass_derivative b t ht b).sub (mass_derivative b t ht (!b))
  unfold advantage
  cases b <;> norm_num [recur, Pi.sub_def] at h ⊢ <;> exact h

theorem advantage_zero (b : Bool) (t : Time 2) (ht : t = 0 ∨ t = Fin.last 2) :
    advantage b t 0 = first b := by
  have hu := Expansion.to_zero
  have hp : Tendsto (fun u : ℝ => u^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hu.pow 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with u h
    exact pow_pos (show 0 < u from h) _
  have hq : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_mono_right Set.Ioi_subset_Ici_self tendsto_id
  have h := leading_gap (by decide : 0 < 2) hp hq ht
  refine tendsto_nhds_unique ((advantage_deriv b t ht).continuousAt.tendsto.comp hu) ?_
  cases b
  · refine h.1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp [advantage,scaled_eq _ _ _ (show 0 < u from hu),gap,lawA,recur]
  · refine h.2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp [advantage,scaled_eq _ _ _ (show 0 < u from hu),gap,lawB,recur]

theorem strict_gap (b : Bool) (t : Time 2) (ht : t = 0 ∨ t = Fin.last 2) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < advantage b t u ∧ advantage b t u < first b := by
  have hd := advantage_deriv b t ht
  have hg := (hd.continuousAt.tendsto.comp Expansion.to_zero)
  rw [advantage_zero b t ht] at hg
  have hl := slope_right (hd.sub_const (first b)) (sub_eq_zero.mpr (advantage_zero b t ht))
  filter_upwards [self_mem_nhdsWithin,hg.eventually_const_lt
    (show 0 < first b by cases b <;> norm_num [first]),hl.eventually_lt_const (by norm_num :
    (-3:ℝ)/2 < 0)] with u hu h₁ h₂
  exact ⟨h₁,sub_neg.mp (by simpa using (div_lt_iff₀ (show 0 < u from hu)).mp h₂)⟩

def third : RandomizedDecoder (Rec 2) Bool :=
  LP.coin (fun _ => 1/3) (by intro; constructor <;> norm_num)

def pathTable (b : Bool) (u : ℝ) := table 2 (u^2) (recur b u) u

theorem below_single (b : Bool) (t : Time 2) (ht : t = 0 ∨ t = Fin.last 2) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ),
      recordExcessRisk (pathTable b u) third (conflict t) < u^2/6 := by
  filter_upwards [self_mem_nhdsWithin, strict_gap b t ht] with u hu h
  have hpos : 0 < u := hu
  have h2 : 0 < u^2 := by positivity
  have he : 0 < pathTable b u (conflict t) b - pathTable b u (conflict t) (!b) ∧
      pathTable b u (conflict t) b - pathTable b u (conflict t) (!b) < first b * u^2 := by
    rw [advantage,scaled_eq _ _ _ hpos,scaled_eq _ _ _ hpos,← sub_div] at h
    exact ⟨(div_pos_iff_of_pos_right h2).mp h.1,(div_lt_iff₀ h2).mp h.2⟩
  rw [LP.binary_loss,LP.loss]
  cases b <;> simp only [Bool.not_true,Bool.not_false,first,↓reduceIte, Bool.false_eq_true,
    third,LP.coin] at he ⊢
  · rw [max_eq_left (sub_pos.mp he.1).le]; linarith
  · rw [max_eq_right (sub_pos.mp he.1).le]; linarith

theorem below_both :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ b : Bool,
      recordExcessRisk (pathTable b u) third (conflict 0) +
        recordExcessRisk (pathTable b u) third (conflict (Fin.last 2)) < u^2/3 := by
  rw [Filter.eventually_all]
  intro b
  filter_upwards [below_single b 0 (Or.inl rfl),below_single b (Fin.last 2) (Or.inr rfl)]
    with u h₁ h₂
  linarith

end PairFloors
end
end RenewalQEC.Methods
