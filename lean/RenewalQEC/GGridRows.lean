import RenewalQEC.GGridTransfer

/-! # G.4. Finite row witnesses for upper and lower comparisons -/
namespace RenewalQEC.Distance.Surface.Line.Grid
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
variable {v w q r t u a b c : ℝ}

def Low (v w q r t a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ (I J : Type) (_fi : Fintype I) (_ni : Nonempty I) (_fj : Fintype J)
    (M : Mesh I J) (z : I → ℝ), M.Nodes v w r ∧ M.Ordinary v w q r ∧
    (∀ i, 0 < z i) ∧ ∀ i, a*z i ≤ M.graph.step t z i

def High (v w q r a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ (I J : Type) (_fi : Fintype I) (_ni : Nonempty I) (_fj : Fintype J)
    (M : Mesh I J) (z : I → ℝ), M.Nodes v w r ∧ M.Starts v w r ∧ M.Powered v w q r ∧
    (∀ i, 0 < z i) ∧ ∀ i, M.graph.step (1/2) z i ≤ a*z i

theorem low_sound (hv : Valid v q r) (hw : Valid w q r) (ht : t ∈ rangeT)
    (h : Low v w q r t a) : a ≤ L v w q r t := by
  obtain ⟨ha,I,J,fi,ni,fj,M,z,hs,hd,hz,he⟩ := h
  exact (M.graph.lower hz ha he).trans (M.lower_limit hv hw ht hs hd)

theorem high_sound (hv : Valid v q r) (hw : Valid w q r) (h : High v w q r a) :
    L v w q r (1/2) ≤ a := by
  obtain ⟨ha,I,J,fi,ni,fj,M,z,hs,hi,hd,hz,he⟩ := h
  exact (M.upper_limit hv hw hs hi hd).trans (M.graph.radius_le (M.graph.upper hz ha he))

def Decays (v w q r target : ℝ) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ Low v v q r (1/2) a ∧ Low w w q r (1/2) b ∧
    High v w q r c ∧ c / √(a*b) < target

theorem decay_ratio (hv : Valid v q r) (hw : Valid w q r)
    (h : Decays v w q r a) :
    L v w q r (1/2) / √(L v v q r (1/2)*L w w q r (1/2)) < a := by
  obtain ⟨x,y,z,hx,hy,h1,h2,h3,he⟩ := h
  have ht : (1/2:ℝ) ∈ rangeT := by norm_num [rangeT]
  exact lt_of_le_of_lt (div_le_div₀ h3.1 (high_sound hv hw h3) (sqrt_pos_of_pos (mul_pos hx hy))
    (sqrt_le_sqrt (mul_le_mul (low_sound hv hv ht h1) (low_sound hw hw ht h2) hy.le
      (exp_pos _).le))) he

theorem decay_base (hv : Valid v q r) (hw : Valid w q r) (h : Decays v w q r a) :
    B v w q r < a := by
  obtain ⟨t,_,hm,he⟩ := base_at hv hw
  rw [he]
  refine lt_of_le_of_lt (hm (show (1/2:ℝ) ∈ rangeT by norm_num [rangeT])) ?_
  change ratio v w q r (1/2) < a
  rw [ratio,show (1:ℝ)-1/2=1/2 by norm_num,← sqrt_eq_rpow,← sqrt_eq_rpow,
    ← sqrt_mul (show 0 ≤ L v v q r (1/2) from (exp_pos _).le)]
  exact decay_ratio hv hw h

def Rows (M : Mesh I J) (b c t l h : ℝ) : Prop :=
  0 ≤ l ∧ 0 ≤ h ∧ ∃ z : I → ℝ, (∀ i, 0 < z i) ∧
    ∀ i, M.graph.step t z i / z i ∈ Set.Icc (l*Surface.weight t b c) (h*Surface.weight t b c)

theorem rows_sound {M : Mesh I J} (hb : 0 < b) (hc : 0 < c)
    (h : Rows M b c t a u) : M.graph.normalizedRate b c t ∈ Set.Icc a u := by
  obtain ⟨hl,hu,z,hz,he⟩ := h
  have hp := Graph.positive_weight hb hc t
  have hh := M.graph.row_bounds hz (mul_nonneg hl hp.le) (mul_nonneg hu hp.le) he
  exact ⟨(le_div_iff₀ hp).mpr hh.1,(div_le_iff₀ hp).mpr hh.2⟩

end
end RenewalQEC.Distance.Surface.Line.Grid
