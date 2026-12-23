import RenewalQEC.GFactorPairs

/-! # G.4–G.5. Matrix action on compatible pairs without duplicating the transitions -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor
noncomputable section
open Real Finset
open scoped Classical
variable {I J K H : Type} {v w q r t a : ℝ}

variable {P : Table I J} {Q : Table K H} {e : I → Bool} {f : K → Bool}
variable [Fintype J] [Fintype H]

def weighted (P : Table I J) (t : ℝ) (i : I) (s : Symbol) (j : J) :=
  P.prob i s j * P.scale i s ^ t

def action (P : Table I J) (Q : Table K H) (t : ℝ) (z : I × K → ℝ) (i : I × K) :=
  ∑ s, ∑ j, weighted P t i.1 s j *
    ∑ k, weighted Q (1-t) i.2 (reverse s) k *
      z (P.next i.1 s j,Q.next i.2 (reverse s) k)

theorem action_eq (z : I × K → ℝ) (i : I × K) :
    (combine P Q).graph.step t z i = action P Q t z i := by
  rw [Mesh.action,action]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [combine,weighted,Surface.weight]
  ring

variable (hp : Covers P e v r) (hq : Covers Q f w r)
variable [Fintype I] [Fintype K]

include hp hq

theorem lower (h1 : Ordinary P v q r) (h2 : Ordinary Q w q r)
    (ha : 0 ≤ a) {z : I × K → ℝ} (hz : ∀ i ∈ pairs e f, 0 < z i)
    (he : ∀ i ∈ pairs e f, a*z i ≤ action P Q t z i) : Low v w q r t a := by
  refine ⟨ha,pairs e f,J × H,inferInstance,pair_ne hp hq,inferInstance,
    pairedMesh hp hq,fun k => z k,nodes hp hq,pair_ordinary hp hq h1 h2,
    fun i => hz i i.property, fun i => ?_⟩
  rw [pair_row,action_eq]
  exact he i i.property

theorem upper (h1 : Powered P v q r) (h2 : Powered Q w q r)
    (ha : 0 ≤ a) {z : I × K → ℝ} (hz : ∀ i ∈ pairs e f, 0 < z i)
    (he : ∀ i ∈ pairs e f, action P Q (1/2) z i ≤ a*z i) : High v w q r a := by
  refine ⟨ha,pairs e f,J × H,inferInstance,pair_ne hp hq,inferInstance,
    pairedMesh hp hq,fun k => z k,nodes hp hq,
    (oriented P Q e).restricted_starts _ (closed hp hq) (includes hp hq),
    pair_powered hp hq h1 h2,fun i => hz i i.property,fun i => ?_⟩
  rw [pair_row,action_eq]
  exact he i i.property

omit [Fintype I] [Fintype K] in
theorem raw {m : ℕ} {l u : ℝ} {z : I × K → ℝ} (hz : ∀ i ∈ pairs e f, 0 < z i)
    (he : ∀ i ∈ pairs e f, action P Q ((m:ℝ)/256) z i / z i ∈ Set.Icc l u) :
    Certificate.Raw (pairedMesh hp hq) m l u := by
  refine ⟨fun k => z k, fun i => hz i i.property, fun i => ?_⟩
  rw [pair_row,action_eq]
  exact he i i.property

end
end RenewalQEC.Distance.Surface.Line.Grid.Factor
