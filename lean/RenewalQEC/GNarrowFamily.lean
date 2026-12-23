import RenewalQEC.GMovingUniform
import RenewalQEC.GNarrowPair

/-! # G.2. A uniform Gaussian envelope for every pair on the interval -/
namespace RenewalQEC.Distance.Narrow
noncomputable section
open Real Finset Interval SuppG Filter Topology
variable {v w x y a b c d e f : ℝ}

abbrev normalizedAtom := A 2 0.03
def decay (v w : ℝ) := exp (-4.6*(v-w)^2)
theorem midJ : (0.0005:ℝ) ∈ J := by norm_num [J]
theorem subset : J ⊆ Set.Ioo (0:ℝ) 1 := fun _ h => interiorJ h

theorem atom_cont (i : Boundary) : ContinuousOn (fun v => normalizedAtom v i) J := by
  refine ContinuousOn.congr ?_ (fun v hv => law hv i)
  apply ContinuousOn.div _ _ (fun v hv => (pos_E hv).ne')
  · rcases i with ⟨_|_,_|_⟩ <;> simp only [P,edgePair,Bool.false_eq_true,Bool.true_eq_false,
      if_true,if_false,α,β,χ] <;> fun_prop
  · unfold E α β χ; fun_prop

theorem reverse_order (hv : v ∈ J) (s : Bool) :
    normalizedAtom v (toggle s (false,false)) < normalizedAtom v (false,false) := by
  rw [normalizedAtom,law hv,law hv,div_lt_div_iff_of_pos_right (pos_E hv)]
  cases s <;> simp [P,toggle,edgePair,α,β] <;> linarith [hv.1]

def Uniform (C : ℝ) := ∀ v ∈ J, ∀ w ∈ J, ∀ s : Bool, ∀ n : ℕ,
    √((n:ℝ)+1)*overlap (normalizedAtom v) (normalizedAtom w ∘ toggle s) n ≤
      C*decay v w ^ n

theorem uniform : ∃ C, 0 < C ∧ Uniform C := by
  let S := J ×ˢ J
  have hj : IsCompact J := isCompact_Icc
  have hn : S.Nonempty := ⟨(0.0005,0.0005),midJ,midJ⟩
  let P := fun x : ℝ × ℝ => normalizedAtom x.1
  let Q := fun (s : Bool) (x : ℝ × ℝ) => normalizedAtom x.2 ∘ toggle s
  have hp (x) (hx : x ∈ S) := posA model (interiorJ hx.1)
  have hq (s x) (hx : x ∈ S) (i) : 0 < Q s x i := posA model (interiorJ hx.2) _
  have h1 (i) : ContinuousOn (fun x => P x i) S :=
    (atom_cont i).comp continuousOn_fst (fun _ h => h.1)
  have h2 (s i) : ContinuousOn (fun x => Q s x i) S :=
    (atom_cont (toggle s i)).comp continuousOn_snd (fun _ h => h.2)
  have h3 (s x) (hx : x ∈ S) : ∃ i j, P x i < P x j ∧ Q s x j < Q s x i := by
    refine ⟨toggle s (false,false),(false,false),reverse_order hx.1 s,?_⟩
    unfold Q
    rw [Function.comp_apply,Function.comp_apply,Law.twice]
    exact reverse_order hx.2 s
  let τ := fun x : ℝ × ℝ => tilt x.1 x.2
  have ht : ContinuousOn τ S := by unfold τ tilt; fun_prop
  have hi (x) (hx : x ∈ S) : τ x ∈ Set.Icc (1/4:ℝ) (3/4) := by
    have he := tilt_box hx.1 hx.2
    unfold τ; constructor <;> linarith [he.1,he.2]
  choose C hC hu using fun s => moving_uniform P (Q s) τ ht hi (hj.prod hj) hn hp (hq s) (h3 s) h1 (h2 s)
  refine ⟨C false+C true,add_pos (hC _) (hC _),?_⟩
  intro v hv w hw s n
  have hh := hu s (v,w) ⟨hv,hw⟩ n
  have hl : C s ≤ C false+C true := by cases s <;> linarith [hC true,hC false]
  have hz := tilt_pos (t := τ (v,w)) (hp (v,w) ⟨hv,hw⟩) (hq s (v,w) ⟨hv,hw⟩)
  refine hh.trans (mul_le_mul hl (pow_le_pow_left₀ hz.le ?_ n)
    (pow_nonneg hz.le n) (add_pos (hC _) (hC _)).le)
  change moment (A 2 0.03 v) (A 2 0.03 w ∘ toggle s) (tilt v w) ≤ _
  rw [shift_eq,decay]
  exact (pair_bound hv hw).2.trans (by nlinarith [sq_nonneg (v-w),add_one_le_exp (-4.6*(v-w)^2)])

end
end RenewalQEC.Distance.Narrow
