import RenewalQEC.GWeightedMin

/-! # G.3. Uniform half-tilt bounds on the benchmark interval -/
namespace RenewalQEC.Distance.TwoRecords
noncomputable section
open Real Finset Interval SuppG
variable {v w : ℝ}
abbrev normalizedAtom := A 2 0.03

theorem atom_cont (i : Boundary) : ContinuousOn (fun v => normalizedAtom v i) J := by
  have h (v : ℝ) (hv : v ∈ J) : normalizedAtom v i =
      edgePair (U v^2) (R v^2) (V v^2) i / H v := TwoRecords.scaled hv i
  refine ContinuousOn.congr ?_ h
  apply ContinuousOn.div _ _ (fun v hv => (H_pos hv).ne')
  · rcases i with ⟨_|_,_|_⟩ <;> simp only [edgePair,Bool.false_eq_true,Bool.true_eq_false,
      if_true,if_false,U,R,V] <;> fun_prop
  · unfold H U R V; fun_prop

theorem reverse_order (hv : v ∈ J) (s : Bool) :
    normalizedAtom v (toggle s (false,false)) < normalizedAtom v (false,false) := by
  rw [normalizedAtom,TwoRecords.scaled hv,TwoRecords.scaled hv,div_lt_div_iff_of_pos_right (H_pos hv)]
  obtain ⟨h1,h2,_⟩ := coords hv
  cases s <;> simp [toggle,edgePair,h1,h2] <;> linarith [hv.1]

def UniformHalf (C : ℝ) := ∀ v ∈ J, ∀ w ∈ J, ∀ s : Bool, ∀ a b : ℝ,
    0 ≤ a → 0 ≤ b → ∀ n : ℕ,
    √((n:ℝ)+1)*shiftedBill (normalizedAtom v) (normalizedAtom w ∘ toggle s) n a b ≤
      C*√(a*b)*Z 2 0.03 v w (1/2)^n

theorem uniform_half : ∃ C, 0 < C ∧ UniformHalf C := by
  let S := J ×ˢ J
  have hj : IsCompact J := isCompact_Icc
  have hn : S.Nonempty := ⟨(0.03,0.03),OneRecord.leftJ,OneRecord.leftJ⟩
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
  choose C hC hu using fun s => half_uniform P (Q s) (hj.prod hj) hn hp (hq s) (h3 s) h1 (h2 s)
  refine ⟨C false+C true,add_pos (hC _) (hC _),?_⟩
  intro v hv w hw s a b ha hb n
  have hh := hu s (v,w) ⟨hv,hw⟩ a b ha hb n
  have hl : C s ≤ C false+C true := by cases s <;> linarith [hC true,hC false]
  rw [← shift_eq 2 0.03 v w s]
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (sqrt_nonneg _))
    (pow_nonneg (mid_pos (hp (v,w) ⟨hv,hw⟩) (hq s (v,w) ⟨hv,hw⟩)).le _))

end
end RenewalQEC.Distance.TwoRecords
