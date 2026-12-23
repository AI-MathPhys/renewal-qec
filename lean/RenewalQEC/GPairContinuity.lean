import RenewalQEC.GPairBase

/-! # G.1. Continuity of the off-diagonal test on interior laws -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset Interval
variable {K : ℕ} {p : ℝ} {X : Type} [TopologicalSpace X] {v w : X → ℝ}

theorem atom_continuous (G : Model K p) (hv : ∀ x, v x ∈ Set.Ioo (0:ℝ) 1)
    (hc : Continuous v) (i : Boundary) : Continuous (fun x => A K p (v x) i) := by
  unfold A
  refine Continuous.div ?_ ?_ ?_
  · rcases i with ⟨_|_,_|_⟩ <;> simp [edgePair,quietMass] <;> fun_prop
  · unfold quietMass
    fun_prop
  intro x
  have hp := G.hp
  have hh : 0 < quietMass K p (v x) := lt_trans (by positivity) (G.quiet (hv x).1.le)
  exact (lt_of_lt_of_le (by positivity) (le_max_left _ _)).ne'

theorem pair_continuous (G : Model K p) (hv : ∀ x, v x ∈ Set.Ioo (0:ℝ) 1)
    (hw : ∀ x, w x ∈ Set.Ioo (0:ℝ) 1) (hc : Continuous v) (hd : Continuous w) :
    Continuous (fun x => pairBase K p (v x) (w x)) := by
  let T := Set.Icc (0:ℝ) 1
  have hk : IsCompact T := isCompact_Icc
  haveI : CompactSpace T := isCompact_iff_compactSpace.mp hk
  have ht : Continuous (fun z : X × T => (z.2:ℝ)) := continuous_subtype_val.comp continuous_snd
  have hf : Continuous (fun z : X × T => Z K p (v z.1) (w z.1) z.2) := by
    unfold Z moment
    refine continuous_finsetSum _ fun i _ => ?_
    exact (((atom_continuous G hv hc i).comp continuous_fst).rpow ht
      (fun z => .inl (posA G (hv z.1) i).ne')).mul
      (((atom_continuous G hw hd (toggle true i)).comp continuous_fst).rpow
        (continuous_const.sub ht) (fun z => .inl (posA G (hw z.1) (toggle true i)).ne'))
  have he (x : X) : (fun t : T => Z K p (v x) (w x) t) '' Set.univ =
      Z K p (v x) (w x) '' T := by
    ext y
    constructor
    · rintro ⟨t,_,rfl⟩; exact ⟨t,t.property,rfl⟩
    rintro ⟨t,h,rfl⟩; exact ⟨⟨t,h⟩,Set.mem_univ _,rfl⟩
  have hm := isCompact_univ.continuous_sInf
    (f := fun (x : X) (t : T) => Z K p (v x) (w x) t) hf
  simp only [he] at hm
  exact hm

end
end RenewalQEC.Distance.SuppG
