import RenewalQEC.GLineContinuity

/-! # G.4. Continuity of the minimum and implications of the line enclosures -/
namespace RenewalQEC.Distance.Surface.Line
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {n k : ℕ} {v w r q t : ℝ}


theorem B_continuous {X : Type} [TopologicalSpace X] {Q R : X → ℝ} {a : ℝ}
    (ha : 0 < a) (hl : ∀ x, a ≤ Q x) (hq : Continuous Q) (hr : Continuous R)
    (hv : ∀ x, Valid v (Q x) (R x)) (hw : ∀ x, Valid w (Q x) (R x)) :
    Continuous (fun x => B v w (Q x) (R x)) := by
  let f (x : X) (t : ℝ) := normalized (slope v w (Q x) (R x)) (slope v v (Q x) (R x) (1/2))
    (slope w w (Q x) (R x) (1/2)) t
  have ht : (1/2:ℝ) ∈ rangeT := by constructor <;> norm_num
  have hk : IsCompact rangeT := isCompact_Icc
  haveI : CompactSpace rangeT := isCompact_iff_compactSpace.mp hk
  have h1 := family_continuous ha hl hq hr continuous_const (fun _ => ht) hv hv
  have h2 := family_continuous ha hl hq hr continuous_const (fun _ => ht) hw hw
  have hc : Continuous (fun z : X × rangeT => (z.2:ℝ)) := continuous_subtype_val.comp continuous_snd
  have hs := family_continuous ha (fun z : X × rangeT => hl z.1)
    (hq.comp continuous_fst) (hr.comp continuous_fst) hc (fun z => z.2.property)
    (fun z => hv z.1) (fun z => hw z.1)
  have hf : Continuous (fun z : X × rangeT => f z.1 z.2) :=
    (hs.sub (hc.mul (h1.comp continuous_fst))).sub
      ((continuous_const.sub hc).mul (h2.comp continuous_fst))
  have he (x : X) : (fun t : rangeT => f x t) '' Set.univ = f x '' rangeT := by
    ext y
    constructor
    · rintro ⟨t,_,rfl⟩; exact ⟨t,t.property,rfl⟩
    rintro ⟨t,h,rfl⟩; exact ⟨⟨t,h⟩,Set.mem_univ _,rfl⟩
  have hm := isCompact_univ.continuous_sInf (f := fun (x : X) (t : rangeT) => f x t) hf
  simp only [he] at hm
  exact continuous_exp.comp hm

def exampleB (q : ℝ) := B 0.03 0.50 q 0.008

theorem example_continuous : ContinuousOn exampleB (Set.Icc 0.001 0.008) := by
  rw [continuousOn_iff_continuous_restrict]
  refine B_continuous (Q := fun x : Set.Icc (0.001:ℝ) 0.008 => x.val) (R := fun _ => 0.008)
    (v := 0.03) (w := 0.50) (a := 0.001) (by norm_num) (fun x => x.property.1)
    continuous_subtype_val continuous_const ?_ ?_ <;>
    intro x <;> exact ⟨by constructor <;> norm_num,
      ⟨by linarith [x.property.1],by linarith [x.property.2]⟩,by constructor <;> norm_num⟩

theorem example_crossing (h : exampleB 0.002 < 0.99993) (k : 1.00017 < exampleB 0.008) :
    ∃ q ∈ Set.Ioo (0.002:ℝ) 0.008, exampleB q = 1 := by
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc (by norm_num : (0.002:ℝ) ≤ 0.008)
    (example_continuous.mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
    (show (1:ℝ) ∈ Set.Icc (exampleB 0.002) (exampleB 0.008) by constructor <;> linarith)
  exact ⟨q,⟨lt_of_le_of_ne hq.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hq.2 (by rintro rfl; linarith)⟩,he⟩

end
end RenewalQEC.Distance.Surface.Line
