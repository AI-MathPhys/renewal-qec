import RenewalQEC.GBind

/-! # G.5. The assignment index covers every physically compatible exterior pair -/
namespace RenewalQEC.Distance.Surface.Square.Column
noncomputable section
open Real Finset Methods.Patch
open scoped Classical
variable {m : ℕ} {p v w q r t : ℝ}

theorem prescribed {X : Type} [Fintype X] [DecidableEq X] (S : Finset X) (x : S → Bool) (z : X → Bool)
    (h : ∀ i : S, x i = z i) :
    ∏ i, keep (prescribe S x i) (z i) = 1 := by
  refine prod_eq_one fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [prescribe,hi,h,keep]
  simp [prescribe,hi,keep]

theorem covers_all (m : ℕ) : Covers (fun i : Index m => (assignments i).first)
    (fun i => (assignments i).second) (fun i => (assignments i).shift) := by
  intro z y he
  obtain ⟨C,hC,hs,ht⟩ := physical_cover he
  let D : Bundle m := (⟨C,hC⟩,parallel z y)
  let x : Bits D := (fun i => (z.1.1 i.val).2,fun j => z.2 j.val)
  refine ⟨⟨D,x⟩,ht,?_,?_⟩
  · exact (congrArg₂ (· * ·)
      (prescribed _ x.1 (fun u => (z.1.1 u).2) (fun _ => rfl))
      (prescribed _ x.2 z.2 (fun _ => rfl))).trans (one_mul _)
  have hn (i : ↥(maskSet C)) : (!(x.1 i)) = (y.1.1 i.val).2 := by
    have h := (mem_filter.mp (hs (mem_filter.mp i.property).2)).2.2
    rw [terminal_site,terminal_site] at h
    exact (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ h
  have hm (i : ↥D.2) : (!(x.2 i)) = y.2 i.val :=
    (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ (mem_filter.mp i.property).2
  exact (congrArg₂ (· * ·)
    (prescribed (maskSet C) (fun i => !(x.1 i)) (fun u => (y.1.1 u).2) hn)
    (prescribed D.2 (fun i => !(x.2 i)) y.2 hm)).trans (one_mul _)

end
end RenewalQEC.Distance.Surface.Square.Column
