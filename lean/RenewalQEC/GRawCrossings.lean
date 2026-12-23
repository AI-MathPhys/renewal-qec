import RenewalQEC.GRawTargets

/-! # G.4–G.5. From six collections of raw row bounds to the reported crossings -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Certificate
noncomputable section
open Real Finset
variable {I J : Type} [Fintype I] [Fintype J]
variable {a b c d e f x y v w q r : ℝ} {m : ℕ}

open Square Square.Column

def readoutGrowth : Prop :=
  ∃ (I J : Type) (_fi : Fintype I) (_ni : Nonempty I) (_fj : Fintype J) (M : Mesh I J),
    High 0.03 0.03 0.008 0.008 0.4069115078 ∧ High 0.50 0.50 0.008 0.008 0.3708753650 ∧
    M.Nodes 0.03 0.50 0.008 ∧ M.Ordinary 0.03 0.50 0.008 0.008 ∧
    Raw M 131 0.3890817207 0.3890817226 ∧
    Raw M 132 0.3891655825 0.3891655844 ∧
    Raw M 133 0.3893102573 0.3893102591

theorem readoutGrowth_bound (h : readoutGrowth) :
    Quoted := by
  obtain ⟨I,J,fi,ni,fj,M,h1,h2,hs,hd,hl,hm,hr⟩ := h
  exact ⟨I,J,fi,ni,fj,M,_,_,h1,h2,hs,hd,
    readout131 hl,readout132 hm,readout133 hr⟩

def perfectGrowth : Prop :=
  ∃ (I J : Type) (_fi : Fintype I) (_ni : Nonempty I) (_fj : Fintype J) (M : Mesh I J),
    High 0.03 0.03 0.008 0 0.3888708663 ∧ High 0.30 0.30 0.008 0 0.3725087236 ∧
    M.Nodes 0.03 0.30 0 ∧ M.Ordinary 0.03 0.30 0.008 0 ∧
    Raw M 129 0.3808447988 0.3808447997 ∧
    Raw M 130 0.3808731882 0.3808731891 ∧
    Raw M 131 0.3809630363 0.3809630373

theorem perfectGrowth_bound (h : perfectGrowth) :
    Samples 0.03 0.30 0.008 0 (129/256) (130/256) (131/256) 1.00028 := by
  obtain ⟨I,J,fi,ni,fj,M,h1,h2,hs,hd,hl,hm,hr⟩ := h
  refine ⟨by norm_num [rangeT],by norm_num [rangeT],by norm_num,by norm_num,by norm_num,?_⟩
  exact ⟨I,J,fi,ni,fj,M,_,_,_,_,_,_,_,_,h1,h2,hs,hd,
    perfect129 hl,perfect130 hm,perfect131 hr,
    by norm_num,by norm_num,by norm_num [max_def]⟩

theorem readout_signs (a : readoutOne) (b : readoutTwo) (c : readoutGrowth) :
    exampleB 0.001 < 0.99851 ∧ exampleB 0.002 < 0.99993 ∧ 1.00017 < exampleB 0.008 ∧
      ∃ q ∈ Set.Ioo (0.002:ℝ) 0.008, exampleB q = 1 :=
  line_from_rows (readoutOne_bound a) (readoutTwo_bound b) (readoutGrowth_bound c)

theorem localized_signs (a : perfectOne) (b : perfectGrowth) (c : perfectEight) :
    (exp (exampleGamma 0.30 0.001) < 0.99931 ∧ 1.00027 < exp (exampleGamma 0.30 0.008) ∧
      exp (exampleGamma 0.75 0.008) < 0.98801) ∧
    (∃ q ∈ Set.Ioo (0.001:ℝ) 0.008, exampleGamma 0.30 q = 0) ∧
    (∃ w ∈ Set.Ioo (0.30:ℝ) 0.75, exampleGamma w 0.008 = 0) :=
  square_from_rows (perfectOne_bound a) (perfectGrowth_bound b) (perfectEight_bound c)

end
end RenewalQEC.Distance.Surface.Line.Grid.Certificate
