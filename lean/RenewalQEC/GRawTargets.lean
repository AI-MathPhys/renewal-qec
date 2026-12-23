import RenewalQEC.GRawRatios

/-! # G.4–G.5. Exact targets on the unnormalized row ratios -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Certificate
noncomputable section
open Real Finset
variable {I J : Type} [Fintype J]
variable {a b c d e f x y v w q r : ℝ} {m : ℕ}

def readoutOne : Prop :=
  Low 0.03 0.03 0.001 0.008 (1/2) 0.3821139761 ∧
  Low 0.50 0.50 0.001 0.008 (1/2) 0.3442105291 ∧
  High 0.03 0.50 0.001 0.008 0.3621234050

theorem readoutOne_bound (h : readoutOne) : Decays 0.03 0.50 0.001 0.008 0.99851 :=
  decay (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2

def readoutTwo : Prop :=
  Low 0.03 0.03 0.002 0.008 (1/2) 0.3862404132 ∧
  Low 0.50 0.50 0.002 0.008 (1/2) 0.3500042835 ∧
  High 0.03 0.50 0.002 0.008 0.3676484865

theorem readoutTwo_bound (h : readoutTwo) : Decays 0.03 0.50 0.002 0.008 0.99993 :=
  decay (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2

def perfectOne : Prop :=
  Low 0.03 0.03 0.001 0 (1/2) 0.3533267692 ∧
  Low 0.30 0.30 0.001 0 (1/2) 0.3418459539 ∧
  High 0.03 0.30 0.001 0 0.3472469991

theorem perfectOne_bound (h : perfectOne) : Decays 0.03 0.30 0.001 0 0.99917 :=
  decay (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2

def perfectEight : Prop :=
  Low 0.03 0.03 0.008 0 (1/2) 0.3881719322 ∧
  Low 0.75 0.75 0.008 0 (1/2) 0.3445394001 ∧
  High 0.03 0.75 0.008 0 0.3613096751

theorem perfectEight_bound (h : perfectEight) : Decays 0.03 0.75 0.008 0 0.988 :=
  decay (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2

theorem readout131 {M : Mesh I J} (h : Raw M 131 0.3890817207 0.3890817226) :
    Rows M 0.4069115078 0.3708753650 (131/256) 1.00047193 1.00047195 := by
  refine normalized ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> norm_num

theorem readout132 {M : Mesh I J} (h : Raw M 132 0.3891655825 0.3891655844) :
    Rows M 0.4069115078 0.3708753650 (132/256) 1.00032516 1.00032518 := by
  refine normalized ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> norm_num

theorem readout133 {M : Mesh I J} (h : Raw M 133 0.3893102573 0.3893102591) :
    Rows M 0.4069115078 0.3708753650 (133/256) 1.00033462 1.00033465 := by
  refine normalized ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> norm_num

theorem perfect129 {M : Mesh I J} (h : Raw M 129 0.3808447988 0.3808447997) :
    Rows M 0.3888708663 0.3725087236 (129/256) 1.00047024 1.00047025 := by
  refine normalized ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> norm_num

theorem perfect130 {M : Mesh I J} (h : Raw M 130 0.3808731882 0.3808731891) :
    Rows M 0.3888708663 0.3725087236 (130/256) 1.00037682 1.00037683 := by
  refine normalized ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> norm_num

theorem perfect131 {M : Mesh I J} (h : Raw M 131 0.3809630363 0.3809630373) :
    Rows M 0.3888708663 0.3725087236 (131/256) 1.00044480 1.00044482 := by
  refine normalized ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> norm_num

end
end RenewalQEC.Distance.Surface.Line.Grid.Certificate
