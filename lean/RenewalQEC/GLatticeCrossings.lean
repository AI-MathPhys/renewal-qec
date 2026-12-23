import RenewalQEC.GLatticeTests

/-! # G.4–G.5. The six fixed grids, with only the positive test vectors left as inputs -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Lattice
noncomputable section
open Real Finset
variable {n : ℕ} {v w q r : ℝ}
open Arithmetic
open scoped Classical
variable {x : ℝ} {b : Bool}

open Square Square.Column

def DecayTest (n : ℕ) (v w q r a b c : ℝ) : Prop :=
  ∃ (hn : 0 < n) (hv : Valid v q r) (hw : Valid w q r),
    Lower hn hv hv a ∧ Lower hn hw hw b ∧ Upper hn hv hw c

def GrowthTest (n : ℕ) (v w q r a b : ℝ) (m : ℕ) (x y u z e f : ℝ) : Prop :=
  ∃ (hn : 0 < n) (hv : Valid v q r) (hw : Valid w q r),
    Upper hn hv hv a ∧ Upper hn hw hw b ∧ Sample hn hv hw m x y ∧
      Sample hn hv hw (m+1) u z ∧ Sample hn hv hw (m+2) e f

def readoutOne := DecayTest 14 0.03 0.50 0.001 0.008 0.3821139761 0.3442105291 0.3621234050

theorem readoutOne_rows (h : readoutOne) : Certificate.readoutOne := by
  obtain ⟨hn,hv,hw,h1,h2,h3⟩ := h
  exact ⟨low hn hv hv (by norm_num) h1,low hn hw hw (by norm_num) h2,
    high hn hv hw (by norm_num) h3⟩

def readoutTwo := DecayTest 19 0.03 0.50 0.002 0.008 0.3862404132 0.3500042835 0.3676484865

theorem readoutTwo_rows (h : readoutTwo) : Certificate.readoutTwo := by
  obtain ⟨hn,hv,hw,h1,h2,h3⟩ := h
  exact ⟨low hn hv hv (by norm_num) h1,low hn hw hw (by norm_num) h2,
    high hn hv hw (by norm_num) h3⟩

def perfectOne := DecayTest 18 0.03 0.30 0.001 0 0.3533267692 0.3418459539 0.3472469991

theorem perfectOne_rows (h : perfectOne) : Certificate.perfectOne := by
  obtain ⟨hn,hv,hw,h1,h2,h3⟩ := h
  exact ⟨low hn hv hv (by norm_num) h1,low hn hw hw (by norm_num) h2,
    high hn hv hw (by norm_num) h3⟩

def perfectEight := DecayTest 10 0.03 0.75 0.008 0 0.3881719322 0.3445394001 0.3613096751

theorem perfectEight_rows (h : perfectEight) : Certificate.perfectEight := by
  obtain ⟨hn,hv,hw,h1,h2,h3⟩ := h
  exact ⟨low hn hv hv (by norm_num) h1,low hn hw hw (by norm_num) h2,
    high hn hv hw (by norm_num) h3⟩

def readoutGrowth := GrowthTest 17 0.03 0.50 0.008 0.008 0.4069115078 0.3708753650 131
  0.3890817207 0.3890817226 0.3891655825 0.3891655844 0.3893102573 0.3893102591

theorem readoutGrowth_rows (h : readoutGrowth) : Certificate.readoutGrowth := by
  obtain ⟨hn,hv,hw,h1,h2,h3,h4,h5⟩ := h
  obtain ⟨I,J,fi,ni,fj,M,hs,hd,hl,hm,hr⟩ := samples hn hv hw h3 h4 h5
  exact ⟨I,J,fi,ni,fj,M,high hn hv hv (by norm_num) h1,high hn hw hw (by norm_num) h2,
    hs,hd,hl,hm,hr⟩

def perfectGrowth := GrowthTest 24 0.03 0.30 0.008 0 0.3888708663 0.3725087236 129
  0.3808447988 0.3808447997 0.3808731882 0.3808731891 0.3809630363 0.3809630373

theorem perfectGrowth_rows (h : perfectGrowth) : Certificate.perfectGrowth := by
  obtain ⟨hn,hv,hw,h1,h2,h3,h4,h5⟩ := h
  obtain ⟨I,J,fi,ni,fj,M,hs,hd,hl,hm,hr⟩ := samples hn hv hw h3 h4 h5
  exact ⟨I,J,fi,ni,fj,M,high hn hv hv (by norm_num) h1,high hn hw hw (by norm_num) h2,
    hs,hd,hl,hm,hr⟩

theorem readout_signs (a : readoutOne) (b : readoutTwo) (c : readoutGrowth) :
    exampleB 0.001 < 0.99851 ∧ exampleB 0.002 < 0.99993 ∧ 1.00017 < exampleB 0.008 ∧
      ∃ q ∈ Set.Ioo (0.002:ℝ) 0.008, exampleB q = 1 :=
  Certificate.readout_signs (readoutOne_rows a) (readoutTwo_rows b) (readoutGrowth_rows c)

theorem localized_signs (a : perfectOne) (b : perfectGrowth) (c : perfectEight) :
    (exp (exampleGamma 0.30 0.001) < 0.99931 ∧ 1.00027 < exp (exampleGamma 0.30 0.008) ∧
      exp (exampleGamma 0.75 0.008) < 0.98801) ∧
    (∃ q ∈ Set.Ioo (0.001:ℝ) 0.008, exampleGamma 0.30 q = 0) ∧
    (∃ w ∈ Set.Ioo (0.30:ℝ) 0.75, exampleGamma w 0.008 = 0) :=
  Certificate.localized_signs (perfectOne_rows a) (perfectGrowth_rows b) (perfectEight_rows c)


end
end RenewalQEC.Distance.Surface.Line.Grid.Lattice
