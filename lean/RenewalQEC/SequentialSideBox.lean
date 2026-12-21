import RenewalQEC.SequentialWordBox

/-! # B.3. Outward propagation through two noisy checks

For one side, sum over both intermediate errors given the center word.
The endpoint weights are natural numbers with a common fixed denominator.
-/
namespace RenewalQEC.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NoisyBox

def change (z : Word) (e : Errors) : Word :=
  fun i => z i ^^ (padBoundary (T := 3) e i.castSucc ^^ padBoundary (T := 3) e i.succ)

def side (θ : CertParam 3) (q : ℝ) (z : Word) :=
  ∑ e : Errors, bernoulliInteriorProb (T := 3) q e * wordProb θ.p θ.ret (change z e)

def digit (lo hi : ℕ) (up bit : Bool) : ℕ :=
  if bit then (if up then hi else lo) else 1000 - (if up then lo else hi)

def dweight (lo hi : ℕ) (up : Bool) (e : Errors) :=
  digit lo hi up (e 0) * digit lo hi up (e 1)

def sideNat (lo hi : ℕ) (b up : Bool) (z : Word) :=
  ∑ e : Errors, dweight lo hi up e * weight b up (change z e)

def termNat (b up : Bool) (z : Word) :=
  weight b up z * sideNat 44 56 b up z * sideNat 95 105 b up z

theorem digits {lo hi : ℕ} (hh : hi ≤ 1000) {q : ℝ}
    (hq : q ∈ Set.Icc ((lo:ℝ)/1000) ((hi:ℝ)/1000)) (bit : Bool) :
    (if bit then q else 1-q) ∈ Set.Icc ((digit lo hi false bit : ℝ)/1000)
      ((digit lo hi true bit : ℝ)/1000) := by
  have hlo : lo ≤ 1000 := by
    have he : (lo:ℝ) ≤ hi := by linarith [hq.1,hq.2]
    exact (Nat.cast_le.mp he).trans hh
  cases bit
  · simp only [digit,Bool.false_eq_true,↓reduceIte,Nat.cast_sub hh,Nat.cast_sub hlo]
    constructor <;> push_cast <;> linarith [hq.1,hq.2]
  · exact hq

theorem scale {r s : ℝ} {a b c d : ℕ} {x y : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : x ∈ Set.Icc ((a:ℝ)/r) ((b:ℝ)/r)) (hy : y ∈ Set.Icc ((c:ℝ)/s) ((d:ℝ)/s)) :
    x*y ∈ Set.Icc (((a*c:ℕ):ℝ)/(r*s)) (((b*d:ℕ):ℝ)/(r*s)) := by
  push_cast
  rw [← div_mul_div_comm,← div_mul_div_comm]
  exact ⟨mul_le_mul hx.1 hy.1 (by positivity) (le_trans (by positivity) hx.1),
    mul_le_mul hx.2 hy.2 (le_trans (by positivity) hy.1) (by positivity)⟩

theorem read_box {lo hi : ℕ} (hh : hi ≤ 1000) {q : ℝ}
    (hq : q ∈ Set.Icc ((lo:ℝ)/1000) ((hi:ℝ)/1000)) (e : Errors) :
    bernoulliInteriorProb (T := 3) q e ∈ Set.Icc ((dweight lo hi false e : ℝ)/(1000*1000))
      ((dweight lo hi true e : ℝ)/(1000*1000)) := by
  unfold bernoulliInteriorProb
  rw [Fin.prod_univ_two]
  exact scale (by norm_num) (by norm_num) (digits hh hq (e 0)) (digits hh hq (e 1))

def den : ℝ := (1000*1000)*100000
def totalDen : ℝ := (100000*den)*den

theorem side_box {lo hi : ℕ} (hh : hi ≤ 1000) {q : ℝ}
    (hq : q ∈ Set.Icc ((lo:ℝ)/1000) ((hi:ℝ)/1000)) {θ : CertParam 3} {b : Bool}
    (h : Box θ b) (z : Word) :
    side θ q z ∈ Set.Icc ((sideNat lo hi b false z : ℝ)/den)
      ((sideNat lo hi b true z : ℝ)/den) := by
  have he (e : Errors) := scale (by norm_num) (by norm_num)
    (read_box hh hq e) (word_box h (change z e))
  simp only [Set.mem_Icc,side,sideNat,Nat.cast_sum,Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun e _ => (he e).1, Finset.sum_le_sum fun e _ => (he e).2⟩

def term (θ : CertParam 3) (z : Word) :=
  wordProb θ.p θ.ret z * side θ θ.qL z * side θ θ.qR z

theorem term_box {θ : CertParam 3} {b : Bool} (h : Box θ b) (z : Word) :
    term θ z ∈ Set.Icc ((termNat b false z : ℝ)/totalDen) ((termNat b true z : ℝ)/totalDen) := by
  have hl := side_box (by decide : 56 ≤ 1000) (lo := 44) (q := θ.qL)
    (by convert h.left using 2 <;> norm_num) h z
  have hr := side_box (by decide : 105 ≤ 1000) (lo := 95) (q := θ.qR)
    (by convert h.right using 2 <;> norm_num) h z
  have hd : 0 < den := by norm_num [den]
  exact scale (by positivity) hd (scale (by norm_num) hd (word_box h z) hl) hr

end NoisyBox

end
end RenewalQEC.Sequential
