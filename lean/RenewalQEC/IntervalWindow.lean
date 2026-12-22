import RenewalQEC.IntervalPanel

/-! # A finite window certificate, independent of the decoder -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Finset
variable {K m k j i t : ℕ} {p s q A R B D : ℝ} {P Q : Law K m p}

def factor (B : ℝ) := 4*exp (12*B^2)
def normCost (K : ℕ) := 32+5*(K:ℝ)
def stepSize (A : ℝ) := 2*A+log 4

structure Window (P Q : Law K m p) (s q A R B D : ℝ) : Prop where
  size : (2:ℝ)*m+1 = s^2
  large : 16 ≤ s
  prob : q ∈ Set.Ioo (0:ℝ) 1
  high : 3/4 < q
  pos : 0 < A
  rat : 0 < R
  width : 1 ≤ B
  wide : 3*R+4 ≤ B*((1-q)/2)
  room : 8*B ≤ (1-q)/2*s
  slopeP : A ≤ odds P.a P.b
  slopeQ : odds Q.a Q.b ≤ A
  pushP : -R*A+stepSize A/s ≤ odds P.c P.b
  pushQ : odds Q.c Q.b ≤ -R*A-stepSize A/s
  loss : 0 < D
  floorP : 0 < bayesRisk P.tab
  floorQ : 0 < bayesRisk Q.tab
  capP : √((2:ℝ)*m+2)*bayesRisk P.tab ≤ normCost K*P.aff^(2*m+1)
  capQ : √((2:ℝ)*m+2)*bayesRisk Q.tab ≤ normCost K*Q.aff^(2*m+1)
  tiltP : ∀ k j : ℕ, (k:ℝ)+j=s^2 → |center q k j| ≤ s →
    D*mass q k j ≤ mass (ratio P.a P.c) k j
  tiltQ : ∀ k j : ℕ, (k:ℝ)+j=s^2 → |center q k j| ≤ s →
    D*mass q k j ≤ mass (ratio Q.a Q.c) k j

theorem Window.signs (W : Window P Q s q A R B D) (hi : i ≤ k) (ht : t ≤ j)
    (h1 : 0 ≤ 2*(i:ℝ)-k) (h2 : s ≤ 2*(t:ℝ)-j)
    (h3 : |2*(i:ℝ)-k-R*(2*(t:ℝ)-j)| ≤ 2) :
    log 4 ≤ score P (i,k-i,t,j-t) ∧ score Q (i,k-i,t,j-t) ≤ -log 4 := by
  have hs : 0 < s := by linarith [W.large]
  have hu : 0 < stepSize A := add_pos (mul_pos (by norm_num) W.pos) (log_pos (by norm_num))
  have hl : 0 ≤ 2*(t:ℝ)-j := hs.le.trans h2
  have he : stepSize A ≤ (2*(t:ℝ)-j)*(stepSize A/s) := by
    have hh := mul_le_mul_of_nonneg_right h2 (div_pos hu hs).le
    rw [mul_comm s,div_mul_cancel₀ _ hs.ne'] at hh
    exact hh
  unfold stepSize at he
  have hh := mul_le_mul_of_nonneg_left W.pushP hl
  have hh' := mul_le_mul_of_nonneg_left W.pushQ hl
  unfold stepSize at hh hh'
  simp only [score,Nat.cast_sub hi,Nat.cast_sub ht]
  obtain ⟨hl',hr⟩ := abs_le.mp h3
  constructor
  · linarith only [he,hh,mul_le_mul_of_nonneg_left W.slopeP h1,
      mul_le_mul_of_nonneg_right hl' W.pos.le]
  · linarith only [he,hh',mul_le_mul_of_nonneg_left W.slopeQ h1,
      mul_le_mul_of_nonneg_right hr W.pos.le]

theorem normalized_root (P : Law K m p) (hpos : 0 < bayesRisk P.tab)
    (hcap : √((2:ℝ)*m+2)*bayesRisk P.tab ≤ normCost K*P.aff^(2*m+1))
    (hi : i ≤ k) (ht : t ≤ j) (hn : k+j=2*m+1)
    {x : ℝ} (hx : 0 ≤ x) (hm : x ≤ mass (ratio P.a P.c) k j) :
    √((2:ℝ)*m+2)*x ≤ normCost K*2^(2*m+1)*
      (√(primary P (i,k-i,t,j-t)*opposite P (i,k-i,t,j-t))/bayesRisk P.tab) := by
  have h := tilt_eq P i (k-i) t (j-t)
  rw [Nat.add_sub_of_le hi,Nat.add_assoc k,Nat.add_sub_of_le ht,hn] at h
  have hc : 0 ≤ normCost K := by unfold normCost; positivity
  have ha : 0 ≤ P.aff := by unfold Law.aff; positivity
  rw [← mul_div_assoc,le_div_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_right hcap hx,
    mul_le_mul_of_nonneg_left hm (mul_nonneg hc (pow_nonneg ha (2*m+1))),
    congrArg (fun u => normCost K*u) h]

theorem Window.single (W : Window P Q s q A R B D) (hn : k+j=2*m+1)
    (hw : |center q k j| ≤ s) (ht : t ∈ panel j s) :
    t ≤ j ∧ ∃ i ≤ k, D*mass q k j/(normCost K*factor B^2*√((2:ℝ)*m+2)) ≤
      (j.choose t:ℝ)*k.choose i*witness P Q (i,k-i,t,j-t) := by
  have he : (k:ℝ)+j=s^2 := by
    rw [← W.size]
    exact_mod_cast hn
  have ha := W.prob.2
  have hs : 2 ≤ s := by linarith [W.large]
  have hR := W.rat
  obtain ⟨hk,hj,hkj,hj'⟩ := good_counts W.high ha rfl W.large
    (by linarith [W.room,W.width]) he hw
  obtain ⟨ht0,ht1,ht2,ht3⟩ := panel_bounds hs ht
  have hl := W.wide
  have hub : 3*s ≤ B*((1-q)/2)*s := by nlinarith
  have hα : 0 < (1-q)/2 := by linarith
  have hα' : (1-q)/2 ≤ 1 := by linarith [W.high]
  obtain ⟨ht',_,hbt⟩ := local_choose W.large hα hα' W.width W.room hj ht0 (by linarith)
  obtain ⟨i,hi,h1,h2,h3⟩ := round_score k hR (show 0 ≤ 2*(t:ℝ)-j by linarith)
  obtain ⟨hi',hi4,hbi⟩ := local_choose W.large hα hα' W.width W.room hk hi
    (by nlinarith [mul_le_mul_of_nonneg_left ht3 hR.le,
      mul_le_mul_of_nonneg_right hl (show 0 ≤ s by linarith)])
  refine ⟨ht',i,hi',?_⟩
  have hr : t ≤ i := by omega
  have hr' : j-t ≤ k-i := by omega
  have ht4 : 0 < i ∧ 0 < k-i := by omega
  let r : Counts := (i,k-i,t,j-t)
  let L := √((2:ℝ)*m+2)
  let x := D*mass q k j
  have hx := mul_pos W.loss (mass_pos W.prob k j)
  have hn0 : 0 < normCost K := by unfold normCost; positivity
  have hL : 0 < L := by unfold L; positivity
  have hF : 0 < factor B := by unfold factor; positivity
  obtain ⟨hp,hq⟩ := W.signs hi' ht' h1 ht2 h2
  have hlow : L*x ≤ normCost K*2^(2*m+1)*witness P Q r := by
    rw [witness,if_pos ht4]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply le_min
    · exact (normalized_root P W.floorP W.capP hi' ht' hn hx.le (W.tiltP _ _ he hw)).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((margins P r hr hr').1 hp) W.floorP.le) (by positivity))
    · exact (normalized_root Q W.floorQ W.capQ hi' ht' hn hx.le (W.tiltQ _ _ he hw)).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((margins Q r hr hr').2 hq) W.floorQ.le) (by positivity))
  have hb (n a : ℕ) (h : n ≤ 2*m+1)
      (hu : (2:ℝ)^n ≤ factor B*√((n:ℝ)+1)*n.choose a) :
      (2:ℝ)^n ≤ factor B*L*n.choose a := by
    have hh : (n:ℝ) ≤ 2*(m:ℝ)+1 := by exact_mod_cast h
    refine hu.trans ?_
    unfold L
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (by linarith : (n:ℝ)+1 ≤ 2*m+2)) hF.le) (by positivity)
  have hh := mul_le_mul (hb k i (by omega) hbi) (hb j t (by omega) hbt)
    (by positivity) (by positivity)
  rw [← pow_add,hn] at hh
  have hw' : 0 ≤ witness P Q r := by
    unfold witness
    rw [if_pos ht4]
    exact le_max_left _ _
  have hfinal := hlow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh hn0.le) hw')
  change x/(normCost K*factor B^2*L) ≤ (j.choose t:ℝ)*k.choose i*witness P Q r
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hL
  linarith only [hfinal]

end
end RenewalQEC.Distance.Interval
