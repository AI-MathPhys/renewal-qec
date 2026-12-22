import RenewalQEC.IntervalUpper

/-! # Supplement G.2. Exponential decay at a fixed positive distance from the cutoff -/
namespace RenewalQEC.Distance.Interval
noncomputable section
open Real Filter
variable {K m : ℕ} {p v w a : ℝ}

theorem Model.inner_strict (G : Model K p) {u : ℝ} (hu : 0 ≤ u) (hv : u < v) :
    inner K p u < inner K p v := by
  have hp := G.hp
  have ht := G.quiet hu
  have he : quietMass K p u < quietMass K p v := by unfold quietMass; nlinarith
  have : 0 < quietMass K p u := by linarith
  unfold inner
  exact mul_lt_mul_of_pos_left (sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left he hp)) (by norm_num)

theorem Model.upper_slope (G : Model K p) (hw : w ∈ Set.Ico (cutoff K p) 1) :
    0 < slope K p w := by
  have hp := G.hp
  have hw0 := G.critical.1.trans_le hw.1
  have ht := sub_pos.mpr hw.2
  have ha := lt_trans (by positivity : 0 < 2*p) (G.quiet hw0.le)
  have hc := hw.1
  have hc' : quietMass K p (cutoff K p) ≤ quietMass K p w := by unfold quietMass; nlinarith
  have hd : p*(1-w) < √(quietMass K p w)*√(p*w) := by
    refine lt_of_le_of_lt (by gcongr : p*(1-w) ≤ p*(1-cutoff K p)) ?_
    exact G.at_root.2.trans_le (by gcongr)
  unfold slope
  apply mul_pos hp
  apply add_pos <;> apply sub_pos.mpr <;> rw [div_lt_div_iff₀ (by positivity) (by positivity),
    mul_self_sqrt (by positivity)] <;> first | exact hd | rw [mul_comm (√_)]; exact hd

theorem Model.tilt_below (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hw : w ∈ Set.Ico (cutoff K p) 1) (hv : v ∈ Set.Ico w 1) :
    let P := G.law hd (show v ∈ Set.Ioo (0:ℝ) 1 from
      ⟨(G.critical.1.trans_le hw.1).trans_le hv.1,hv.2⟩)
    let Q := G.law hd (show w ∈ Set.Ioo (0:ℝ) 1 from ⟨G.critical.1.trans_le hw.1,hw.2⟩)
    P.tiltSum Q ≤ inner K p (cutoff K p) := by
  have hw' : w ∈ Set.Ioo (0:ℝ) 1 := ⟨G.critical.1.trans_le hw.1,hw.2⟩
  have hv' : v ∈ Set.Ioo (0:ℝ) 1 := ⟨hw'.1.trans_le hv.1,hv.2⟩
  let Q := G.law hd hw'
  let W := G.law hd G.critical
  have he : Q.aff ≤ Q.tiltSum W := by
    rw [← sub_nonneg,Q.single_gap W]
    exact add_nonneg (gap_nn Q.posA.le Q.hb.le W.posA W.hb) (gap_nn Q.hc.le Q.hb.le W.hc W.hb)
  refine le_trans ((le_add_of_nonneg_right
    (mul_nonneg (G.upper_slope hw).le (sub_nonneg.mpr hv.1))).trans_eq (G.linear hd hv' hw')) ?_
  exact he.trans ((le_add_of_nonneg_right (mul_nonneg G.slope_pos.le (sub_nonneg.mpr hw.1))).trans_eq
    ((G.linear hd hw' G.critical).trans G.at_root.1))

theorem Model.separated_bound (G : Model K p) (hd : (K:ℝ)+1 < 2^(2*m+1))
    (hw : w ∈ Set.Ico (cutoff K p) 1) (ha : a ∈ Set.Ioo (cutoff K p) 1)
    (hv : v ∈ Set.Ico a 1) (hwv : w ≤ v) {ε : ℝ} (he : 0 < ε) :
    let I := inner K p (cutoff K p)
    excess p (design K m p w) v ≤ ε + (1+1/ε)*(8*I/p)*
      √((m:ℝ)+1)*(I / inner K p a)^(2*m) := by
  have hw' : w ∈ Set.Ioo (0:ℝ) 1 := ⟨G.critical.1.trans_le hw.1,hw.2⟩
  have hv' : v ∈ Set.Ioo (0:ℝ) 1 := ⟨hw'.1.trans_le hwv,hv.2⟩
  let P := G.law hd hv'
  let Q := G.law hd hw'
  let I := inner K p (cutoff K p)
  let J := inner K p a
  let R := bayesRisk P.tab
  have hp := G.hp
  have ha0 := G.critical.1.trans ha.1
  have hqa := lt_trans (by positivity : 0 < 2*p) (G.quiet ha0.le)
  have hj : 0 < J := by unfold J inner; positivity
  have hi : 0 ≤ I := by unfold I inner; positivity
  have hpos : 0 < R := G.pos ⟨hv'.1.le,hv'.2⟩ m
  have hq : quietMass K p a ≤ P.a := by
    change quietMass K p a ≤ quietMass K p v
    unfold quietMass
    nlinarith [hv.1]
  have hf : p*J^(2*m) ≤ 2*√((m:ℝ)+1)*R :=
    (oracle_scale hp hqa m).trans
      (mul_le_mul_of_nonneg_left (P.floor hqa hq) (by positivity))
  have hm : P.tiltSum Q ≤ I := G.tilt_below hd hw ⟨hwv,hv.2⟩
  have hm0 : 0 ≤ P.tiltSum Q := by
    have h1 := P.posA
    have h2 := P.hc
    have h3 := P.hb
    unfold Law.tiltSum
    positivity
  have hh : 4*((P.tiltSum Q)^(2*m+1)-P.aff^(2*m+1)) ≤ 4*I^(2*m+1) :=
    mul_le_mul_of_nonneg_left ((sub_le_self _ (pow_nonneg (by unfold Law.aff; positivity) _)).trans
      (pow_le_pow_left₀ hm0 hm _)) (by norm_num)
  change (risk P.tab (deterministicDecoder Q.opt) - R)/R ≤
    ε + (1+1/ε)*(8*I/p)*√((m:ℝ)+1)*(I/J)^(2*m)
  rw [div_le_iff₀ hpos,add_mul]
  refine (P.relative_transfer Q he).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+1/ε)).trans ?_
  rw [div_pow,pow_succ]
  calc
    _ = (1+1/ε)*(4*I*I^(2*m)/(p*J^(2*m)))*(p*J^(2*m)) := by field_simp
    _ ≤ (1+1/ε)*(4*I*I^(2*m)/(p*J^(2*m)))*(2*√((m:ℝ)+1)*R) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

/-- For every fixed lower bound a above the cutoff and every design in
[cutoff,a], a common geometric majorant works on the half-open interval. -/
theorem Model.geometric (G : Model K p) (ha : a ∈ Set.Ioo (cutoff K p) 1) :
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ w ∈ Set.Icc (cutoff K p) a, ∀ v ∈ Set.Ico a 1,
        excess p (design K m p w) v ≤ C*ρ^m := by
  let I := inner K p (cutoff K p)
  let J := inner K p a
  let r := I/J
  have hp := G.hp
  have hi : 0 < I := by
    have := lt_trans (by positivity : 0 < 2*p) (G.quiet G.critical.1.le)
    unfold I inner
    positivity
  have hij : I < J := G.inner_strict G.critical.1.le ha.1
  have hj := hi.trans hij
  have hr : 0 < r := div_pos hi hj
  have h1 : r < 1 := (div_lt_one hj).mpr hij
  let ρ := √r
  have hρ : 0 < ρ := sqrt_pos.mpr hr
  have hρ1 : ρ < 1 := by simpa using sqrt_lt_sqrt hr.le h1
  have he : ρ^2 = r := sq_sqrt hr.le
  let c := 8*I/p
  have hc : 0 < c := by unfold c; positivity
  refine ⟨ρ,⟨hρ,hρ1⟩,1+2*c,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)*r^n) atTop (nhds 0) := by
    simpa only [add_mul,pow_one,one_mul,zero_add] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.le h1).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h1)
  filter_upwards [distance_grows K,ht.eventually_lt_const zero_lt_one] with m hd hm w hw v hv
  let e := ρ^m
  have h0 : 0 < e := pow_pos hρ _
  have hu : e ≤ 1 := pow_le_one₀ hρ.le hρ1.le
  have hs : √((m:ℝ)+1)*e^2 ≤ 1 := by
    have he' : e^2 = r^m := by unfold e; rw [← pow_mul,Nat.mul_comm,pow_mul,he]
    rw [he']
    have hh : √((m:ℝ)+1) ≤ (m:ℝ)+1 := by
      rw [sqrt_le_iff]
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact (mul_le_mul_of_nonneg_right hh (pow_nonneg hr.le _)).trans hm.le
  have hh : r^(2*m) = (e^2)^2 := by
    have he' : e^2 = r^m := by unfold e; rw [← pow_mul,Nat.mul_comm,pow_mul,he]
    rw [he',Nat.mul_comm,pow_mul]
  refine (G.separated_bound hd ⟨hw.1,hw.2.trans_lt ha.2⟩ ha hv (hw.2.trans hv.1) h0).trans ?_
  change e+(1+1/e)*c*√((m:ℝ)+1)*r^(2*m) ≤ (1+2*c)*e
  rw [hh]
  have haux : (1+1/e)*e ≤ 2 := by rw [add_mul,one_mul,one_div,inv_mul_cancel₀ h0.ne']; linarith
  calc
    _ = e+((1+1/e)*e)*c*e*(√((m:ℝ)+1)*e^2) := by ring
    _ ≤ e+2*c*e*1 := by gcongr
    _ = _ := by ring

end
end RenewalQEC.Distance.Interval
