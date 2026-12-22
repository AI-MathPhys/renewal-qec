import RenewalQEC.GCertificate

/-! # G.3. Lower scores on the full fault alphabet of a calibration record -/
namespace RenewalQEC.Distance.OneRecord
noncomputable section
open Real Finset SuppG TwoRecords

open scoped Classical in
def flags (a b c : ℝ) (z : Site 2) :=
  if z.2 then (if z.1 = flat 2 false ∨ z.1 = flat 2 true then b else 0)
  else if z.1 = flat 2 false then a else if z.1 = flat 2 true then c else 0

def low := flags (-0.000956) 0.030351 (-0.676342)
def high := flags 0.001347 (-0.04455) 0.527631

theorem flag_mean (a b c : ℝ) :
    ∑ z, law 0.059 z * flags a b c z = 0.91177*a+2*0.02823*b+0.00177*c := by
  classical
  let f (i : Mask 2) := law 0.059 (i,true)*flags a b c (i,true)+
    law 0.059 (i,false)*flags a b c (i,false)
  have hh (i) : f i =
      (if i = flat 2 false then 0.02823*b+0.91177*a else 0)+
      (if i = flat 2 true then 0.02823*b+0.00177*c else 0) := by
    by_cases h : i = flat 2 false
    · subst i; norm_num [f,flags,law,source,renewal,site,single,(flat_ne (by decide : 0 < 2)).symm]
    by_cases h' : i = flat 2 true
    · subst i; norm_num [f,flags,law,source,renewal,site,single,flat_ne (by decide : 0 < 2)]
    simp [f,flags,h,h']
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change ∑ i, f i = _
  rw [sum_congr rfl (fun i _ => hh i),sum_add_distrib]
  simp
  ring

theorem low_mean : -0.00036 ≤ ∑ z, law 0.059 z * low z := by
  rw [low,flag_mean]; norm_num

theorem high_mean : -0.00036 ≤ ∑ z, law 0.059 z * high z := by
  rw [high,flag_mean]; norm_num

theorem flag_bound {a b c v : ℝ}
    (ha : 0.91177*exp a ≤ 0.91+0.03*v) (hb : 0.02823*exp b ≤ 0.03*(1-v))
    (hc : 0.00177*exp c ≤ 0.03*v) (z) :
    law 0.059 z * exp (flags a b c z) ≤ law v z := by
  classical
  rcases z with ⟨u,_|_⟩
  · simp only [law,source,renewal,site,flags,Bool.false_eq_true,if_false]
    split_ifs <;> norm_num <;> linarith
  · simp only [law,source,renewal,site,flags,single,if_true]
    split_ifs <;> norm_num
    linarith

set_option maxHeartbeats 900000 in
theorem low_bound (z) : law 0.059 z * exp (low z) ≤ law 0.03 z := by
  apply flag_bound <;> apply check_exp <;> norm_num [poly,sum_range_succ,Nat.factorial]

set_option maxHeartbeats 900000 in
theorem high_bound (z) : law 0.059 z * exp (high z) ≤ law 0.10 z := by
  apply flag_bound <;> apply check_exp <;> norm_num [poly,sum_range_succ,Nat.factorial]

end
end RenewalQEC.Distance.OneRecord
