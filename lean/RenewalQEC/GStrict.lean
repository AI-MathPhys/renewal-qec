import RenewalQEC.GTriple

/-! # G.1. Strict separation of the cross and single-law tilts at equality -/
namespace RenewalQEC.Distance
noncomputable section
open Real Finset SuppG Surface
variable {K m : ℕ} {p h t : ℝ}

namespace Law
variable {P Q : Law K m p}

def rival (P : Law K m p) (s : Bool) := P.scaled ∘ toggle s

theorem rival_pos (P : Law K m p) (s) (i) : 0 < P.rival s i := P.scaled_pos _

theorem half_sum (P : Law K m p) (s : Bool) :
    ∑ i, mix P.scaled (P.rival s) (1/2) i = P.aff/P.base := by
  have h : (∑ i, √(P.atoms i * P.alt s i)) = P.aff := by
    have hh := P.sym_norm s
    unfold sym at hh
    rw [← sum_div] at hh
    exact (div_eq_one_iff_eq P.aff_pos.ne').mp hh
  rw [← h,sum_div]
  refine sum_congr rfl fun i _ => ?_
  change (P.atoms i/P.base)^(1/2:ℝ)*(P.alt s i/P.base)^(1-1/2:ℝ) = _
  rw [show (1:ℝ)-1/2=1/2 by norm_num,← sqrt_eq_rpow,← sqrt_eq_rpow,
    ← sqrt_mul (show 0 ≤ P.atoms i/P.base from (P.scaled_pos i).le),div_mul_div_comm,
    sqrt_div (show 0 ≤ P.atoms i * P.alt s i from mul_nonneg (P.entry_pos _).le (P.entry_pos _).le),sqrt_mul_self P.base_pos.le]

theorem scaled_inj (u : P.Physical h) (v : Q.Physical h) (he : P.scaled = Q.scaled) :
    P.c = Q.c := by
  have hb : P.b/P.base = Q.b/Q.base := congrFun he (true,false)
  have hc : P.c/P.base = Q.c/Q.base := congrFun he (true,true)
  have hs := congrArg₂ (· + ·) hb hc
  dsimp only at hs
  rw [← add_div,← add_div,u.bc,v.bc] at hs
  have hh := mul_left_cancel₀ P.hp.ne' ((div_eq_div_iff P.base_pos.ne' Q.base_pos.ne').mp hs)
  rw [hh] at hc
  exact mul_right_cancel₀ P.base_pos.ne' ((div_eq_div_iff P.base_pos.ne' P.base_pos.ne').mp hc)

theorem high_b (u : P.Physical h) (he : P.aff = P.base) : P.c < P.b := by
  have hp := P.hp
  have ha := P.posA
  have hb := P.hb
  have hc := P.hc
  have hr : 4*√P.c ≤ √P.a := by
    rw [le_sqrt (by positivity) ha.le,mul_pow,sq_sqrt hc.le]
    linarith [P.hc',u.largeA]
  have hl : 2*√(p*P.a) ≤ P.aff := he.symm ▸ (show 2*√(p*P.a) ≤ P.base from le_max_left _ _)
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2*√(p*P.a)) hl 2
  unfold aff at h1
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hb.le] at h1
  have h2 : (√P.a+√P.c)^2 ≤ 25/16*P.a := by
    have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ √P.a+√P.c)
      (show √P.a+√P.c ≤ 5/4*√P.a by linarith) 2
    rw [mul_pow,sq_sqrt ha.le] at h3
    linarith
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_left h2 hb.le,
    mul_le_mul_of_nonneg_right (show 2*P.b ≤ p by linarith [u.bc]) ha.le,
    mul_pos ha hp]

theorem distinct_tilts (u : P.Physical h) (v : Q.Physical h) (hne : P.c ≠ Q.c)
    (he : P.aff = P.base) (ht : t ∈ Set.Ioo (0:ℝ) 1) (s : Bool) :
    mix P.scaled (Q.rival true) t ≠ mix P.scaled (P.rival s) (1/2) := by
  intro hh
  have h0 := congrFun hh (false,false)
  have h1 := congrFun hh (true,false)
  have h2 := congrFun hh (true,true)
  cases s
  · have hu : P.scaled (true,true) < P.scaled (true,false) :=
      (div_lt_div_iff_of_pos_right P.base_pos).mpr (high_b u he)
    have hw : Q.rival true (true,true) < Q.rival true (true,false) :=
      (div_lt_div_iff_of_pos_right Q.base_pos).mpr (show Q.b < Q.a by linarith [Q.ha,Q.hb',Q.hp])
    have hx := mul_lt_mul_of_pos_right (rpow_lt_rpow (P.scaled_pos _).le hu ht.1)
      (rpow_pos_of_pos (Q.rival_pos true (true,true)) (1-t))
    have hy := mul_lt_mul_of_pos_left (rpow_lt_rpow (Q.rival_pos true _).le hw (sub_pos.mpr ht.2))
      (rpow_pos_of_pos (P.scaled_pos (true,false)) t)
    have hlt : mix P.scaled (Q.rival true) t (true,true) <
        mix P.scaled (Q.rival true) t (true,false) := hx.trans hy
    rw [h1,h2] at hlt
    change weight (1/2) (P.c/P.base) (P.b/P.base) <
      weight (1/2) (P.b/P.base) (P.c/P.base) at hlt
    simp only [weight,show (1:ℝ)-1/2=1/2 by norm_num] at hlt
    exact (lt_irrefl _) ((mul_comm _ _).le.trans_lt hlt)
  · have hd : P.a/P.base ≠ P.c/P.base := ne_of_gt
      ((div_lt_div_iff_of_pos_right P.base_pos).mpr (by linarith [P.hp,P.ha,P.hc']))
    have ha : 0 < P.a/P.base := P.scaled_pos (false,false)
    have hc : 0 < P.c/P.base := P.scaled_pos (true,true)
    have hb : 0 < P.b/P.base := P.scaled_pos (true,false)
    have hq : 0 < Q.b/Q.base := Q.scaled_pos (true,false)
    change (P.a/P.base)^t*(Q.b/Q.base)^(1-t) =
      (P.a/P.base)^(1/2:ℝ)*(P.b/P.base)^(1-1/2:ℝ) at h0
    change (P.c/P.base)^t*(Q.b/Q.base)^(1-t) =
      (P.c/P.base)^(1/2:ℝ)*(P.b/P.base)^(1-1/2:ℝ) at h2
    have hr := congrArg₂ (· / ·) h0 h2
    dsimp only at hr
    rw [mul_div_mul_right _ _ (rpow_pos_of_pos hq _).ne',
      mul_div_mul_right _ _ (rpow_pos_of_pos hb _).ne',
      ← div_rpow ha.le hc.le,← div_rpow ha.le hc.le] at hr
    have ht' := (rpow_right_inj (div_pos ha hc)
      (fun h => hd ((div_eq_one_iff_eq hc.ne').mp h))).mp hr
    rw [ht'] at hh
    apply hne
    apply scaled_inj u v
    funext i
    have h3 := congrFun hh (toggle true i)
    simp only [mix,weight,rival,Function.comp_apply,twice] at h3
    exact ((rpow_left_inj (Q.scaled_pos _).le (P.scaled_pos _).le (by norm_num :
      (1:ℝ)-1/2 ≠ 0)).mp (mul_left_cancel₀ (rpow_pos_of_pos (P.scaled_pos _) _).ne' h3)).symm

end Law
end
end RenewalQEC.Distance
