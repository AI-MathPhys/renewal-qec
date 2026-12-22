import RenewalQEC.GTwo

/-! # G.1–G.2. Uniform physical constants on compact recurrence sets -/
namespace RenewalQEC.Distance
noncomputable section
open Real Finset Interval
variable {K m : ℕ} {p e v w : ℝ}

structure Box (e : ℝ) (P : Law K m p) : Prop where
  eps : 0 < e
  unit : e ≤ 1
  low : ∀ z, e ≤ P.atoms z
  high : ∀ z, P.atoms z ≤ 1
  room : 16*p ≤ P.a

theorem Interval.Model.compact_box (G : Model K p) {J : Set ℝ} (hc : IsCompact J)
    (hj : J ⊆ Set.Ioo (0:ℝ) 1) (hne : J.Nonempty) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ ⦃m : ℕ⦄ (hd : (K:ℝ)+1 < 2^(2*m+1)),
      ∀ v, ∀ hv : v ∈ J, Box e (G.law hd (hj hv)) := by
  obtain ⟨a,ha,hl⟩ := hc.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨b,hb,hu⟩ := hc.exists_isMaxOn hne continuous_id.continuousOn
  have hp := G.hp
  have he : 0 < p*a := mul_pos hp (hj ha).1
  have he' : 0 < p*(1-b) := mul_pos hp (sub_pos.mpr (hj hb).2)
  let e := min 1 (min (p*a) (p*(1-b)))
  have h0 : 0 < e := lt_min one_pos (lt_min he he')
  have h1 : e ≤ 1 := min_le_left _ _
  refine ⟨e,h0,h1,?_⟩
  intro m hd v hv
  have h2 : e ≤ p*v := (min_le_of_right_le (min_le_left _ _)).trans
    (mul_le_mul_of_nonneg_left (show a ≤ v from hl hv) hp.le)
  have h3 : e ≤ p*(1-v) := (min_le_of_right_le (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (show v ≤ b from hu hv) 1) hp.le)
  have hl' := (hj hv).1
  have hu' := (hj hv).2
  have hk : 0 ≤ (K:ℝ)*p := by positivity
  have ht : 16*p ≤ quietMass K p v := by unfold quietMass; nlinarith [G.room]
  have h4 : e ≤ quietMass K p v := by nlinarith
  have h5 : quietMass K p v ≤ 1 := by unfold quietMass; nlinarith
  have h6 : p*(1-v) ≤ 1 := by nlinarith [G.room]
  have h7 : p*v ≤ 1 := by nlinarith [G.room]
  refine ⟨h0,h1,?_,?_,ht⟩
  · rintro ⟨_|_,_|_⟩ <;> first | exact h2 | exact h3 | exact h4
  · rintro ⟨_|_,_|_⟩ <;> first | exact h5 | exact h6 | exact h7

namespace Box
variable {P Q : Law K m p}

theorem bounds (h : Box e P) :
    (e ≤ P.a ∧ P.a ≤ 1) ∧ (e ≤ P.b ∧ P.b ≤ 1) ∧ (e ≤ P.c ∧ P.c ≤ 1) :=
  ⟨⟨h.low (false,false),h.high (false,false)⟩,⟨h.low (true,false),h.high (true,false)⟩,
    h.low (true,true),h.high (true,true)⟩

theorem sep (h : Box e P) : 2*√P.c ≤ √P.a := by
  rw [le_sqrt (by positivity) P.posA.le,mul_pow,sq_sqrt P.hc.le]
  linarith [P.hc',P.hp,h.room]

theorem atom_lb {x y z : ℝ} (he : 0 < e) (h1 : e ≤ x) (h2 : e ≤ y)
    (h3 : 0 < z) (hy : y ≤ 1) (hz : z ≤ 1) : e^2 ≤ x*(√y/√z) := by
  have h4 : e ≤ √y := h2.trans ((le_sqrt (he.le.trans h2) (he.le.trans h2)).mpr
    (by nlinarith))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h5 : √z ≤ 1 := sqrt_le_one.mpr hz
  nlinarith [mul_le_mul h1 h4 he.le (he.le.trans h1),mul_le_mul_of_nonneg_left h5 (sq_nonneg e)]

theorem reserve (h : Box e P) (k : Box e Q) :
    e^2 ≤ P.a*(√Q.b/√Q.a) ∧ e^2 ≤ P.c*(√Q.b/√Q.c) :=
  ⟨atom_lb h.eps h.bounds.1.1 k.bounds.2.1.1 Q.posA k.bounds.2.1.2 k.bounds.1.2,
   atom_lb h.eps h.bounds.2.2.1 k.bounds.2.1.1 Q.hc k.bounds.2.1.2 k.bounds.2.2.2⟩

theorem aff_lo (h : Box e P) : e ≤ P.aff := by
  have he := h.eps
  have hb := sqrt_le_sqrt h.bounds.2.1.1
  have ha := sqrt_le_sqrt h.bounds.1.1
  have hr := mul_le_mul hb ha (sqrt_nonneg _) (sqrt_nonneg _)
  rw [mul_self_sqrt he.le] at hr
  unfold Law.aff
  nlinarith [mul_nonneg (sqrt_nonneg P.b) (sqrt_nonneg P.c)]

theorem aff_hi (h : Box e P) : P.aff ≤ 4 := by
  unfold Law.aff
  have h1 := sqrt_le_one.mpr h.bounds.1.2
  have h2 := sqrt_le_one.mpr h.bounds.2.1.2
  have h3 := sqrt_le_one.mpr h.bounds.2.2.2
  nlinarith [mul_le_mul h2 (add_le_add h1 h3) (by positivity) zero_le_one]

def width (e : ℝ) := 1-log e
def floorConst (e : ℝ) := e/4*(log 2)^2/(12*width e^2*exp (width e))

theorem floor_pos (he : 0 < e) (he' : e ≤ 1) : 0 < floorConst e := by
  have hh : 0 < width e := by unfold width; linarith [log_nonpos he.le he']
  have hl : 0 < log 2 := log_pos (by norm_num)
  unfold floorConst
  positivity

theorem floor (h : Box e P) :
    floorConst e*P.aff^(2*m+1) ≤ 2*√((2:ℝ)*m+2)*bayesRisk P.tab := by
  have he := h.eps
  have hw : 0 < width e := by unfold width; linarith [log_nonpos he.le h.unit]
  have h0 (z : Boundary) : log e ≤ log (P.atoms z) ∧ log (P.atoms z) ≤ 0 :=
    ⟨log_le_log he (h.low z),log_nonpos (he.le.trans (h.low z)) (h.high z)⟩
  have hc (z : Boundary) : |P.contrast true z| ≤ width e := by
    unfold Law.contrast Law.alt width
    rw [Function.comp_apply,abs_le]
    constructor <;> linarith [h0 z,h0 (toggle true z)]
  have hs : e/4 ≤ P.sym true (false,false) := by
    have hl : e ≤ √(P.a*P.b) := (le_sqrt he.le (mul_nonneg P.posA.le P.hb.le)).mpr
      (by rw [sq]; exact mul_le_mul h.bounds.1.1 h.bounds.2.1.1 he.le P.posA.le)
    change e/4 ≤ √(P.a*P.b)/P.aff
    exact div_le_div₀ (sqrt_nonneg _) hl P.aff_pos h.aff_hi
  have ht : log 2 ≤ P.contrast true (false,false) := by
    change log 2 ≤ log P.a - log P.b
    rw [le_sub_iff_add_le,← log_mul (by norm_num) P.hb.ne']
    exact log_le_log (mul_pos (by norm_num) P.hb) (by linarith [P.hb',P.ha])
  have hv : e/4*(log 2)^2 ≤ P.varScore true := by
    refine le_trans (mul_le_mul hs (pow_le_pow_left₀ (log_nonneg (by norm_num)) ht 2)
      (sq_nonneg _) (P.sym_pos _ _).le) ?_
    exact single_le_sum (f := fun i => P.sym true i*(P.contrast true i)^2)
      (fun i _ => mul_nonneg (P.sym_pos _ i).le (sq_nonneg _)) (mem_univ _)
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv (by positivity :
    0 ≤ 12*width e^2*exp (width e))) (pow_nonneg P.aff_pos.le _)).trans (P.endpoint_floor hw hc)

end Box
end
end RenewalQEC.Distance
