import RenewalQEC.GTiltEnclose

/-! # G.4–G.5. Exact lower and upper ratio tests on compatible pairs -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
noncomputable section
open Real Finset Cert
open scoped Classical

variable {P T : Data} {V W Q R m S : ℕ} {v w q r t : ℝ} {F G : ℕ → ℕ → ℕ}
variable (h : Ready P R) (g : Ready T R) (hp : Live P = true) (hg : Live T = true)
variable (hv : Valid v q (1/R)) (hw : Valid w q (1/R))
variable (hm : m ≤ 256) (hs : 10 < S) (hf : steps P m S F = true)
variable (hk : steps T (256-m) S G = true)

def row (P T : Data) (F G z : ℕ → ℕ → ℕ) (S l u B i k : ℕ) :=
  let a := Nat.mul (Nat.mul P.D T.D) (z i k)
  let b := Nat.mul B (act (adj P F) (adj T G) z i k)
  Nat.ble 1 (z i k) && Nat.ble (Nat.mul (Nat.mul l (Nat.pow S 2)) a) b &&
    Nat.ble b (Nat.mul (Nat.mul u (Nat.pow (Nat.sub S 10) 2)) a)

def check (P T : Data) (F G z : ℕ → ℕ → ℕ) (S l u B : ℕ) :=
  allBelow P.size (rect P T (row P T F G z S l u B))

variable {l u B : ℕ} {z : ℕ → ℕ → ℕ}

theorem check_pair (hv : check P T F G z S l u B = true)
    {p : Fin P.size × Fin T.size} (hp : p ∈ opp P T) :
    row P T F G z S l u B p.1 p.2 = true := by
  change T.bit p.2 = !(P.bit p.1) at hp
  unfold check at hv
  have hn := checked hv p.1.isLt
  unfold rect at hn
  cases hx : P.bit p.1 <;> rw [hx] at hn hp
  · simp only [cond_false] at hn
    have ht : T.even ≤ p.2.val := Nat.ble_eq.mp hp
    have hh := p.2.isLt
    unfold Data.size at hh
    have h1 := checked hn (show p.2.val - T.even < T.odd by omega)
    rwa [Nat.add_eq,Nat.add_sub_of_le ht] at h1
  simp only [cond_true] at hn
  have ht : ¬ T.even ≤ p.2.val := by
    intro he
    have hb : T.bit p.2 = true := Nat.ble_eq.mpr he
    rw [hb] at hp
    contradiction
  exact checked hn (lt_of_not_ge ht)


include h g hp hg hv hw hm hs hf hk

theorem raw (hB : 0 < B) (hc : check P T F G z S l u B = true) :
    Certificate.Raw (model h g hp hg hv hw) m ((l:ℝ)/B) ((u:ℝ)/B) := by
  have hz (i : opp P T) : 0 < input P T z i := by
    have he := check_pair hc i.property
    simp only [row,Bool.and_eq_true,Nat.ble_eq] at he
    exact Nat.cast_pos.mpr he.1.1
  refine ⟨input P T z,hz,fun i => ?_⟩
  have he := check_pair hc i.property
  simp only [row,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq,Nat.pow_eq,Nat.sub_eq] at he
  have ha := enclose h g hp hg hv hw hm hs hf hk z i
  have hd := h.hd
  have ht := g.hd
  have h1 : 0 < S := by omega
  have h2 : 0 < S-10 := by omega
  constructor
  · rw [le_div_iff₀ (hz i)]
    refine le_trans ?_ ha.1
    have hl : (l:ℝ)*(S:ℝ)^2 * (P.D * (T.D:ℝ) * z i.val.1 i.val.2) ≤
        (B:ℝ)*act (adj P F) (adj T G) z i.val.1 i.val.2 := by exact_mod_cast he.1.2
    unfold scaled input
    field_simp
    linarith only [hl]
  rw [div_le_iff₀ (hz i)]
  refine le_trans ha.2 ?_
  have hu : (B:ℝ)*act (adj P F) (adj T G) z i.val.1 i.val.2 ≤
      (u:ℝ)*(↑(S-10:ℕ):ℝ)^2 * (P.D * (T.D:ℝ) * z i.val.1 i.val.2) := by exact_mod_cast he.2
  unfold scaled input
  field_simp
  linarith only [hu]


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Tilt
