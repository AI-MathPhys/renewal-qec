import RenewalQEC.GCertBounds

/-! # G.4–G.5. Soundness of the finite half-tilt certificate -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
noncomputable section
open Real Finset Lattice
open scoped Classical

variable {P T : Data} {V W Q R : ℕ} {u : Bool} (h : Ready P R)
variable {i : Fin P.size} {s : Symbol} {j : Fin 3}
variable {C A B : ℕ} {z : ℕ → ℕ → ℕ} (g : Ready T R)
variable (hv : Valid (V/1000) (1/Q) (1/R)) (hw : Valid (W/1000) (1/Q) (1/R))
include h g hv hw

theorem lower (hV : V ≤ 1000) (hW : W ≤ 1000) (hQ : 0 < Q)
    (hm : allMom P V Q R false = true) (hn : allMom T W Q R false = true)
    (hC : 0 < C) (hB : 0 < B) (he : verify P T z C A B false = true) :
    (A:ℝ)/B ≤ L (V/1000) (W/1000) (1/Q) (1/R) (1/2) := by
  refine lower_rate (covers h hv) (covers g hw) hv hw (minor h hV hQ hm)
    (minor g hW hQ hn) (by positivity) (z := vec P T z C) ?_ ?_ ?_
  · intro i hi
    exact (div_le_one (by positivity : 0 < (C:ℝ))).mpr (by exact_mod_cast (subrow he hi).1.2)
  · obtain ⟨i,hi,_⟩ := includes (covers h hv) (covers g hw) false
    have hh : 0 < z i.1 i.2 := (subrow he hi).1.1
    exact ⟨i,hi,div_pos (by exact_mod_cast hh) (by positivity)⟩
  intro i hi
  have hh : (A:ℝ)*P.D*T.D*z i.1 i.2 ≤ (B:ℝ)*act P T z i.1 i.2 := by
    exact_mod_cast (subrow he hi).2
  have hd := h.hd
  have ht := g.hd
  rw [pair_eq h g,vec]
  field_simp
  linarith only [hh]

theorem upper (hV : V ≤ 1000) (hW : W ≤ 1000) (hQ : 0 < Q)
    (hm : allMom P V Q R true = true) (hn : allMom T W Q R true = true)
    (hB : 0 < B) (he : verify P T z C A B true = true) :
    L (V/1000) (W/1000) (1/Q) (1/R) (1/2) ≤ (A:ℝ)/B := by
  refine upper_rate (covers h hv) (covers g hw) hv hw (major h hV hQ hm)
    (major g hW hQ hn) (by positivity) (z := vec P T z 1) ?_ ?_
  · intro i hi
    rw [vec,Nat.cast_one,div_one]
    exact_mod_cast (superrow he hi).1
  intro i hi
  have hh : (B:ℝ)*act P T z i.1 i.2 ≤ (A:ℝ)*P.D*T.D*z i.1 i.2 := by
    exact_mod_cast (superrow he hi).2
  have hd := h.hd
  have ht := g.hd
  rw [pair_eq h g,vec]
  simp only [Nat.cast_one,div_one,mul_one]
  field_simp
  linarith only [hh]


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
