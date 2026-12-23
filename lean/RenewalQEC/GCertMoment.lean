import RenewalQEC.GCertData

/-! # G.4–G.5. Integer moments for both terminal channels -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
noncomputable section
open Real Finset Lattice
open scoped Classical

def num (P : Data) (V Q R i s : ℕ) (j : Fin 3) :=
  let X := fun k : Fin 3 => Nat.pow (P.x i k) 4
  if R = 0 then Integer.perfect V Q X (sym s) j else Integer.update V R Q X (sym s) j

def base (Q R : ℕ) := 100000 * (if R = 0 then 1 else R) * Q^2

def mom (P : Data) (i s j k : ℕ) :=
  sum4 fun l => Nat.mul (P.wt i s l) (Nat.pow (P.x (P.dst i s l) j) k)

def lowerOK (P : Data) (V Q R i s : ℕ) (j : Fin 3) :=
  Nat.ble (base Q R * sum4 (P.wt i s) * mom P i s j 4)
    (num P V Q R i s j * P.D^2)

def upperOK (P : Data) (V Q R i s : ℕ) (j : Fin 3) :=
  Nat.ble (num P V Q R i s j * P.D^2) (base Q R * (mom P i s j 2)^2)

def allMom (P : Data) (V Q R : ℕ) (u : Bool) :=
  allBelow P.size fun i => allBelow 8 fun s =>
    let f := if u then upperOK P V Q R i s else lowerOK P V Q R i s
    f 0 && f 1 && f 2

variable {P T : Data} {V W Q R : ℕ} {u : Bool} (h : Ready P R)
variable {i : Fin P.size} {s : Symbol} {j : Fin 3}

theorem moment (hm : allMom P V Q R u = true) (i : Fin P.size) (s : Symbol) (j : Fin 3) :
    (if u then upperOK P V Q R i (code s) else lowerOK P V Q R i (code s)) j = true := by
  unfold allMom at hm
  have h1 := checked hm i.isLt
  have h2 := checked h1 (code_lt s)
  simp only [Bool.and_eq_true] at h2
  fin_cases j
  · exact h2.1.1
  · exact h2.1.2
  exact h2.2

theorem beta (hQ : 0 < Q) (R : ℕ) : 0 < (base Q R : ℝ) := by
  unfold base
  split
  · positivity
  rename_i hh
  have : 0 < R := Nat.pos_of_ne_zero hh
  positivity

theorem update (hV : V ≤ 1000) (hQ : 0 < Q) (i : Fin P.size) (s : Symbol) (j : Fin 3) :
    forward (V/1000) (1/Q) (1/R) s ((table h).x i) (masks j) =
      num P V Q R i (code s) j / ((base Q R : ℝ) * (P.n:ℝ)^4) := by
  have hh := Check.phys (point h i)
  have hz := vector_off (point h i)
  simp only [num,sym_code,base,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,table]
  split
  · subst R
    simpa only [Integer.den,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,div_zero,
      Nat.cast_one] using Integer.exact_update hV hQ _ _ hh hz s j
  rename_i hr
  simpa only [Integer.den,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    Integer.update_eq hV (Nat.pos_of_ne_zero hr) hQ _ _ hh hz s j

theorem prob_sum (i : Fin P.size) (s : Symbol) :
    ∑ l, (table h).prob i s l = (sum4 (P.wt i (code s)):ℝ) / P.D := by
  simp only [sum_four,table,Nat.cast_sum,sum_div]

theorem avg_eq (i : Fin P.size) (s : Symbol) (j : Fin 3) :
    avg ((table h).prob i s) (fun l => (table h).x ((table h).next i s l)) (masks j) =
      (mom P i (code s) j 4:ℝ) / (P.D*(P.n:ℝ)^4) := by
  simp only [avg,table,vector_at,point,level,mom,sum_four,Nat.mul_eq,Nat.pow_eq,
    Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,sum_div,div_mul_div_comm]

theorem root_eq (i : Fin P.size) (s : Symbol) (j : Fin 3) :
    rootAvg ((table h).prob i s) (fun l => (table h).x ((table h).next i s l)) (masks j) =
      (mom P i (code s) j 2:ℝ) / (P.D*(P.n:ℝ)^2) := by
  have he (a n : ℕ) : √((a:ℝ)^4 / (n:ℝ)^4) = (a:ℝ)^2 / (n:ℝ)^2 := by
    rw [show 4 = 2*2 by decide,pow_mul,pow_mul,← div_pow,sqrt_sq (by positivity)]
  simp only [rootAvg,table,vector_at,point,level,he,mom,sum_four,Nat.mul_eq,Nat.pow_eq,
    Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,sum_div,div_mul_div_comm]


end
end RenewalQEC.Distance.Surface.Line.Grid.Factor.Cert
