import RenewalQEC.MethodsCells

/-! # B.2. Moments with ideal measurement boundaries

The first change has one noisy reading. The middle change has two.
Consequently the first two left means and three overlapping moments
already have full rank at both calibration points.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


def noise (t : Fin 3) (e : Bits) :=
  paritySign (padBoundary (T := 3) e t.castSucc ^^ padBoundary (T := 3) e t.succ)

def atten (t : Fin 3) (q : ℝ) := if t = 1 then (1-2*q)^2 else 1-2*q

theorem attenuation (q : ℝ) (t : Fin 3) :
    ∑ e, flips q e * noise t e = atten t q := by
  change (∑ e : Bits, (∏ i : Fin 2, if e i then q else 1-q) * noise t e) = _
  have he : ∀ e : Bits, noise t e =
      if t = 0 then paritySign (e 0) else
      if t = 1 then paritySign (e 0 ^^ e 1) else paritySign (e 1) := by
    intro e
    have h₀ : padBoundary (T:=3) e 0 = false := rfl
    have h₁ : padBoundary (T:=3) e 1 = e 0 := rfl
    have h₂ : padBoundary (T:=3) e 2 = e 1 := rfl
    have h₃ : padBoundary (T:=3) e 3 = false := rfl
    fin_cases t <;> simp [noise,h₀,h₁,h₂,h₃]
  have hs (f : Bits → ℝ) : ∑ e, f e = ∑ a : Bool, ∑ b : Bool, f ![a,b] := by
    let E : (Bool × Bool) ≃ Bits :=
      ⟨fun x => ![x.1,x.2],fun e => (e 0,e 1),fun _ => rfl,
        fun e => by funext i; fin_cases i <;> rfl⟩
    rw [← E.sum_comp f,Fintype.sum_prod_type]
    rfl
  rw [hs]
  simp_rw [he]
  fin_cases t <;> norm_num [Fin.prod_univ_two,Fintype.sum_bool,paritySign,atten,Fin.ext_iff] <;> ring

def left (t : Fin 3) (y : Record) := paritySign (y t 0)
def cross (t : Fin 3) (y : Record) := left 0 y * paritySign (y t 1)
def moment (x : Param) (f : Record → ℝ) := ∑ y, cells x y * f y

theorem left_value (x : Param) (t : Fin 3) :
    moment x (left t) = (1-2*x 0)^2 * atten t (x 3) := by
  have h := factor x (left t) (fun Z => idealCheckSignL Z t) (noise t) (fun _ => 1)
    (by intro Z l r; simp [report,left,idealCheckSignL,rep3NoisySyndrome,noise,paritySign_xor,mul_assoc])
  simp only [mul_one,sum_flips,attenuation] at h
  exact h.trans (congrArg (· * atten t (x 3)) (idealSingleCheckMoment_eq _ _ t))

theorem cross_value (x : Param) (t : Fin 3) :
    moment x (cross t) = idealCrossCheckMoment (x 0) (par x).ret 0 t *
      (1-2*x 3) * atten t (x 4) := by
  have h := factor x (cross t) (fun Z => idealCheckSignL Z 0 * idealCheckSignR Z t)
    (noise 0) (noise t) (by
      intro Z l r
      simp [report,cross,left,idealCheckSignL,idealCheckSignR,rep3NoisySyndrome,noise,paritySign_xor]
      ring)
  rw [attenuation,attenuation] at h
  exact h

def meanSq (x : Param) := (1-2*x 0)^2
def lag (i : Fin 5) (x : Param) := 1-4*x 0+4*x 0*x i

theorem identities (x : Param) :
    moment x (left 0) = meanSq x * (1-2*x 3) ∧
    moment x (left 1) = moment x (left 0) * (1-2*x 3) ∧
    moment x (cross 0) = moment x (left 0) * (1-2*x 4) ∧
    moment x (cross 1) = moment x (cross 0) * ((1-2*x 4)*lag 1 x) ∧
    moment x (cross 2) = moment x (cross 0) * lag 2 x := by
  simp only [left_value,cross_value,idealCrossCheckMoment_eq_zero,
    idealCrossCheckMoment_eq_pos _ _ (by decide : (0:Fin 3)<1),
    idealCrossCheckMoment_eq_pos _ _ (by decide : (0:Fin 3)<2)]
  have h1 : (par x).ret ((1:Fin 3).val-(0:Fin 3).val) = x 1 := by
    simp [CertParam.ret,CertParam.rVec,par]
  have h2 : (par x).ret ((2:Fin 3).val-(0:Fin 3).val) = x 2 := by
    change (if (1 : Fin 2) = 0 then x 1 else x 2) = x 2
    simp
  rw [h1,h2]
  norm_num [lag,meanSq,atten,Fin.ext_iff]
  all_goals repeat' first | constructor | ring1

end Fit
end
end RenewalQEC.Methods
