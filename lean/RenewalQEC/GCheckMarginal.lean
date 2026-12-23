import RenewalQEC.GCheckInterior

/-! # G.4. Integer witnesses at all eight symbols of the order-14 start -/
namespace RenewalQEC.Distance.Surface.Line.Grid.Check
noncomputable section
open Real Finset
variable {A B D m S l u x y a b : ℕ} {t : ℝ}
open Lattice
open scoped Classical
variable {V W R Q n : ℕ} {v w q r : ℝ} {b : Bool}

def pairData (s : Symbol) : ℕ × ℕ × ℕ :=
  if s.1 then
    if s.2 0 = s.2 1 then (13,2150793861690415,2281039292404068)
    else if s.2 0 then (13,8877777433125193,8947442589060514) else (2,6973937757636390,7662770562660558)
  else
    if s.2 0 = s.2 1 then (2,4898644703850371,5833465303390530)
    else if s.2 0 then (12,4085032122346694,4280578711885090) else (0,956346355941153,3092485013611470)

def lowIndex (pow : Bool) (s : Symbol) : ℕ :=
  if pow then (pairData s).2.2 else (pairData s).2.1

def marg (pow : Bool) (s : Symbol) :=
  (1+(pairData s).1)*10^16 + lowIndex pow s

def dataOK (pow : Bool) (s : Symbol) :=
  let a := Integer.update 30 125 1000 (fun _ => 14^4) s 2
  let b := firstPeak 30 125 1000 14 s
  inside 14 a b (pairData s).1 && fracOK pow 14 a b (pairData s).1
    (10^16) (lowIndex pow s) (lowIndex pow s+1)

set_option maxHeartbeats 4000000 in
theorem marginals : ∀ pow : Bool, ∀ s : Symbol, dataOK pow s = true := by
  decide +kernel

theorem valid_sample : Valid ((30:ℕ)/1000) (1/(1000:ℕ)) (1/(125:ℕ)) := by
  constructor <;> norm_num

def demo (pow : Bool) := grid (show 0 < 14 by decide) valid_sample valid_sample pow

theorem marginal_bound (pow b : Bool) (s : Symbol) :
    Bounds (10^16) (marg pow s) (marg pow s + 1)
      (∑ z, (demo pow).d (startNode 14 _ b) s z *
        indexVec 2 ((demo pow).dest (startNode 14 _ b) s z)) := by
  have he := marginals pow s
  simp only [dataOK,Bool.and_eq_true] at he
  unfold marg
  rw [add_assoc]
  refine interior_bound (by decide : 0 < 14) valid_sample valid_sample pow
    (startNode 14 _ b) s 2 ?_ he.1 he.2
  let p := unitPoint 14 (1/(125:ℕ)) b
  have hn : 0 < 14 := by decide
  change forward _ _ _ _ (vector p.val) _ / (decompose hn valid_sample pow p s).scale = _
  rw [noisy_scale (V := 30) (Q := 1000) (R := 125) hn valid_sample
    (by decide) (by decide) (by decide),
    Integer.update_eq (V := 30) (R := 125) (Q := 1000) (by decide) (by decide) (by decide)
      _ _ (phys p.val) (vector_off p.val) s 2]
  unfold p
  rw [start_ints (by decide : 0 < 125),div_div_div_cancel_right₀
    (show (↑(Integer.den 125 1000 14):ℝ) ≠ 0 by norm_num [Integer.den])]
  rfl

end
end RenewalQEC.Distance.Surface.Line.Grid.Check
