import RenewalQEC.MethodsRecover

/-! # B.2. Full support of the observed experiment at both sources

Some latent words have zero probability. For each observed record,
one may choose a final-only data word on each outer site and use
the two intermediate readouts to realize its first two increments.
-/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
open scoped NNReal
namespace Fit


def parity (y : Record) (i : Fin 2) := y 0 i ^^ y 1 i ^^ y 2 i
def lastWord (v : Bool) : Fin 3 → Bool := fun t => if t = 2 then v else false
def latent (y : Record) : Data :=
  ![lastWord (parity y 0),lastWord false,lastWord (parity y 1)]
def raw (y : Record) (i : Fin 2) : Bits := ![y 0 i,y 0 i ^^ y 1 i]

theorem realize (y : Record) : report (latent y) (raw y 0) (raw y 1) = y := by
  have h₀ (e : Bits) : padBoundary (T:=3) e 0 = false := rfl
  have h₁ (e : Bits) : padBoundary (T:=3) e 1 = e 0 := rfl
  have h₂ (e : Bits) : padBoundary (T:=3) e 2 = e 1 := rfl
  have h₃ (e : Bits) : padBoundary (T:=3) e 3 = false := rfl
  have he : latent y 2 = lastWord (parity y 1) := rfl
  funext t i
  fin_cases t <;> fin_cases i <;>
    simp [report,rep3NoisySyndrome,h₀,h₁,h₂,h₃,he,show latent y 1 = lastWord false by rfl,
      show latent y 0 = lastWord (parity y 0) by rfl,lastWord,raw,parity,Fin.ext_iff] <;>
    first | rfl | (cases y 0 0 <;> cases y 1 0 <;> cases y 2 0 <;> decide) |
      (cases y 0 1 <;> cases y 1 1 <;> cases y 2 1 <;> decide)

theorem at_source (b : Bool) (z : Fin 3 → Bool) :
    0 ≤ wordProb (center b 0) (par (center b)).ret z ∧
    (z 0 = false → z 1 = false → 0 < wordProb (center b 0) (par (center b)).ret z) := by
  have h₁ : (par (center b)).ret 1 = 0 := rfl
  have h₂ : (par (center b)).ret 2 = if b then 8/9 else 2/3 := rfl
  rw [wordProb_three,h₁,h₂,show center b 0 = 1/3 from rfl]
  cases b <;> cases z 0 <;> cases z 1 <;> cases z 2 <;> norm_num

theorem raw_positive (q : ℝ) (hq : 0 < q) (hq' : q < 1) (e : Bits) : 0 < flips q e := by
  unfold flips bernoulliInteriorProb
  refine Finset.prod_pos fun _ _ => ?_
  split <;> first | exact hq | exact sub_pos.mpr hq'

theorem positive (b : Bool) (y : Record) : 0 < cells (center b) y := by
  have hr (e : Bits) : 0 < flips (center b 4) e := raw_positive _ (by norm_num [center,Fin.ext_iff])
    (by norm_num [center,Fin.ext_iff]) e
  have hl (e : Bits) : 0 < flips (center b 3) e := raw_positive _ (by norm_num [center,Fin.ext_iff])
    (by norm_num [center,Fin.ext_iff]) e
  have hn (Z : Data) (l r : Bits) : 0 ≤ weight (center b) Z l r := by
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => (at_source b (Z i)).1)
      (hl l).le) (hr r).le
  unfold cells
  refine Finset.sum_pos' (fun Z _ => Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun r _ =>
    iteInduction (fun _ => hn Z l r) (fun _ => le_rfl)) ?_
  refine ⟨latent y,Finset.mem_univ _,Finset.sum_pos' (fun l _ => Finset.sum_nonneg fun r _ =>
    iteInduction (fun _ => hn _ l r) (fun _ => le_rfl)) ?_⟩
  refine ⟨raw y 0,Finset.mem_univ _,Finset.sum_pos' (fun r _ =>
    iteInduction (fun _ => hn _ _ r) (fun _ => le_rfl)) ?_⟩
  refine ⟨raw y 1,Finset.mem_univ _,?_⟩
  rw [if_pos (realize y)]
  refine mul_pos (mul_pos (Finset.prod_pos fun i _ => ?_) (hl _)) (hr _)
  exact (at_source b (latent y i)).2 (by fin_cases i <;> rfl) (by fin_cases i <;> rfl)

end Fit
end
end RenewalQEC.Methods
