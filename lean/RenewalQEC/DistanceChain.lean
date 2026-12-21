import RenewalQEC.DistanceHistories
import RenewalQEC.DistanceOverlap

/-! # F.3–4. The path experiment in cumulative coordinates

A site word is its K intermediate prefix parities and final parity. The final
syndrome is stored as parity differences to the first site. Taking successive
differences gives exactly the usual nearest-neighbor checks.
-/
namespace RenewalQEC.Distance
noncomputable section
open Filter Topology

variable {K n : ℕ}

abbrev Site (K : ℕ) := Mask K × Bool
abbrev Chain (K n : ℕ) := Fin (n+1) → Mask K
abbrev Terminal (n : ℕ) := Fin (n+1) → Bool
abbrev Record (K n : ℕ) := (Fin n → Bool) × (Fin n → Mask K)

def mx (a b : Mask K) : Mask K := fun i => a i ^^ b i

theorem mx_cancel (a b : Mask K) : mx a (mx a b) = b := by
  funext i; simp [mx]

def translate (x : Chain K n) : Chain K n ≃ Chain K n where
  toFun y i := mx (x i) (y i)
  invFun y i := mx (x i) (y i)
  left_inv y := funext fun i => mx_cancel (x i) (y i)
  right_inv y := funext fun i => mx_cancel (x i) (y i)

def flipSite (u : Mask K) : Site K ≃ Site K where
  toFun z := (mx u z.1, !z.2)
  invFun z := (mx u z.1, !z.2)
  left_inv z := by simp [mx_cancel]
  right_inv z := by simp [mx_cancel]

def terminalEquiv (n : ℕ) : ((Fin n → Bool) × Bool) ≃ Terminal n where
  toFun z := Fin.cons z.2 (fun i => z.2 ^^ z.1 i)
  invFun t := (fun i => t 0 ^^ t i.succ, t 0)
  left_inv z := by simp
  right_inv t := by
    funext i; cases i using Fin.cases <;> simp

theorem terminal_flip (s : Fin n → Bool) (b : Bool) (i : Fin (n+1)) :
    terminalEquiv n (s,!b) i = !(terminalEquiv n (s,b) i) := by
  cases i using Fin.cases <;> simp [terminalEquiv]

def diff (x : Chain K n) (j : Fin n) := mx (x j.castSucc) (x j.succ)

theorem diff_sum (x g : Chain K n) (j : Fin n) :
    diff (translate x g) j = mx (diff x j) (diff g j) := by
  funext i
  change ((x j.castSucc i ^^ g j.castSucc i) ^^ (x j.succ i ^^ g j.succ i)) =
    ((x j.castSucc i ^^ x j.succ i) ^^ (g j.castSucc i ^^ g j.succ i))
  generalize x j.castSucc i = a
  generalize x j.succ i = b
  generalize g j.castSucc i = c
  generalize g j.succ i = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem anchored_injective : Function.Injective
    (fun x : Chain K n => (x 0,diff x)) := by
  intro x y h
  have h0 := congrArg Prod.fst h
  have he : diff x = diff y := congrArg Prod.snd h
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ j ih =>
    have h1 := congrFun he j
    rw [diff, diff, ih] at h1
    exact (mx_cancel _ _).symm.trans ((congrArg (mx (y j.castSucc)) h1).trans (mx_cancel _ _))

def increments (K n : ℕ) : Chain K n ≃ PathData K n :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨anchored_injective, by simp [Chain, PathData, pow_succ']⟩)

def prior (P : Site K → ℝ) (t : Terminal n) (x : Chain K n) :=
  ∏ i, P (x i, t i)

def channel (q : ℝ) (x : Chain K n) (y : Fin n → Mask K) :=
  ∏ j, readout q (diff x j) (y j)

def history (P : Site K → ℝ) (q : ℝ) (y : Record K n) (b : Bool) (x : Chain K n) :=
  prior P (terminalEquiv n (y.1,b)) x * channel q x y.2

def experiment (P : Site K → ℝ) (q : ℝ) (n : ℕ) (y : Record K n) (b : Bool) :=
  ∑ x, history P q y b x

theorem prior_nn {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z) (t : Terminal n) (x : Chain K n) :
    0 ≤ prior P t x := Finset.prod_nonneg fun _ _ => hp _

theorem readout_nn {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (a b : Mask K) :
    0 ≤ readout q a b := by
  apply Finset.prod_nonneg
  intro i _
  split
  · exact sub_nonneg.mpr hq.2
  · exact hq.1

theorem channel_nn {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (x : Chain K n) (y) :
    0 ≤ channel q x y := Finset.prod_nonneg fun _ _ => readout_nn hq _ _

theorem history_nn {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (y : Record K n) (b x) :
    0 ≤ history P q y b x := mul_nonneg (prior_nn hp _ _) (channel_nn hq _ _)

theorem experiment_nn {P : Site K → ℝ} (hp : ∀ z, 0 ≤ P z)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (y b) :
    0 ≤ experiment P q n y b := Finset.sum_nonneg fun _ _ => history_nn hp hq _ _ _

theorem channel_sum (q : ℝ) (x : Chain K n) : ∑ y, channel q x y = 1 := by
  have h (a : Mask K) : ∑ b, readout q a b = 1 := by
    unfold readout
    rw [← Fintype.prod_sum (fun i b => if a i = b then 1-q else q)]
    apply Finset.prod_eq_one
    intro i _
    cases ha : a i <;> simp
  unfold channel
  rw [← Fintype.prod_sum (fun j => readout q (diff x j))]
  simp [h]

def oddAffinity (P Q : Site K → ℝ) (u : Mask K) :=
  siteAffinity P (fun z => Q (flipSite u z))

theorem odd_nn (P Q : Site K → ℝ) (u) : 0 ≤ oddAffinity P Q u :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

def unpack (K n : ℕ) : (Terminal n × Chain K n) ≃ (Fin (n+1) → Site K) where
  toFun z i := (z.2 i,z.1 i)
  invFun x := (fun i => (x i).2,fun i => (x i).1)
  left_inv _ := rfl
  right_inv _ := rfl

end
end RenewalQEC.Distance
