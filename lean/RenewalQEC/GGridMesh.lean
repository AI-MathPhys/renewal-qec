import RenewalQEC.GGridNorm

/-! # G.4. A finite grid certificate with both logical orientations -/
namespace RenewalQEC.Distance.Surface.Line.Grid
noncomputable section
open Real Finset Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
variable {v w q r t u a b c : ℝ}

/-- Coordinates may be zero. No assumption of strict positivity of all masks. -/
structure Mesh (I J : Type) where
  x : I → Vec
  y : I → Vec
  orient : I → Bool
  dest : I → Symbol → J → I
  A : I → Symbol → ℝ
  B : I → Symbol → ℝ
  d : I → Symbol → J → ℝ
  left : ∀ i u, 0 ≤ x i u
  right : ∀ i u, 0 ≤ y i u
  posA : ∀ i z, 0 < A i z
  posB : ∀ i z, 0 < B i z
  nn : ∀ i z j, 0 ≤ d i z j

namespace Mesh
variable (M : Mesh I J)
def graph : Graph I (Symbol × J) where
  next i z := M.dest i z.1 z.2
  coeff t i z := M.d i z.1 z.2 * commonWeight t (M.A i z.1) (M.B i z.1)
  nn _ _ _ := mul_nonneg (M.nn _ _ _) (common_nonneg _ _ _)

omit [Fintype I] [Nonempty I] [Fintype J] in
theorem affine : M.graph.LogAffine :=
  Graph.affine_coeff _ (d := fun i z => M.d i z.1 z.2)
    (x := fun i z => M.A i z.1) (y := fun i z => M.B i z.1)
    (fun _ _ => M.nn _ _ _) (by intros; rfl)

def input (M : Mesh I J) (n : ℕ) (v w q r t : ℝ) (i : I) :=
  value n v w q r t (M.x i) (M.y i)

structure Nodes (v w r : ℝ) : Prop where
  domX : ∀ i h, M.x i h ≤ unitRow v r (M.orient i) h
  domY : ∀ i h, M.y i h ≤ unitRow w r (!(M.orient i)) h
  sumX : ∀ i, 1 ≤ ∑ h, M.x i h
  sumY : ∀ i, 1 ≤ ∑ h, M.y i h

def Starts (v w r : ℝ) : Prop :=
  ∀ b : Bool, ∃ i, M.x i = unitRow v r b ∧ M.y i = unitRow w r (!b)

structure Ordinary (v w q r : ℝ) : Prop where
  x : ∀ i z h, forward v q r z (M.x i) h =
    M.A i z * ∑ j, M.d i z j * M.x (M.dest i z j) h
  y : ∀ i z h, forward w q r (reverse z) (M.y i) h =
    M.B i z * ∑ j, M.d i z j * M.y (M.dest i z j) h

def Powered (v w q r : ℝ) : Prop :=
  ∀ i z h k, √(forward v q r z (M.x i) h)*√(forward w q r (reverse z) (M.y i) k) =
    ∑ j, (M.d i z j * Surface.weight (1/2) (M.A i z) (M.B i z)) *
      (√(M.x (M.dest i z j) h)*√(M.y (M.dest i z j) k))

omit [Fintype I] [Nonempty I] in
theorem action (t : ℝ) (f : I → ℝ) (i : I) :
    M.graph.step t f i =
    ∑ z, ∑ j, M.d i z j * Surface.weight t (M.A i z) (M.B i z) * f (M.dest i z j) := by
  simp only [Graph.step,graph,Fintype.sum_prod_type,commonWeight,
    if_pos (And.intro (M.posA _ _) (M.posB _ _))]

end Mesh
end
end RenewalQEC.Distance.Surface.Line.Grid
