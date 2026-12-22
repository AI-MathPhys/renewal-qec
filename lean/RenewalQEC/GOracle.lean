import RenewalQEC.GOverlap
import RenewalQEC.MethodsOverlapPair

/-! # G.1, step 2. A two-sided oracle prefactor on the actual record experiment -/
namespace RenewalQEC.Distance
noncomputable section
open Real Finset SuppG
variable {K m : ℕ} {p : ℝ}

namespace Law
variable (P : Law K m p)

def atoms := edgePair P.a P.b P.c
def alt (t : Bool) := P.atoms ∘ toggle t

theorem flip_boundary (K : ℕ) (t : Bool) (z : Boundary) :
    flipSite (flat K t) (boundaryWord K z) = boundaryWord K (toggle t z) := by
  rcases z with ⟨_|_,_|_⟩ <;> cases t <;> rfl

theorem meet_floor (t : Bool) :
    overlap P.atoms (P.alt t) (2*m+1) ≤ 2*bayesRisk P.tab := by
  let e : EdgeVec m ↪ Pattern K m := ⟨boundaryHist K,boundary_inj P.posK⟩
  let f (x : Pattern K m) := min (iidMass P.prob x) (iidMass (shifted P.prob (flat K t)) x)
  refine le_trans ?_ (chain_floor P.prob (flat K t) ⟨le_rfl,zero_le_one⟩ (2*m))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ (univ.map e))
    fun _ _ _ => le_min (prod_nonneg fun _ _ => P.prob_nn _) (prod_nonneg fun _ _ => P.prob_nn _))
  rw [sum_map]
  refine le_of_eq (sum_congr rfl fun z _ => ?_)
  unfold f
  change min _ _ = min (iidMass P.prob (boundaryHist K z)) _
  rw [P.edge_mass]
  congr 1
  exact prod_congr rfl fun i _ => by
    change P.atoms (toggle t (z i)) = P.prob (flipSite (flat K t) (boundaryWord K (z i)))
    rw [flip_boundary,P.edge_site]
    rfl

def base := max (2*√(p*P.a)) P.aff

theorem oracle_upper (ha : 16*p ≤ P.a) :
    √((2:ℝ)*m+2)*bayesRisk P.tab ≤ (32+5*(K:ℝ))*P.base^(2*m+1) := by
  have hk : 2 ≤ (K:ℝ) := by exact_mod_cast P.hk
  have hi := pow_le_pow_left₀ (by positivity : 0 ≤ 2*√(p*P.a))
    (le_max_left _ P.aff) (2*m+1)
  have ho := pow_le_pow_left₀ (by unfold aff; positivity : 0 ≤ P.aff)
    (le_max_right (2*√(p*P.a)) _) (2*m+1)
  have ht := add_le_add P.major_cap (P.minor_cap ha)
  have hn : 0 ≤ P.base^(2*m+1) := pow_nonneg ((show 0 ≤ P.aff by unfold aff; positivity).trans
    (le_max_right _ _)) _
  rw [P.split_bayes,inside,mul_add,mul_left_comm (√_) ((K:ℝ)-1),mul_add]
  have he : √((2:ℝ)*m+2)*majSum m p P.a + √((2:ℝ)*m+2)*minority m p P.c ≤
      5*P.base^(2*m+1) := by unfold base; linarith
  unfold base at *
  linarith only [P.boundary_cap,ho,hn,mul_le_mul_of_nonneg_left he
    (show 0 ≤ (K:ℝ)-1 by linarith)]

def sym (t : Bool) (i : Boundary) := √(P.atoms i * P.alt t i)/P.aff
def contrast (t : Bool) (i : Boundary) := log (P.atoms i) - log (P.alt t i)
def varScore (t : Bool) := ∑ i, P.sym t i*(P.contrast t i)^2

theorem aff_pos : 0 < P.aff := by
  have := P.hb
  have := P.posA
  unfold aff
  positivity

theorem sym_pos (t : Bool) (i : Boundary) : 0 < P.sym t i :=
  div_pos (sqrt_pos.mpr (mul_pos (P.entry_pos _) (P.entry_pos _))) P.aff_pos

theorem sym_norm (t : Bool) : ∑ i, P.sym t i = 1 := by
  rw [show (∑ i, P.sym t i) = (∑ i, √(P.atoms i * P.alt t i))/P.aff by
    simp only [sym,sum_div]]
  refine (div_eq_one_iff_eq P.aff_pos.ne').mpr ?_
  cases t <;> simp [atoms,alt,Fintype.sum_prod_type,toggle,edgePair,aff,
    sqrt_mul P.posA.le,sqrt_mul P.hb.le,sqrt_mul P.hc.le] <;> ring

theorem sym_mean (t : Bool) : ∑ i, P.sym t i * P.contrast t i = 0 := by
  let e : Boundary ≃ Boundary := (show Function.Involutive (toggle t) from twice t).toPerm
  let f := fun i => P.sym t i * P.contrast t i
  have he : ∀ i, f (e i) = -f i := by
    intro i
    change f (toggle t i) = _
    simp only [f,sym,contrast,alt,Function.comp_apply,twice,mul_comm (P.atoms (toggle t i))]
    ring
  have h := e.sum_comp f
  simp only [he,sum_neg_distrib] at h
  change ∑ i, f i = 0
  linarith

theorem variance_pos (t : Bool) : 0 < P.varScore t := by
  have h : 0 < P.contrast t (false,false) := by
    have hl := log_lt_log P.hb (show P.b < P.a by linarith [P.hb',P.ha,P.hp])
    cases t <;> exact sub_pos.mpr hl
  exact sum_pos' (fun i _ => mul_nonneg (P.sym_pos t i).le (sq_nonneg _))
    ⟨(false,false),mem_univ _,mul_pos (P.sym_pos _ _) (pow_pos h 2)⟩

theorem endpoint_floor {B : ℝ} (hb : 0 < B) (h : ∀ i, |P.contrast true i| ≤ B) :
    P.varScore true/(12*B^2*exp B)*P.aff^(2*m+1) ≤
      2*√((2:ℝ)*m+2)*bayesRisk P.tab := by
  have hc : Centered (P.sym true) (P.contrast true) B (P.varScore true) :=
    ⟨fun i => (P.sym_pos _ i).le,P.sym_norm _,P.sym_mean _,h,rfl,P.variance_pos _,hb⟩
  have ht := tilt_of_powers (A := P.atoms) (C := P.alt true)
    P.entry_pos (fun _ => P.entry_pos _) P.aff_pos (1/2)
  have he : (fun i => P.atoms i ^ (1/2:ℝ) * P.alt true i ^ (1-(1/2:ℝ))/P.aff) =
      P.sym true := by
    funext i
    rw [show (1:ℝ)-1/2=1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
      ← sqrt_mul (show 0 ≤ P.atoms i from (P.entry_pos i).le)]
    rfl
  rw [he] at ht
  have hl := (ht.sharp hc (by norm_num : (0:ℝ)<1/2) le_rfl (by norm_num) (2*m+1)).1
  push_cast at hl
  rw [show (2:ℝ)*m+1+1=2*m+2 by ring] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left (P.meet_floor true)
    (sqrt_nonneg _)).trans_eq (by ring))

end Law
end
end RenewalQEC.Distance
