import RenewalQEC.IntervalOverlap

/-! # Nonasymptotic oracle upper bound on the endpoint side -/
namespace RenewalQEC.Distance
noncomputable section
open Real Finset Interval
variable {K m : ℕ} {p : ℝ}

namespace Law
variable (P : Law K m p)

def meet (z : EdgeVec m) (t : Bool) :=
  min (P.edgeWeight z) (P.edgeWeight (toggle t ∘ z))

theorem meet_bound (z : EdgeVec m) :
    P.loss P.opt (boundaryHist K z) ≤ P.meet z false + P.meet z true := by
  let x := boundaryHist K z
  by_cases he : P.opt (clean x) = label x
  · rw [loss,if_pos he]
    exact add_nonneg (le_min (P.edge_pos _).le (P.edge_pos _).le)
      (le_min (P.edge_pos _).le (P.edge_pos _).le)
  have hn : ¬ ∃ a, ∀ i, z i = (a,a) := by
    rintro ⟨a,ha⟩
    have hg : x = fun _ => boundaryWord K (a,a) := funext fun i => congrArg (boundaryWord K) (ha i)
    apply he
    rw [hg,P.constant_opt]
    change false = (a ^^ a)
    simp
  have hu := (P.same_low x).trans (le_of_not_gt (fun h => he (P.opt_right x h)))
  unfold x at hu
  rw [P.edge_mass,P.edge_flip z hn] at hu
  rw [loss,if_neg he,P.edge_mass,meet,meet]
  have h0 := P.edge_pos z
  have h1 := P.edge_pos (toggle false ∘ z)
  have h2 := P.edge_pos (toggle true ∘ z)
  simp only [min_def]
  split_ifs <;> linarith

theorem meet_symm : (∑ z, P.meet z false) = ∑ z, P.meet z true := by
  let e : EdgeVec m ≃ EdgeVec m := (show Function.Involutive
    (fun z : EdgeVec m => Prod.swap ∘ z) from fun _ => rfl).toPerm
  rw [← e.sum_comp (fun z => P.meet z false)]
  have hs (z : Boundary) : edgePair P.a P.b P.c z.swap = edgePair P.a P.b P.c z ∧
      edgePair P.a P.b P.c (toggle false z.swap) = edgePair P.a P.b P.c (toggle true z) := by
    rcases z with ⟨_|_,_|_⟩ <;> exact ⟨rfl,rfl⟩
  refine sum_congr rfl fun z _ => congrArg₂ min ?_ ?_
  · exact prod_congr rfl fun i _ => (hs (z i)).1
  · exact prod_congr rfl fun i _ => (hs (z i)).2

theorem boundary_cap :
    √((2:ℝ)*m+2)*P.boundaryLoss P.opt ≤ 32*P.aff^(2*m+1) := by
  have he : (∑ z, P.meet z true) = quadSum (2*m+1) (localMin P.a P.b P.c) := by
    rw [← count_expansion]
    refine sum_congr rfl fun z _ => congrArg₂ min ?_ ?_
    · exact mon_prod z (edgePair P.a P.b P.c)
    · exact mon_prod z (fun x => edgePair P.a P.b P.c (toggle true x))
  have hu := sum_le_sum (s := univ) fun z _ => P.meet_bound z
  rw [sum_add_distrib,P.meet_symm,he] at hu
  have ht := slab_total P.hb (by linarith [P.ha,P.hb'] : 2*P.b ≤ P.a) P.hc
    (by linarith [P.ha,P.hp,P.hc']) (2*m+1)
  push_cast at ht
  rw [show (2:ℝ)*m+1+1=2*m+2 by ring] at ht
  unfold boundaryLoss aff
  linarith only [ht,mul_le_mul_of_nonneg_left hu (sqrt_nonneg ((2:ℝ)*m+2))]

theorem major_cap :
    √((2:ℝ)*m+2)*majSum m p P.a ≤ 4*(2*√(p*P.a))^(2*m+1) := by
  have hp := P.hp
  have ha := P.posA
  have ht : majSum m p P.a ≤ 2*topTerm m p P.a := by
    refine (maj_le_top m hp.le (by linarith [P.ha] : p < P.a)).trans ?_
    have h : p/P.a < 1/2 := (div_lt_iff₀ ha).mpr (by linarith [P.ha])
    rw [div_le_iff₀ (by linarith : 0 < 1-p/P.a)]
    nlinarith [top_pos m hp ha]
  have hs : p ≤ √(p*P.a) := (le_sqrt hp.le (by positivity)).mpr (by nlinarith [P.ha])
  have hc := choose_cap (2*m+1) (m+1)
  push_cast at hc
  rw [show (2:ℝ)*m+1+1=2*m+2 by ring] at hc
  refine (mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)).trans ?_
  rw [topTerm,Nrows,mul_pow,pow_succ (√_),pow_mul (√_),sq_sqrt (by positivity),mul_pow]
  have hu := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ p^(m+1)*P.a^m)
  rw [pow_succ p] at hu ⊢
  linarith only [hu,mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ (2:ℝ)^(2*m+1)*p^m*P.a^m)]

theorem minor_cap (ha : 16*p ≤ P.a) :
    √((2:ℝ)*m+2)*minority m p P.c ≤ (2*√(p*P.a))^(2*m+1) := by
  have hp := P.hp
  have ha' := P.posA
  have hs : 4*p ≤ √(p*P.a) := (le_sqrt (by positivity) (by positivity)).mpr (by nlinarith)
  have hc := choose_cap (2*m+1) 0
  simp at hc
  rw [show (2:ℝ)*m+1+1=2*m+2 by ring] at hc
  obtain ⟨h1,h2⟩ := minority_bound m hp.le P.hc.le P.hc'.le
  refine (mul_le_mul hc h2 h1 (by positivity)).trans ?_
  have hh : (2:ℝ) ≤ 2^(2*m+1) := le_self_pow₀ (by norm_num) (by omega)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)) (2*m+1))
  have hn := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^(2*m+1)*(2*p)^(2*m+1))
  rw [show 2*(4*p)=2*2*(2*p) by ring,mul_pow (2*2:ℝ),mul_pow (2:ℝ) 2]
  linarith

theorem oracle_cap (ha : 16*p ≤ P.a) (he : 2*√(p*P.a) ≤ P.aff) :
    √((2:ℝ)*m+2)*bayesRisk P.tab ≤ (32+5*(K:ℝ))*P.aff^(2*m+1) := by
  have hk : (2:ℝ) ≤ K := by exact_mod_cast P.hk
  have ht := pow_le_pow_left₀ (by positivity) he (2*m+1)
  have hi := add_le_add P.major_cap (P.minor_cap ha)
  rw [P.split_bayes,inside,mul_add,mul_left_comm (√_) ((K:ℝ)-1),mul_add]
  have hn : 0 ≤ P.aff^(2*m+1) := pow_nonneg (le_trans (by positivity) he) _
  linarith only [P.boundary_cap,hn,
    mul_le_mul_of_nonneg_left (show √((2:ℝ)*m+2)*majSum m p P.a +
      √((2:ℝ)*m+2)*minority m p P.c ≤ 5*P.aff^(2*m+1) by linarith)
      (show 0 ≤ (K:ℝ)-1 by linarith)]

end Law
end
end RenewalQEC.Distance
