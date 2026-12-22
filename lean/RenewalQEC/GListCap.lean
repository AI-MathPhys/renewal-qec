import RenewalQEC.GPairBase

/-! # G.1. Upper half of the finite-list criterion on physical experiments -/
namespace RenewalQEC.Distance.SuppG
noncomputable section
open Real Finset Interval Filter Topology
variable {K m : ℕ} {p e B : ℝ} {V : Set ℝ}

def Largest (K : ℕ) (p : ℝ) (V : Set ℝ) (B : ℝ) : Prop :=
  (∃ v ∈ V, ∃ w ∈ V, v ≠ w ∧ pairBase K p v w = B) ∧
  ∀ v ∈ V, ∀ w ∈ V, v ≠ w → pairBase K p v w ≤ B

theorem largest_exists (K : ℕ) (p : ℝ) (hf : V.Finite) (hn : V.Nontrivial) :
    ∃ B, Largest K p V B := by
  classical
  letI := hf.fintype
  let L := (univ : Finset (V × V)).filter fun i => i.1 ≠ i.2
  have hl : L.Nonempty := by
    obtain ⟨v,hv,w,hw,h⟩ := hn
    exact ⟨(⟨v,hv⟩,⟨w,hw⟩),mem_filter.mpr ⟨mem_univ _,fun he => h (congrArg Subtype.val he)⟩⟩
  obtain ⟨⟨v,w⟩,hi,hm⟩ := exists_max_image L (fun i => pairBase K p i.1.val i.2.val) hl
  refine ⟨_,⟨v,v.property,w,w.property,fun h => (mem_filter.mp hi).2 (Subtype.ext h),rfl⟩,?_⟩
  exact fun a ha b hb h => hm (⟨a,ha⟩,⟨b,hb⟩) (mem_filter.mpr
    ⟨mem_univ _,fun he => h (congrArg Subtype.val he)⟩)

theorem relative_cap {P : Law K m p} (h : Box e P) (δ : Rule K m) {u : ℝ} (hu : 0 ≤ u)
    (hh : √((2:ℝ)*m+2)*((risk P.tab δ-bayesRisk P.tab)/P.base^(2*m+1)) ≤ u) :
    (risk P.tab δ-bayesRisk P.tab)/bayesRisk P.tab ≤ u/Box.oracleConst e p := by
  have hr := (top_pos m P.hp P.posA).trans_le (P.floor P.posA le_rfl)
  have hc := Box.const_pos h.eps h.unit P.hp
  have hb := P.base_pos
  rw [div_le_div_iff₀ hr hc]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < √((2:ℝ)*m+2))
  linarith only [mul_le_mul_of_nonneg_right hh hc.le,
    mul_le_mul_of_nonneg_left h.oracle_sharp.1 hu]

theorem list_upper (G : Model K p) (hf : V.Finite) (hv : V ⊆ Set.Ioo 0 1)
    (h : Largest K p V B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, D K m p V ≤ C*B^(2*m+1) := by
  classical
  obtain ⟨a,ha,b,hb,_,he⟩ := h.1
  have hB := (pair_pos G (hv ha) (hv hb)).trans_eq he
  have hn : V.Nonempty := ⟨a,ha⟩
  letI := hf.fintype
  letI : Nonempty V := ⟨⟨a,ha⟩⟩
  have hw := hv.trans Set.Ioo_subset_Ico_self
  obtain ⟨e,he1,he2,box⟩ := G.compact_box hf.isCompact hv hn
  have hc := Box.const_pos he1 he2 G.hp
  choose c k hk using fun (v w : V) (s : Bool) => pair_sharp G (hv v.property) (hv w.property) s
  let r := fun (v : V) => ∑ w ∈ univ.erase v, ∑ s, k v w s
  obtain ⟨j,_,hmax⟩ := exists_max_image univ r univ_nonempty
  have h0 : 0 ≤ r j := sum_nonneg fun w _ => sum_nonneg fun s _ => (hk j w s).2.1.le
  refine ⟨(1+r j)/Box.oracleConst e p,by positivity,?_⟩
  filter_upwards [distance_grows K] with m hd
  let P := fun v : V => G.law hd (hv v.property)
  obtain ⟨g,hg⟩ := finite_rule P
  rw [G.paper_penalty hw]
  refine (G.penalty_bounds hw hn (deterministicDecoder g)).2.trans
    (csSup_le (hn.image _) (Set.forall_mem_image.mpr ?_))
  intro v hvm
  let i : V := ⟨v,hvm⟩
  rw [div_mul_eq_mul_div]
  apply relative_cap (box hd v hvm) _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (hg i) (sqrt_nonneg _)).trans ?_
  refine le_trans (b := r i*B^(2*m+1)) ?_ (mul_le_mul_of_nonneg_right
    ((hmax i (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)) (by positivity))
  unfold r
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun w hw' => ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun s _ => ?_
  have hl := (hk i w s).2.2 (2*m+1)
  have heq : ((↑(2*m+1):ℝ)+1) = 2*m+2 := by push_cast; ring
  rw [heq] at hl
  exact hl.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (pair_pos G (hv hvm) (hv w.property)).le (h.2 v hvm w w.property
      (fun he' => (mem_erase.mp hw').1 (Subtype.ext he'.symm))) _) (hk i w s).2.1.le)

end
end RenewalQEC.Distance.SuppG
