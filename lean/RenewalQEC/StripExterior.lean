import RenewalQEC.GStripMinimax

/- Proposition S6 with arbitrary known independent exterior laws.
   Adapted from RenewalQEC's GStripLaw, GStripProduct, GStripFloor, GNearestStrip,
   GStripCost, GWidening and GStripMinimax.
   Exterior mass tables can vary by distance and site. A single table family
   works for all candidate recurrences. Only nonnegativity and normalization
   are assumed of it. -/
namespace RenewalQEC.Distance.Surface.Square.Strip.Known
noncomputable section
open Real Finset Methods.Patch Column Filter Topology
open scoped Classical
variable {m n : ℕ} {p v w q r : ℝ} {V : Finset ℝ} {t : ℝ}

structure Exterior where
  mass : ∀ m : ℕ, Pos m → Site 2 → ℝ
  nn : ∀ m i z, 0 ≤ mass m i z
  norm : ∀ m i, ∑ z, mass m i z = 1

variable (E : Exterior)

def generalLaw (s : Region m) (p v r : ℝ) (u : Pos m) : Site 2 → ℝ :=
  if inside s u.2 then law s p v r u else E.mass m u

def generalWeight (s : Region m) (p v q r : ℝ) (x : Trial m) :=
  (∏ i, generalLaw E s p v r i (x.1 i))*∏ i, bern q (x.2 i)

def generalTable (s : Region m) (p v q r : ℝ) :=
  Distance.joint (generalWeight E s p v q r) observedBits target

theorem normalized (s : Region m) (p v r : ℝ) (u : Pos m) :
    ∑ z, generalLaw E s p v r u z = 1 := by
  unfold generalLaw
  split
  · exact law_one s p v r u
  · exact E.norm m u

theorem nonnegative (h : Good p v q r) (s : Region m) (u : Pos m) (z : Site 2) :
    0 ≤ generalLaw E s p v r u z := by
  unfold generalLaw
  split
  · exact law_nn h s u z
  · exact E.nn m u z

theorem centerLaw (s : Region m) (i : Axis m) :
    generalLaw E s p v r (Column.mid i) = measured 0.03 v r := by
  have hi : inside s (Column.mid i).2 := ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩
  rw [generalLaw,if_pos hi,mid_law]

theorem knownWeight_nn (h : Good p v q r) (s : Region m) (x : Trial m) :
    0 ≤ generalWeight E s p v q r x :=
  mul_nonneg (prod_nonneg fun _ _ => nonnegative E h s _ _) (flips_nonneg h.early _)

theorem knownTable_nn (h : Good p v q r) (s : Region m) (y : Data m) (b : Bool) :
    0 ≤ generalTable E s p v q r y b :=
  joint_nn (knownWeight_nn E h s) observedBits target y b

def knownOutsideMass (s : Region m) (p v q r : ℝ) (z : RestTrial m) :=
  (∏ i, bern r (z.1 i)) * (∏ i : Outer m, generalLaw E s p v r i.val (z.2.1 i)) *
    ∏ i, bern q (z.2.2 i)

theorem knownOutside_one (s : Region m) (p v q r : ℝ) :
    ∑ z, knownOutsideMass E s p v q r z = 1 := by
  simp only [Fintype.sum_prod_type,knownOutsideMass,← mul_sum,← sum_mul,noise_one,mul_one]
  rw [← Fintype.prod_sum (fun i : Outer m => generalLaw E s p v r i.val),
    ← Fintype.prod_sum (fun _ : Axis m => bern r)]
  simp [normalized E,bern]

theorem knownLower_cost (h : Good p v q r) (s : Region m) (a : Bool) (z : RestTrial m) :
    0.03^(2*m+1) * knownOutsideMass E s p v q r z ≤ generalWeight E s p v q r (inject a z) := by
  have he : (∏ i : Axis m, (0.03:ℝ)*bern r (z.1 i)) =
      0.03^(2*m+1)*(∏ i, bern r (z.1 i)) := by
    rw [prod_mul_distrib]; simp [Axis]
  unfold generalWeight knownOutsideMass
  rw [← (extend Column.mid mid_inj).prod_comp,Fintype.prod_sum_type,
    ← mul_assoc,← mul_assoc,← he]
  have ho (u : Outer m) : extend Column.mid mid_inj (.inr u) = u.val := rfl
  simp only [left,ho,centerLaw E,injected_off]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun _ _ => nonnegative E h _ _ _)) (flips_nonneg h.early _)
  refine prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
  · refine mul_nonneg (by norm_num) ?_
    cases z.1 i
    · exact sub_nonneg.mpr (by linarith [h.late.2])
    exact h.late.1
  change _ ≤ measured _ _ _ ((inject a z).1 (i,center m))
  rw [injected_mid]
  exact word_cost h a _

theorem knownOracle_floor (h : Good p v q r) (s : Region m) :
    0.03^(2*m+1) ≤ bayesRisk (generalTable E s p v q r) := by
  have he := logical_floor (knownWeight_nn E h s) observedBits target (inject false) (inject true)
    (injection false) (injection true) apart same_record opposite_class _
    (knownLower_cost E h s false) (knownLower_cost E h s true)
  rwa [← mul_sum,knownOutside_one E,mul_one] at he

theorem knownFace_atom (s : Region m) (p v r : ℝ) (b : Fin (size s) → Bool) :
    (∑ x : History m, (∏ u, generalLaw E s p v r u (x u)) *
      if (fun i => parity (fun c => x (point s (i,c)))) = b then 1 else 0) =
      trials (size s) (mean p r v) b := by
  let A := Fin (size s) × Face
  let g (x : History m) : ℝ :=
    if (fun i => parity (fun c => x (point s (i,c)))) = b then 1 else 0
  have hl (a : A) : generalLaw E s p v r (point s a) = measured p v r := by
    rw [generalLaw,if_pos (in_strip s a).1,Strip.law,if_neg (in_strip s a).2,if_pos (in_strip s a).1]
  have ht : ∑ y : Outside (point s) → Site 2,
      ∏ i : Outside (point s), generalLaw E s p v r i.val (y i) = 1 := by
    rw [← Fintype.prod_sum (fun i : Outside (point s) => generalLaw E s p v r i.val)]
    simp [normalized E]
  have hg (x : A → Site 2) (y : Outside (point s) → Site 2) :
      g (fill (point s) (distinct s) (x,y)) =
      if (fun i => parity (fun c => x (i,c))) = b then 1 else 0 := by
    simp only [g,fill_in]
  rw [separate (point s) (distinct s) (generalLaw E s p v r) g]
  simp only [hl,hg,← sum_mul,← mul_sum,ht,mul_one]
  let f (i : Fin (size s)) (x : Face → Site 2) :=
    if parity x = b i then ∏ c, measured p v r (x c) else 0
  have hf (i) : bern (mean p r v) (b i) = ∑ a, f i a := (face_mean p v r (b i)).symm
  unfold trials
  simp_rw [hf]
  rw [Fintype.prod_sum f,← (Equiv.curry (Fin (size s)) Face (Site 2)).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_prod_type]
  change _ = ∏ i, f i (fun c => x (i,c))
  unfold f
  simp only [Fintype.prod_ite_zero,funext_iff]
  split <;> simp

theorem knownPush_obs (s : Region m) (p v q r : ℝ) :
    push (generalTable E s p v q r) (obs s) = trials (size s) (mean p r v) := by
  funext b
  rw [generalTable,joint_push,Fintype.sum_prod_type,← knownFace_atom E]
  refine sum_congr rfl fun x _ => ?_
  have he (e : Early m → Bool) : obs s (observedBits (x,e)) =
      fun i => parity (fun c => x (point s (i,c))) := funext (face_value s (x,e))
  simp only [he,generalWeight,← ite_sum_zero,← mul_sum,noise_one,mul_one]
  split <;> simp

def knownIdeal (s : Region m) (p q r v : ℝ) (y : Data m) :=
  (exists_eq_maxClassMass (generalTable E s p v q r) y).choose

def knownRule (s : Region m) (hV : V.Nonempty) (p q r : ℝ) (y : Data m) :=
  knownIdeal E s p q r (nearest hV p r (obs s y)) y

def knownCost (s : Region m) (hV : V.Nonempty) (p q r v : ℝ) :=
  risk (generalTable E s p v q r) (deterministicDecoder (knownRule E s hV p q r)) -
    bayesRisk (generalTable E s p v q r)

theorem knownAbsolute_bound (s : Region m) (hV : V.Nonempty) (h : Good p v q r)
    (hv : v ∈ V) (ht : t ∈ Set.Ioc (0:ℝ) 1) (hg : Gap V p r t) :
    knownCost E s hV p q r v ≤ 2*exp (-(t^2))^size s := by
  let a := mean p r v
  let n := size s
  have ha : a ∈ Set.Icc (0:ℝ) 1 := mean_prob h
  have hx (x : Fin n → Bool) : 0 ≤ trials n a x := by
    refine prod_nonneg fun i _ => ?_
    cases x i; exact sub_nonneg.mpr ha.2; exact ha.1
  let f (x : Fin n → Bool) := trials n a x * (oneTail a t x + oneTail a (-t) x)
  have hn (x) : 0 ≤ f x := mul_nonneg (hx x) (add_nonneg (exp_pos _).le (exp_pos _).le)
  have hb (y : Data m) (he : knownRule E s hV p q r y ≠ knownIdeal E s p q r v y) :
      push (generalTable E s p v q r) (obs s) (obs s y) ≤ f (obs s y) := by
    have hd : nearest hV p r (obs s y) ≠ v := by
      intro e
      exact he (by rw [knownRule,e])
    rw [knownPush_obs E]
    exact le_mul_of_one_le_right (hx _) (both_tails _ ht.1 (far hV hg hv _ hd))
  refine (select_bound _ (knownTable_nn E h s) (obs s) _ _
    (fun y => (exists_eq_maxClassMass (generalTable E s p v q r) y).choose_spec) f hn hb).trans ?_
  simp only [f,mul_add,sum_add_distrib]
  have hh : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
  have h1 := tail_sum ha hh n
  have h2 := tail_sum ha (t := -t) (by rwa [abs_neg]) n
  rw [neg_sq] at h2
  rw [two_mul]
  exact add_le_add h1 h2

def knownExcess (s : Region m) (hV : V.Nonempty) (p q r v : ℝ) :=
  knownCost E s hV p q r v / bayesRisk (generalTable E s p v q r)

theorem knownRelative_bound (s : Region m) (hV : V.Nonempty) (h : Good p v q r)
    (hv : v ∈ V) (ht : t ∈ Set.Ioc (0:ℝ) 1) (hg : Gap V p r t) :
    0 ≤ knownExcess E s hV p q r v ∧
      knownExcess E s hV p q r v ≤ 2*exp (-(t^2))^size s / 0.03^(2*m+1) := by
  have hl := knownOracle_floor E h s
  have hp : (0:ℝ) < 0.03^(2*m+1) := by positivity
  exact ⟨div_nonneg (sub_nonneg.mpr (bayesRisk_le_risk _ _)) (hp.le.trans hl),
    div_le_div₀ (by positivity) (knownAbsolute_bound E s hV h hv ht hg) hp hl⟩

theorem knownArea_bound (s : Region m) (hV : V.Nonempty) (h : Good p v q r)
    (hv : v ∈ V) (ht : t ∈ Set.Ioc (0:ℝ) 1) (hg : Gap V p r t)
    (hm : 1 ≤ m) (hw : 16 ≤ width s) :
    knownCost E s hV p q r v ≤ 2*exp (-(t^2/24)*((2*(m:ℝ)+1)*width s)) := by
  have hl : (2*(m:ℝ)+1)*width s ≤ 24*size s := by exact_mod_cast enough s hm hw
  refine (knownAbsolute_bound E s hV h hv ht hg).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← exp_nat_mul,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg t)]

theorem knownWidening (S : ∀ m, Region m) (hw : Tendsto (fun m => width (S m)) atTop atTop)
    (hV : V.Nonempty) (h : ∀ v ∈ V, Good p v q r) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ m in atTop, ∀ v ∈ V, knownCost E (S m) hV p q r v ≤
        2*exp (-c*((2*(m:ℝ)+1)*width (S m)))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ v ∈ V,
        0 ≤ knownExcess E (S m) hV p q r v ∧ knownExcess E (S m) hV p q r v < ε := by
  obtain ⟨t,ht,hg⟩ := list_gap hV h
  refine ⟨t^2/24,div_pos (sq_pos_of_pos ht.1) (by norm_num),?_,?_⟩
  · filter_upwards [hw.eventually (eventually_ge_atTop 16),eventually_ge_atTop 1]
      with m hm hm' v hv
    exact knownArea_bound E _ _ (h v hv) hv ht hg hm' hm
  intro ε hε
  filter_upwards [(dominates S hw ht.1).eventually_lt_const hε] with m hm v hv
  obtain ⟨hl,hu⟩ := knownRelative_bound E (S m) hV (h v hv) hv ht hg
  exact ⟨hl,hu.trans_lt hm⟩

def knownRelative (s : Region m) (p q r : ℝ) (δ : RandomizedDecoder (Data m) Bool) (v : ℝ) :=
  (risk (generalTable E s p v q r) δ - bayesRisk (generalTable E s p v q r)) / bayesRisk (generalTable E s p v q r)

def knownPenalty (s : Region m) (hV : V.Nonempty) (p q r : ℝ) :=
  ⨅ δ, V.sup' hV (knownRelative E s p q r δ)

theorem independentExterior (S : ∀ m, Region m) (hw : Tendsto (fun m => width (S m)) atTop atTop)
    (hV : V.Nonempty) (h : ∀ v ∈ V, Good p v q r) :
    Tendsto (fun m => knownPenalty E (S m) hV p q r) atTop (𝓝 0) := by
  obtain ⟨_,_,_,ht⟩ := knownWidening E S hw hV h
  let u := hV.choose
  have hu := hV.choose_spec
  let f (m) := deterministicDecoder (knownRule E (S m) hV p q r)
  have h0 (m) (δ) : 0 ≤ V.sup' hV (knownRelative E (S m) p q r δ) :=
    le_trans (show 0 ≤ knownRelative E (S m) p q r δ u from
      div_nonneg (sub_nonneg.mpr (bayesRisk_le_risk _ _))
        (le_trans (by positivity) (knownOracle_floor E (h u hu) _))) (le_sup' _ hu)
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun m => ?_,?_⟩
  · letI : Nonempty (RandomizedDecoder (Data m) Bool) := ⟨f m⟩
    exact hb.trans_le (le_ciInf (h0 m))
  intro b hb
  filter_upwards [ht b hb] with m hm
  refine lt_of_le_of_lt (ciInf_le
    (show BddBelow (Set.range (fun δ => V.sup' hV (knownRelative E (S m) p q r δ))) from
      ⟨0,Set.forall_mem_range.mpr (h0 m)⟩) (f m)) ?_
  obtain ⟨v,hv,he⟩ := exists_mem_eq_sup' hV (knownRelative E (S m) p q r (f m))
  rw [he]
  exact (hm v hv).2

-- A common, deterministic exterior gives a nonempty test outside the
-- repository's bulk specialization. The exterior exists for every m > 0.
def quietExterior : Exterior where
  mass _ _ z := if z = quiet 2 then 1 else 0
  nn := by intro m i z; split <;> norm_num
  norm := by intro m i; simp

theorem quietCase :
    ∃ S : ∀ m, Region m, Tendsto (fun m => width (S m)) atTop atTop ∧
      (∀ m : ℕ, 0 < m → width (S m) < 2*m+1) ∧
      Tendsto (fun m => knownPenalty quietExterior (S m)
        (V := ({0.03,0.10} : Finset ℝ)) (by simp) 0.005 0.008 0.008) atTop (𝓝 0) := by
  let S (m : ℕ) : Region m := ⟨m,0,le_rfl,Nat.zero_le _⟩
  have h : Tendsto (fun m => width (S m)) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ width (S m) by simp [S,width]) tendsto_id
  refine ⟨S,h,?_,independentExterior quietExterior S h _ ?_⟩
  · intro m hm
    simp only [S,width]
    omega
  · intro v hv
    rcases Finset.mem_insert.mp hv with h|h
    · subst v
      constructor <;> norm_num [Set.mem_Ioc, Set.mem_Icc, Set.mem_Ico]
    · rw [Finset.mem_singleton.mp h]
      constructor <;> norm_num [Set.mem_Ioc, Set.mem_Icc, Set.mem_Ico]

end
end RenewalQEC.Distance.Surface.Square.Strip.Known
