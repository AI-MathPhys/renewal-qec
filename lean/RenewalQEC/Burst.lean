import RenewalQEC.ConflictDual

/- Supplement A.6.2. Direct two-state likelihoods, the adjacent law and
   the single-active-interval expansion. State true means active. A suffix
   is observed after moving from the specified previous state. -/
namespace RenewalQEC.Burst
noncomputable section
open Real Filter Topology Finset
open scoped Classical

def emission (a s : ℝ) := a / s
def entry (p e s : ℝ) := p*(1-s)/(e-p)
def move (p e s : ℝ) (state : Bool) := if state then s else entry p e s
def emit (e : ℝ) (b : Bool) := if b then e else 1-e
def quiet (b : Bool) : ℝ := if b then 0 else 1

def after (p e s : ℝ) : List Bool → Bool → ℝ
  | [], _ => 1
  | b :: w, x =>
      (1-move p e s x)*quiet b*after p e s w false +
      move p e s x*emit e b*after p e s w true

def probability (p e s : ℝ) (w : List Bool) :=
  (1-p/e)*after p e s w false + (p/e)*after p e s w true

variable {p a e s : ℝ}

structure Good (p e s : ℝ) : Prop where
  pos : 0 < p
  lower : p < e
  upper : e < 1
  stay : s ∈ Set.Ioo (0:ℝ) 1
  enter : entry p e s ∈ Set.Ioo (0:ℝ) s

theorem params (hp : 0 < p) (ha : p < a) (hs : a < s) (h1 : s < 1) :
    Good p (emission a s) s := by
  have hs0 := hp.trans (ha.trans hs)
  have he : p < a/s := (lt_div_iff₀ hs0).mpr (by nlinarith)
  refine ⟨hp,he,(div_lt_one hs0).mpr hs,⟨hs0,h1⟩,?_,?_⟩
  · unfold entry emission
    exact div_pos (mul_pos hp (sub_pos.mpr h1)) (sub_pos.mpr he)
  · unfold entry emission
    rw [div_lt_iff₀ (sub_pos.mpr he),mul_sub s,mul_div_cancel₀ a hs0.ne']
    linarith

theorem flow (he : 0 < e) (h : p < e) :
    (1-p/e)*entry p e s = (p/e)*(1-s) := by
  have hn := (sub_pos.mpr h).ne'
  unfold entry
  field_simp

theorem stationary (he : 0 < e) (h : p < e) :
    (1-p/e)*entry p e s + p/e*s = p/e := by
  rw [flow he h]
  ring

theorem first (he : 0 < e) (h : p < e) (b : Bool) (w : List Bool) :
    probability p e s (b::w) =
    (1-p/e)*quiet b*after p e s w false + (p/e)*emit e b*after p e s w true := by
  have hf := flow (s := s) he h
  simp only [probability,after,move,if_false,if_true,Bool.false_eq_true]
  linear_combination (emit e b * after p e s w true - quiet b * after p e s w false) * hf

theorem adjacent (he : 0 < e) (h : p < e) (es : e*s = a) :
    probability p e s [false,false] = 1-2*p+p*a ∧
    probability p e s [false,true] = p*(1-a) ∧
    probability p e s [true,false] = p*(1-a) ∧
    probability p e s [true,true] = p*a := by
  subst a
  have hf := flow (s := s) he h
  have hpe : p/e*e = p := div_mul_cancel₀ _ he.ne'
  have hz : ∀ b c : Bool, probability p e s [b,c] =
      (1-p/e)*quiet b*((1-entry p e s)*quiet c+entry p e s*emit e c) +
      p/e*emit e b*((1-s)*quiet c+s*emit e c) := by
    intro b c
    rw [first he h]
    simp [after,move]
  simp only [hz,emit,quiet,Bool.false_eq_true,if_true,if_false]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -e*hf + (s*e-2)*hpe
  · linear_combination e*hf + (1-s*e)*hpe
  · linear_combination (1-s*e)*hpe
  · linear_combination s*e*hpe

/-- A.6.2. The two positive row totals force both Markov transitions.
The first quotient conditions on a fault, the second on no fault. -/
theorem matchedMarkov (hp : 0 < p) (ha : p < a) (hs : a < s) (h1 : s < 1) :
    let f := probability p (emission a s) s
    f [true,true] / (f [true,false] + f [true,true]) = a ∧
    f [false,true] / (f [false,false] + f [false,true]) = p*(1-a)/(1-p) := by
  have h := params hp ha hs h1
  obtain ⟨h00,h01,h10,h11⟩ := adjacent (hp.trans h.lower) h.lower
    (div_mul_cancel₀ _ h.stay.1.ne')
  dsimp only
  rw [h00,h01,h10,h11,show p*(1-a)+p*a = p by ring,
      show 1-2*p+p*a+p*(1-a) = 1-p by ring]
  exact ⟨mul_div_cancel_left₀ _ hp.ne',rfl⟩

theorem both (hp : 0 < p) (ha : p < a) (h1 : a < 1/2) :
    ∀ s ∈ ({1/2,9/10} : Finset ℝ),
      let e := emission a s
      Good p e s ∧ probability p e s [false,false] = 1-2*p+p*a ∧
      probability p e s [false,true] = p*(1-a) ∧
      probability p e s [true,false] = p*(1-a) ∧
      probability p e s [true,true] = p*a := by
  intro s hs
  have ht : a < s ∧ s < 1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl <;> constructor <;> linarith
  have hg := params hp ha ht.1 ht.2
  exact ⟨hg,adjacent (hp.trans hg.lower) hg.lower (div_mul_cancel₀ _ hg.stay.1.ne')⟩

theorem goodAfter (h : Good p e s) (w : List Bool) (state : Bool) :
    0 < after p e s w state := by
  induction w generalizing state with
  | nil => simp [after]
  | cons b w ih =>
    have hm : move p e s state ∈ Set.Ioo (0:ℝ) 1 := by
      cases state
      · exact ⟨h.enter.1,h.enter.2.trans h.stay.2⟩
      · exact h.stay
    have hq : 0 ≤ quiet b := by cases b <;> simp [quiet]
    have he : 0 < emit e b := by
      cases b
      · exact sub_pos.mpr h.upper
      · exact h.pos.trans h.lower
    rw [after]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (sub_nonneg.mpr hm.2.le) hq)
      (ih false).le) (mul_pos (mul_pos hm.1 he) (ih true))

theorem positive (h : Good p e s) (w : List Bool) : 0 < probability p e s w := by
  have he := h.pos.trans h.lower
  exact add_pos (mul_pos (sub_pos.mpr ((div_lt_one he).mpr h.lower)) (goodAfter h w false))
    (mul_pos (div_pos h.pos he) (goodAfter h w true))

abbrev Word (T : ℕ) := Fin T → Bool
abbrev Record (T : ℕ) := Word T × Word T
variable {T : ℕ}

def parity (x : Word T) := decide ((univ.filter (fun i => x i = true)).card % 2 = 1)

def joint (T : ℕ) (p e s : ℝ) (y : Record T) (b : Bool) :=
  ∑ x : Word T, if parity x = b then
    probability p e s (List.ofFn x) *
    probability p e s (List.ofFn (fun i => x i ^^ y.1 i)) *
    probability p e s (List.ofFn (fun i => x i ^^ y.1 i ^^ y.2 i)) else 0

theorem bayes (h : Good p e s) (ht : 0 < T) : 0 < bayesRisk (joint T p e s) := by
  have n (y : Record T) (b : Bool) (x : Word T) :
      0 ≤ if parity x = b then
        probability p e s (List.ofFn x) *
        probability p e s (List.ofFn (fun i => x i ^^ y.1 i)) *
        probability p e s (List.ofFn (fun i => x i ^^ y.1 i ^^ y.2 i)) else 0 :=
    ite_nonneg (mul_pos (mul_pos (positive h _) (positive h _)) (positive h _)).le le_rfl
  let y : Record T := (fun _ => false,fun _ => false)
  have hx (b : Bool) : ∃ x : Word T, parity x = b := by
    cases b
    · exact ⟨fun _ => false,by simp [parity]⟩
    · let z : Fin T := ⟨0,ht⟩
      refine ⟨fun i => decide (i = z),?_⟩
      simp [parity]
      rw [show (univ.filter (fun i : Fin T => i = z)) = {z} by ext i; simp]
      simp
  have pos (b : Bool) : 0 < joint T p e s y b := by
    obtain ⟨x,hx⟩ := hx b
    unfold joint
    apply Finset.sum_pos' (fun i _ => n y b i)
    refine ⟨x,mem_univ _,?_⟩
    rw [if_pos hx]
    exact mul_pos (mul_pos (positive h _) (positive h _)) (positive h _)
  exact bayesRisk_pos_of_two_pos_classes
    (fun y b => Finset.sum_nonneg (fun x _ => n y b x)) (by decide : false ≠ true) (pos false) (pos true)

open Methods.AuditF in
theorem dual (ht : 0 < T) (hp : 0 < p) (ha : p < a) (h1 : a < 1/2) :
    let A := joint T p (emission a (1/2)) (1/2)
    let B := joint T p (emission a (9/10)) (9/10)
    IsGreatest ((fun u => ∑ y ∈ conflicts A B, min (u*gap A y) ((1-u)*gap B y))
      '' Set.Icc (0:ℝ) 1) (Distance.minimax A B) :=
  Methods.Rate.conflict_dual
    (bayes (params hp ha h1 (by norm_num)) ht)
    (bayes (params hp ha (by linarith : a < 9/10) (by norm_num)) ht)

-- Sum over ways of extending a single active run by j quiet emissions
-- into the L available zero slots. Reaching the boundary saves one exit.
def zeros (L : ℕ) := List.replicate L false
def edge (e s : ℝ) (L : ℕ) :=
  ∑ j ∈ range (L+1), (if j < L then 1-s else 1) * (s*(1-e))^j

theorem edge_zero : edge e s 0 = 1 := by simp [edge]
theorem edge_next (L : ℕ) : edge e s (L+1) = 1-s+s*(1-e)*edge e s L := by
  unfold edge
  rw [sum_range_succ']
  simp only [Nat.succ_lt_succ_iff, Nat.zero_lt_succ, if_true, pow_zero, mul_one, mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem edge_diff (L : ℕ) :
    edge e s (L+1) = edge e s L - (s*(1-e))^L*(s*e) := by
  induction L with
  | zero => rw [edge_next,edge_zero]; ring
  | succ L ih =>
    rw [edge_next (L+1),ih]
    have h := edge_next (e := e) (s := s) L
    rw [ih] at h
    rw [pow_succ]
    linear_combination -h

theorem stay0 (w : List Bool) (h : true ∈ w) : after 0 e s w false = 0 := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b
    · simp [after,move,entry,quiet,ih (by simpa using h)]
    · simp [after,move,entry,quiet]

theorem noFault (R : ℕ) :
    after 0 e s (zeros R) false = 1 ∧ after 0 e s (zeros R) true = edge e s R := by
  induction R with
  | zero => simp [zeros,after,edge_zero]
  | succ R ih =>
    rw [show zeros (R+1) = false :: zeros R from List.replicate_succ,
      after,after,ih.1,ih.2,edge_next]
    simp [move,quiet,entry,emit]

theorem zeroStart (L : ℕ) (w : List Bool) :
    after 0 e s (zeros L ++ true::w) true =
      (s*(1-e))^L*(s*e)*after 0 e s w true := by
  induction L with
  | zero => simp [zeros,after,move,quiet,emit]
  | succ L ih =>
    rw [show zeros (L+1) = false :: zeros L from List.replicate_succ,List.cons_append,after,
      stay0 _ (by simp),ih,pow_succ]
    simp [move,quiet,emit]
    ring

theorem continuousAfter (he : 0 < e) (w : List Bool) (state : Bool) :
    ContinuousAt (fun p => after p e s w state) 0 := by
  induction w generalizing state with
  | nil => simp [after,continuousAt_const]
  | cons b w ih =>
    have h : ContinuousAt (fun p => move p e s state) 0 := by
      cases state
      · change ContinuousAt (fun p : ℝ => p*(1-s)/(e-p)) 0
        exact (continuousAt_id.mul continuousAt_const).div
          (continuousAt_const.sub continuousAt_id) (by simpa using he.ne')
      · exact continuousAt_const
    simp only [after]
    exact (((continuousAt_const.sub h).mul continuousAt_const).mul (ih false)).add
      ((h.mul continuousAt_const).mul (ih true))

theorem shift (he : 0 < e) (hp : 0 < p) (h : p < e) (w : List Bool) :
    probability p e s (false::w)/p =
      probability p e s w/p - after p e s w true := by
  rw [first he h]
  simp only [quiet,emit,Bool.false_eq_true,if_false,probability]
  field_simp
  ring

theorem leadingZeros (he : 0 < e) (L : ℕ) (w : List Bool) :
    Tendsto (fun p => probability p e s (zeros L ++ true::w)/p) (𝓝[>] 0)
      (𝓝 (edge e s L * after 0 e s w true)) := by
  induction L with
  | zero =>
    rw [edge_zero,one_mul]
    refine ((continuousAfter (s := s) he w true).continuousWithinAt
      (s := Set.Ioi 0)).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds]
      with p hp hpe
    change 0 < p at hp
    change after p e s w true = probability p e s (true::w)/p
    rw [first he hpe]
    simp [quiet,emit,div_mul_cancel₀ _ he.ne',mul_div_cancel_left₀ _ hp.ne']
  | succ L ih =>
    have h := ih.sub ((continuousAfter (s := s) he (zeros L ++ true::w) true).continuousWithinAt
      (s := Set.Ioi 0)).tendsto
    rw [edge_diff,sub_mul]
    simp only [zeroStart] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds]
      with p hp hpe
    rw [show zeros (L+1) = false :: zeros L from List.replicate_succ,List.cons_append]
    exact (shift he hp hpe _).symm

theorem interior (R : ℕ) (w : List Bool) :
    after 0 e s (w ++ true::zeros R) true =
      s^(w.length+1)*e^(w.count true+1)*(1-e)^(w.count false)*edge e s R := by
  induction w with
  | nil => simp [after,move,quiet,emit,(noFault (s := s) (e := e) R).2]
  | cons b w ih =>
    rw [List.cons_append,after,stay0 _ (by simp),ih]
    cases b <;> simp [move,emit,pow_succ] <;> ring

-- The central span contains D+1 rounds and K+1 ones. Each active interval
-- covering the support is indexed exactly once by the numbers i and j of
-- extra zeros before and after the span. Boundary factors encode late entry
-- and early exit. The factor e^K already includes the stationary 1/e.
def coefficient (e s : ℝ) (L R D K Z : ℕ) :=
  ∑ i ∈ range (L+1), ∑ j ∈ range (R+1),
    (1-s)^((if i < L then 1 else 0)+(if j < R then 1 else 0) : ℕ) *
    s^(i+D+j) * e^K * (1-e)^(i+Z+j)

theorem expand (L R D K Z : ℕ) :
    edge e s L * (s^D * e^K * (1-e)^Z * edge e s R) = coefficient e s L R D K Z := by
  unfold coefficient edge
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [pow_add,mul_pow]
  split <;> split <;> simp only [pow_zero,pow_one] <;> ring

theorem single (he : 0 < e) (L R : ℕ) :
    Tendsto (fun p => probability p e s (zeros L ++ true::zeros R)/p) (𝓝[>] 0)
      (𝓝 (coefficient e s L R 0 0 0)) := by
  rw [← expand,pow_zero,pow_zero,pow_zero,one_mul,one_mul,one_mul,
    ← (noFault (e := e) (s := s) R).2]
  exact leadingZeros he L _

theorem multiple (he : 0 < e) (L R : ℕ) (w : List Bool) :
    Tendsto (fun p => probability p e s (zeros L ++ true::(w ++ true::zeros R))/p)
      (𝓝[>] 0) (𝓝 (coefficient e s L R (w.length+1) (w.count true+1) (w.count false))) := by
  rw [← expand,← interior]
  exact leadingZeros he L _

theorem firstOne (w : List Bool) (h : true ∈ w) :
    ∃ L u, w = zeros L ++ true::u := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b
    · obtain ⟨L,u,hu⟩ := ih (by simpa using h)
      exact ⟨L+1,u,by rw [show zeros (L+1) = false::zeros L from List.replicate_succ,
        List.cons_append,← hu]⟩
    · exact ⟨0,w,rfl⟩

theorem nonzeroWord (he : 0 < e) (s : ℝ) (w : List Bool) (h : true ∈ w) :
    ∃ L R D K Z : ℕ,
      (w = zeros L ++ true::zeros R ∧ D = 0 ∧ K = 0 ∧ Z = 0 ∨
      ∃ u : List Bool, w = zeros L ++ true::(u ++ true::zeros R) ∧
        D = u.length+1 ∧ K = u.count true+1 ∧ Z = u.count false) ∧
      Tendsto (fun p => probability p e s w / p) (𝓝[>] 0) (𝓝 (coefficient e s L R D K Z)) := by
  obtain ⟨L,v,rfl⟩ := firstOne w h
  by_cases hv : true ∈ v
  · obtain ⟨R,u,hu⟩ := firstOne v.reverse (by simpa using hv)
    have hrev := congrArg List.reverse hu
    have hsplit : v = u.reverse ++ true::zeros R := by
      simpa [zeros] using hrev
    rw [hsplit]
    exact ⟨L,R,_,_,_,Or.inr ⟨u.reverse,rfl,rfl,rfl,rfl⟩,multiple he L R u.reverse⟩
  · have hv' : v = zeros v.length := by
      clear h
      induction v with
      | nil => rfl
      | cons b u ih =>
        have hb : b = false := by cases b <;> simp_all
        have ht : true ∉ u := by simpa [hb] using hv
        rw [hb,List.length_cons,show zeros (u.length+1) = false::zeros u.length from
          List.replicate_succ,← ih ht]
    refine ⟨L,v.length,0,0,0,Or.inl ⟨?_,rfl,rfl,rfl⟩,?_⟩
    · exact congrArg (fun z => zeros L ++ true::z) hv'
    · have hrewrite := single (s := s) he L v.length
      rw [← hv'] at hrewrite
      exact hrewrite

-- Summing over the first emission leaves the stationary suffix unchanged.
theorem drop_first (he : 0 < e) (h : p < e) (w : List Bool) :
    probability p e s (false::w) + probability p e s (true::w) = probability p e s w := by
  rw [first he h,first he h]
  simp [probability,quiet,emit]
  ring

def active (p e s : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (1-active p e s k)*entry p e s + active p e s k*s

theorem lag (h : p < e) (k : ℕ) :
    e * active p e s k - p = (e-p)*(s-entry p e s)^k := by
  have heq : (e-p)*entry p e s = p*(1-s) := by
    unfold entry
    rw [mul_div_cancel₀ _ (sub_pos.mpr h).ne']
  induction k with
  | zero => simp [active]
  | succ k ih =>
    rw [active,pow_succ,← mul_assoc,← ih]
    linear_combination heq

theorem suffix (he : 0 < e) (h : p < e) (n : ℕ) (w : List Bool) :
    (∑ x : Word n, probability p e s (List.ofFn x ++ w)) = probability p e s w := by
  induction n with
  | zero => simp [Word]
  | succ n ih =>
    rw [← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp,Fintype.sum_prod_type,sum_comm]
    refine Eq.trans ?_ ih
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool]
    simpa only [Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.cons_append,
      add_comm] using drop_first (s := s) he h (List.ofFn x ++ w)

theorem normalized (he : 0 < e) (h : p < e) (T : ℕ) :
    (∑ x : Word T, probability p e s (List.ofFn x)) = 1 := by
  simpa [probability,after] using suffix (s := s) he h T []

theorem xorSum (he : 0 < e) (h : p < e) (x : Word T) :
    (∑ z : Word T, probability p e s (List.ofFn (fun i => x i ^^ z i))) = 1 := by
  let f (z : Word T) : Word T := fun i => x i ^^ z i
  have hf : Function.Involutive f := by
    intro z
    funext i
    simp [f]
  exact (Equiv.sum_comp hf.toPerm (fun z => probability p e s (List.ofFn z))).trans
    (normalized (s := s) he h T)

theorem joint_one (he : 0 < e) (h : p < e) (T : ℕ) :
    ∑ y, ∑ b, joint T p e s y b = 1 := by
  let g (x : Word T) := probability p e s (List.ofFn x)
  have unpack (y : Record T) : (∑ b, joint T p e s y b) =
      ∑ x : Word T, g x*g (fun i => x i ^^ y.1 i)*g (fun i => x i ^^ y.1 i ^^ y.2 i) := by
    unfold joint
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => by simp [g])
  simp_rw [unpack]
  rw [sum_comm]
  refine Eq.trans ?_ (normalized (s := s) he h T)
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  have hz (y : Word T) : ∑ z : Word T, g (fun i => x i ^^ y i ^^ z i) = 1 :=
    xorSum he h (fun i => x i ^^ y i)
  simp only [← mul_sum,hz,mul_one]
  rw [show ∑ y : Word T, g (fun i => x i ^^ y i) = 1 from xorSum he h x,mul_one]

end
end RenewalQEC.Burst
