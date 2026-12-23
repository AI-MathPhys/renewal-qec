import RenewalQEC.GTwoRuns

/-! # G.5. Choosing the multiplicities of two reflected runs -/
namespace RenewalQEC.Distance.Surface.Square
noncomputable section
open Real Finset
variable {m n k l M : ℕ} {s : ℝ}

def slack (m n : ℕ) := m+n+4

theorem portion (hm : 0 < m) (s : ℝ) (hs : 0 ≤ s) (x : ℕ) :
    ∃ k : ℕ, 0 < k ∧ s*x ≤ ((k*m:ℕ):ℝ) ∧ ((k*m:ℕ):ℝ) ≤ s*x+m := by
  let y := s*x/(m:ℝ)
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  refine ⟨⌊y⌋₊+1,Nat.succ_pos _,?_,?_⟩ <;> push_cast
  · exact (div_le_iff₀ hp).mp (Nat.lt_floor_add_one y).le
  have he := (le_div_iff₀ hp).mp (show (⌊y⌋₊:ℝ) ≤ s*x/m from Nat.floor_le (by unfold y; positivity))
  linarith

structure Counts (m n M : ℕ) (s : ℝ) (k l : ℕ) : Prop where
  first : 0 < k
  second : 0 < l
  space : k*m+l*n+4 ≤ M
  caps : M ≤ k*m+l*n+slack m n
  left : (((2*k)*m:ℕ):ℝ) ≤ s*(side M:ℝ)+2*m
  right : (((2*l)*n:ℕ):ℝ) ≤ (1-s)*(side M:ℝ)+2*n

theorem portions (hm : 0 < m) (hn : 0 < n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hM : slack m n ≤ M) : ∃ k l, Counts m n M s k l := by
  let x := M-slack m n
  obtain ⟨k,hk,h1,h2⟩ := portion hm s hs.1 x
  obtain ⟨l,hl,h3,h4⟩ := portion hn (1-s) (sub_nonneg.mpr hs.2) x
  have ha : x ≤ k*m+l*n := by
    have h : (x:ℝ) ≤ ((k*m:ℕ):ℝ)+((l*n:ℕ):ℝ) := by linarith
    exact_mod_cast h
  have hb : k*m+l*n ≤ x+m+n := by
    have h : ((k*m:ℕ):ℝ)+((l*n:ℕ):ℝ) ≤ (x:ℝ)+m+n := by linarith
    exact_mod_cast h
  have hx : 2*(x:ℝ) ≤ (side M:ℝ) := by
    exact_mod_cast (show 2*x ≤ side M by unfold x side; omega)
  refine ⟨k,l,hk,hl,?_,?_,?_,?_⟩
  · unfold x slack at *; omega
  · unfold x at *; omega
  · rw [Nat.mul_assoc,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h2,mul_le_mul_of_nonneg_left hx hs.1]
  rw [Nat.mul_assoc,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h4,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs.2)]

theorem pick_rail {c : Choice m} (hc : c.1.1 ≤ c.1.2) (hm : m ≤ M)
    (hk : 0 < k) (a : ℕ) (h : a+1+(2*k)*height c ≤ 2*M+1) :
    ∃ R : Rail c M, R.pairs = k ∧ R.n = height c ∧ a ≤ R.start ∧ R.start ≤ a+1 := by
  have hp : 0 < height c := Nat.sub_pos_of_lt (Nat.lt_succ_of_le hc)
  have hs : c.1.1.val+height c = c.1.2.val+1 := by
    have hh : c.1.1.val ≤ c.1.2.val := hc
    unfold height; omega
  obtain ⟨b,hb,hu,ha⟩ : ∃ b, a ≤ b ∧ b ≤ a+1 ∧ aligned m M c.1.1.val b := by
    by_cases he : aligned m M c.1.1.val a
    · exact ⟨a,le_rfl,Nat.le_succ _,he⟩
    exact ⟨a+1,Nat.le_succ _,le_rfl,by unfold aligned at *; omega⟩
  exact ⟨⟨hm,height c,hs,hp,b,ha,k,hk,by omega⟩,rfl,rfl,hb,hu⟩

end
end RenewalQEC.Distance.Surface.Square
