import RenewalQEC.MethodsRight

/-! # Removability from a finite one-sided limit -/
namespace RenewalQEC.Methods
noncomputable section
open Filter Topology
namespace Rate

variable {f : ℝ → ℝ} {c : ℝ}

theorem remove (n : ℕ) (hf : AnalyticAt ℝ (fun x => x^n * f x) 0)
    (ht : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    ∃ g, AnalyticAt ℝ g 0 ∧ f =ᶠ[𝓝[>] 0] g ∧ g 0 = c := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero,one_mul] at hf
    exact ⟨_,hf,.rfl,tendsto_nhds_unique
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht⟩
  | succ n ih =>
    let g := fun x => dslope (fun t => t^(n+1)*f t) 0 x / x^n
    have h : f =ᶠ[𝓝[>] 0] g := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have h0 : 0 < x := hx
      have he := sub_smul_dslope (fun t => t^(n+1)*f t) 0 x
      simp only [sub_zero,smul_eq_mul,zero_pow (Nat.succ_ne_zero n),zero_mul] at he
      unfold g
      rw [eq_div_iff (pow_ne_zero n h0.ne')]
      apply mul_left_cancel₀ h0.ne'
      rw [he,pow_succ']
      ring
    let u := fun x => x^(n+1)*f x
    by_cases hn : n = 0
    · subst n
      obtain ⟨p,hp⟩ := hf
      have hd : AnalyticAt ℝ (dslope u 0) 0 := ⟨_,hp.has_fpower_series_dslope_fslope⟩
      have hg : AnalyticAt ℝ g 0 := by simpa [g,u] using hd
      exact ⟨_,hg,h,tendsto_nhds_unique
        (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (ht.congr' h)⟩
    have hu : AnalyticAt ℝ (dslope u 0) 0 := by
      obtain ⟨p,hp⟩ := hf
      exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
    have hlim : Tendsto (fun x : ℝ => x^n*f x) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow hn] using (((tendsto_id.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _)).pow n).mul ht)
    have hd : dslope u 0 0 = 0 := by
      refine tendsto_nhds_unique (hu.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _)) ?_
      apply hlim.congr'
      filter_upwards [h,self_mem_nhdsWithin] with x hx hpos
      change 0 < x at hpos
      rw [hx]
      exact mul_div_cancel₀ _ (pow_ne_zero n hpos.ne')
    have he : (fun x => x^n*g x) = dslope u 0 := by
      funext x
      by_cases he : x = 0
      · rw [he,zero_pow hn,zero_mul,hd]
      exact mul_div_cancel₀ _ (pow_ne_zero n he)
    obtain ⟨w,hw,hw',hw0⟩ := ih (f := g) (by rw [he];exact hu) (ht.congr' h)
    exact ⟨w,hw,h.trans hw',hw0⟩

theorem Germ.extend (hf : Germ f) (ht : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    ∃ g, AnalyticAt ℝ g 0 ∧ f =ᶠ[𝓝[>] 0] g ∧ g 0 = c := by
  obtain ⟨u,⟨n,hu⟩,he⟩ := hf
  simp only [sub_zero,smul_eq_mul] at hu
  obtain ⟨v,hv,hv',hv0⟩ := remove n hu (ht.congr' he)
  exact ⟨_,hv,he.trans hv',hv0⟩

theorem Germ.linear (hf : Germ f) (ht : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), |f x - c| ≤ C*x := by
  obtain ⟨g,hg,h,hg0⟩ := hf.extend ht
  obtain ⟨C,hC,h'⟩ := hg.differentiableAt.hasDerivAt.isBigO_sub.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [h,nhdsWithin_le_nhds h'.bound,self_mem_nhdsWithin] with x he hb hx
  simpa only [he,Real.norm_eq_abs,sub_zero,hg0,abs_of_pos (show 0 < x from hx)] using hb

end Rate
end
end RenewalQEC.Methods
