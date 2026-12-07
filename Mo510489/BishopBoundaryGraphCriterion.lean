import Mo510489.BishopShellBoundaryOwnership

/-! Round 7: an abstract line-crossing route to global graph recognition.
The local backward-exterior condition and regular openness are explicit
hypotheses; they are NOT asserted for the actual shells in this file. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000

/-- A strictly upward direction steeper than every slope in [-K,K]. -/
def SteepUp₇ (K : ℝ≥0) (d : ℂ) : Prop := (K:ℝ)*|d.re| < d.im

/-- Local one-sided boundary condition. At regular lower boundary points,
a small backwards step along a steep upward line lies OUTSIDE Q. The top
boundary is removed by restricting to the convex ambient region C. -/
def BackwardExterior₇ (K : ℝ≥0) (Q C E : Set ℂ) : Prop :=
  ∀ w ∈ frontier Q, w ∈ C → w ∉ E → ∀ d : ℂ, SteepUp₇ K d →
    ∃ δ > 0, ∀ s ∈ Ioo (0:ℝ) δ, w-(s:ℂ)*d ∉ Q

/-- A steep segment avoiding exceptional points cannot exit Q before
reaching its end, provided it stays in C. No connectedness assumption. -/
theorem no_exit_steep_segment₇ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hlocal : BackwardExterior₇ K Q C E)
    {a d : ℂ} (ha : a ∈ Q) (hd : SteepUp₇ K d)
    (hC : ∀ t ∈ Icc (0:ℝ) 1, a+(t:ℂ)*d ∈ C)
    (havoid : ∀ t ∈ Icc (0:ℝ) 1, a+(t:ℂ)*d ∉ E) : a+d ∈ Q := by
  by_contra hend
  let g (t : ℝ) := a+(t:ℂ)*d
  have hg : Continuous g := by dsimp [g]; fun_prop
  let S := Icc (0:ℝ) 1 ∩ g ⁻¹' Qᶜ
  have hS : IsCompact S := isCompact_Icc.inter_right (hQ.isClosed_compl.preimage hg)
  have hne : S.Nonempty := ⟨1,⟨by norm_num,le_rfl⟩,by simpa [g] using hend⟩
  obtain ⟨t,ht,hmin⟩ := hS.exists_isLeast hne
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht.1.1 ?_
    intro h
    have hn : g t ∉ Q := ht.2
    rw [← h] at hn
    exact hn (by simpa [g] using ha)
  have hbefore : g '' Ioo (0:ℝ) t ⊆ Q := by
    rintro _ ⟨s,hs,rfl⟩
    by_contra hn
    exact hs.2.not_ge (hmin ⟨⟨hs.1.le,hs.2.le.trans ht.1.2⟩,hn⟩)
  have htcl : t ∈ closure (Ioo (0:ℝ) t) := by
    rw [closure_Ioo htpos.ne]; exact ⟨htpos.le,le_rfl⟩
  have hwcl : g t ∈ closure Q := closure_mono hbefore
    (image_closure_subset_closure_image hg (mem_image_of_mem g htcl))
  have hwF : g t ∈ frontier Q := by
    rw [frontier,hQ.interior_eq]; exact ⟨hwcl,ht.2⟩
  obtain ⟨δ,hδ,hback⟩ := hlocal (g t) hwF (hC t ht.1) (havoid t ht.1) d hd
  let s := min (t/2) (δ/2)
  have hs : 0 < s := lt_min (half_pos htpos) (half_pos hδ)
  have hst : s < t := (min_le_left _ _).trans_lt (by linarith)
  have hsd : s < δ := (min_le_right _ _).trans_lt (by linarith)
  have hmem := hbefore (mem_image_of_mem g (show t-s ∈ Ioo (0:ℝ) t from ⟨sub_pos.mpr hst,by linarith⟩))
  have he : g (t-s) = g t-(s:ℂ)*d := by dsimp [g]; push_cast; ring
  exact hback s ⟨hs,hsd⟩ (he ▸ hmem)

/-- Perturb the line horizontally to avoid a FINITE set of exceptional
points. A point strictly outside the closure cannot lie in a steep upward
cone from Q inside the convex ambient set. -/
theorem steep_cone_subset_closure₇ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hC : IsOpen C) (hc : Convex ℝ C) (hsub : Q ⊆ C)
    (hE : E.Finite) (hlocal : BackwardExterior₇ K Q C E)
    {a b : ℂ} (ha : a ∈ Q) (hb : b ∈ C) (hd : SteepUp₇ K (b-a)) : b ∈ closure Q := by
  classical
  by_contra hn
  let d := b-a
  have hdi : 0 < d.im := lt_of_le_of_lt (mul_nonneg K.coe_nonneg (abs_nonneg _)) hd
  let fa (s : ℝ) := a+(s:ℂ)
  let fb (s : ℝ) := b+(s:ℂ)
  have hfa : Continuous fa := by dsimp [fa]; fun_prop
  have hfb : Continuous fb := by dsimp [fb]; fun_prop
  let U := fa ⁻¹' Q ∩ fb ⁻¹' (C \ closure Q)
  have hU : IsOpen U := (hQ.preimage hfa).inter ((hC.sdiff isClosed_closure).preimage hfb)
  have h0 : (0:ℝ) ∈ U := by simpa [U,fa,fb] using And.intro ha (And.intro hb hn)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let L (w : ℂ) := d.im*w.re-d.re*w.im
  let bad := (fun w : ℂ => (L w-L a)/d.im) '' E
  have hbad : bad.Finite := hE.image _
  obtain ⟨s,hs,hnot⟩ := (Ioo_infinite (show -δ < δ by linarith)).exists_notMem_finset hbad.toFinset
  have hsU : s ∈ U := hball (by rw [mem_ball,Real.dist_eq,sub_zero]; exact abs_lt.mpr hs)
  have ha' : fa s ∈ Q := hsU.1
  have hb' : fb s ∈ C \ closure Q := hsU.2
  have he : fa s+d = fb s := by dsimp [fa,fb,d]; ring
  have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : fa s+(t:ℂ)*d ∈ C := by
    have hh := hc.segment_subset (hsub ha') hb'.1 (lineMap_mem_segment ℝ (fa s) (fb s) ht)
    have heq : AffineMap.lineMap (k := ℝ) (fa s) (fb s) t = fa s+(t:ℂ)*d := by
      rw [AffineMap.lineMap_apply_module,Complex.real_smul,Complex.real_smul]
      rw [← he]; push_cast; ring
    exact heq ▸ hh
  have hmiss (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : fa s+(t:ℂ)*d ∉ E := by
    intro h
    have hcalc : (L (fa s+(t:ℂ)*d)-L a)/d.im = s := by
      apply (div_eq_iff hdi.ne').mpr
      simp only [L,fa,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    exact hnot (hbad.mem_toFinset.mpr ⟨_,h,hcalc⟩)
  have hmem := no_exit_steep_segment₇ hQ hlocal ha' hd hseg hmiss
  exact hb'.2 (subset_closure (he ▸ hmem))

/-- Regular openness eliminates exceptional vertical slits as well.
The local condition now implies a GLOBAL upward cone property. -/
theorem steep_cone_subset₇ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hreg : interior (closure Q) = Q)
    (hC : IsOpen C) (hc : Convex ℝ C) (hsub : Q ⊆ C)
    (hE : E.Finite) (hlocal : BackwardExterior₇ K Q C E)
    {a b : ℂ} (ha : a ∈ Q) (hb : b ∈ C) (hd : SteepUp₇ K (b-a)) : b ∈ Q := by
  let V := {w : ℂ | w ∈ C ∧ SteepUp₇ K (w-a)}
  have hdir : IsOpen {w : ℂ | SteepUp₇ K (w-a)} := by
    change IsOpen {w : ℂ | (K:ℝ)*|(w-a).re| < (w-a).im}
    exact isOpen_lt (continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const)).abs)
      (Complex.continuous_im.comp (continuous_id.sub continuous_const))
  have hV : IsOpen V := hC.inter hdir
  have hVC : V ⊆ closure Q := fun w hw => steep_cone_subset_closure₇ hQ hC hc hsub hE hlocal ha hw.1 hw.2
  rw [← hreg]
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hV.mem_nhds (show b ∈ V from ⟨hb,hd⟩)) hVC)

/-- Exact recognition of the vertical fibers and Lipschitz lower edge on
the OPEN horizontal interval, from a global cone property. Endpoint
vanishing and a physical Möbius inverse are deliberately separate. -/
theorem graph_of_steep_cones₇ {Q : Set ℂ} (K : ℝ≥0) (H : ℝ → ℝ)
    (hQ : IsOpen Q)
    (hsub : ∀ z ∈ Q, z.re ∈ Ioo (0:ℝ) 1 ∧ z.im < H z.re)
    (hne : ∀ u ∈ Ioo (0:ℝ) 1, ∃ v : ℝ, (⟨u,v⟩:ℂ) ∈ Q)
    (hbounded : ∀ u ∈ Ioo (0:ℝ) 1, BddBelow {v : ℝ | (⟨u,v⟩:ℂ) ∈ Q})
    (hcone : ∀ a ∈ Q, ∀ b : ℂ, b.re ∈ Ioo (0:ℝ) 1 → b.im < H b.re →
      SteepUp₇ K (b-a) → b ∈ Q) :
    ∃ f : ℝ → ℝ, LipschitzOnWith K f (Ioo 0 1) ∧
      Q = {z : ℂ | z.re ∈ Ioo (0:ℝ) 1 ∧ f z.re < z.im ∧ z.im < H z.re} := by
  let S (u : ℝ) := {v : ℝ | (⟨u,v⟩:ℂ) ∈ Q}
  let f (u : ℝ) := sInf (S u)
  have hSn (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : (S u).Nonempty := hne u hu
  have hfmin (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) {v : ℝ} (hv : v ∈ S u) : f u ≤ v :=
    csInf_le (hbounded u hu) hv
  have hnear (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) {v : ℝ} (hv : f u < v) : ∃ s ∈ S u, s < v := by
    by_contra hn
    have hle : v ≤ f u := le_csInf (hSn u hu) (fun s hs => le_of_not_gt (fun h => hn ⟨s,hs,h⟩))
    exact hv.not_ge hle
  have hbelow (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : f u < H u := by
    obtain ⟨v,hv⟩ := hSn u hu
    exact (hfmin u hu hv).trans_lt (hsub (⟨u,v⟩:ℂ) hv).2
  have hstrict (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) {v : ℝ} (hv : v ∈ S u) : f u < v := by
    let g (t : ℝ) := (u:ℂ)+(t:ℂ)*I
    have hg : Continuous g := by dsimp [g]; fun_prop
    have he (t : ℝ) : g t = (⟨u,t⟩:ℂ) := by apply Complex.ext <;> simp [g,Complex.mul_re,Complex.mul_im]
    have hopen : IsOpen (S u) := by
      have hh : S u = g ⁻¹' Q := by ext t; simp only [S,mem_setOf_eq,mem_preimage,he]
      rw [hh]; exact hQ.preimage hg
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen v hv
    have hs : v-ε/2 ∈ S u := hball (by rw [mem_ball,Real.dist_eq,show v-ε/2-v = -(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]; linarith)
    exact (hfmin u hu hs).trans_lt (by linarith)
  have hmem (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (v : ℝ) (hv : f u < v) (hvH : v < H u) : (⟨u,v⟩:ℂ) ∈ Q := by
    obtain ⟨s,hs,hsv⟩ := hnear u hu hv
    apply hcone (⟨u,s⟩:ℂ) hs (⟨u,v⟩:ℂ) hu hvH
    unfold SteepUp₇
    simp only [Complex.sub_re,Complex.sub_im,sub_self,abs_zero,mul_zero]
    exact sub_pos.mpr hsv
  have hslope (u v : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) : f v-f u ≤ (K:ℝ)*|v-u| := by
    by_contra! hn
    let t := (f v+f u+(K:ℝ)*|v-u|)/2
    have ht : f u+(K:ℝ)*|v-u| < t := by dsimp [t]; linarith
    have htf : t < f v := by dsimp [t]; linarith
    obtain ⟨s,hs,hst⟩ := hnear u hu (show f u < t-(K:ℝ)*|v-u| by linarith)
    have htQ : (⟨v,t⟩:ℂ) ∈ Q := by
      apply hcone (⟨u,s⟩:ℂ) hs (⟨v,t⟩:ℂ) hv (htf.trans (hbelow v hv))
      unfold SteepUp₇
      simp only [Complex.sub_re,Complex.sub_im]
      linarith
    exact htf.not_ge (hfmin v hv htQ)
  refine ⟨f,LipschitzOnWith.of_dist_le_mul ?_,?_⟩
  · intro u hu v hv
    rw [Real.dist_eq,Real.dist_eq]
    apply abs_le.mpr
    have h₁ := hslope u v hu hv
    have h₂ := hslope v u hv hu
    rw [abs_sub_comm v u] at h₁
    exact ⟨by linarith,h₂⟩
  · ext z
    constructor
    · intro hz
      have h := hsub z hz
      have hz' : z.im ∈ S z.re := by
        change (⟨z.re,z.im⟩:ℂ) ∈ Q
        have he : (⟨z.re,z.im⟩:ℂ) = z := Complex.ext rfl rfl
        rw [he]; exact hz
      exact ⟨h.1,hstrict z.re h.1 hz',h.2⟩
    · rintro ⟨hu,hlo,hhi⟩
      have h := hmem z.re hu z.im hlo hhi
      have he : (⟨z.re,z.im⟩:ℂ) = z := Complex.ext rfl rfl
      rw [he] at h; exact h

end
end Mo510489
