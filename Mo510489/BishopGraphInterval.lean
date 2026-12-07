import Mo510489.BishopShellCeiling

/-! The graph criterion on a general horizontal interval, and its local
convex-domain version. Adapted from the R7/R8 verified proofs. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000

theorem steep_cone_local_closure₉ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hC : IsOpen C) (hc : Convex ℝ C)
    (hE : E.Finite) (hlocal : ForwardInterior₈ K Q C E)
    {a b : ℂ} (ha : a ∈ Q) (haC : a ∈ C) (hb : b ∈ C) (hd : SteepUp₇ K (b-a)) : b ∈ closure Q := by
  classical
  by_contra hn
  let d := b-a
  have hdi : 0 < d.im := lt_of_le_of_lt (mul_nonneg K.coe_nonneg (abs_nonneg _)) hd
  let fa (s : ℝ) := a+(s:ℂ)
  let fb (s : ℝ) := b+(s:ℂ)
  have hfa : Continuous fa := by dsimp [fa]; fun_prop
  have hfb : Continuous fb := by dsimp [fb]; fun_prop
  let U := fa ⁻¹' (Q ∩ C) ∩ fb ⁻¹' (C \ closure Q)
  have hU : IsOpen U := ((hQ.inter hC).preimage hfa).inter ((hC.sdiff isClosed_closure).preimage hfb)
  have h0 : (0:ℝ) ∈ U := by simpa [U,fa,fb] using And.intro (And.intro ha haC) (And.intro hb hn)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let L (w : ℂ) := d.im*w.re-d.re*w.im
  let bad := (fun w : ℂ => (L w-L a)/d.im) '' E
  have hbad : bad.Finite := hE.image _
  obtain ⟨s,hs,hnot⟩ := (Ioo_infinite (show -δ < δ by linarith)).exists_notMem_finset hbad.toFinset
  have hsU : s ∈ U := hball (by rw [mem_ball,Real.dist_eq,sub_zero]; exact abs_lt.mpr hs)
  have ha' : fa s ∈ Q := hsU.1.1
  have hb' : fb s ∈ C \ closure Q := hsU.2
  have he : fa s+d = fb s := by dsimp [fa,fb,d]; ring
  have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : fa s+(t:ℂ)*d ∈ C := by
    have hh := hc.segment_subset hsU.1.2 hb'.1 (lineMap_mem_segment ℝ (fa s) (fb s) ht)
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
  have hmem := no_exit_steep_segment_forward₈ hQ hlocal ha' hd hseg hmiss
  exact hb'.2 (he ▸ hmem)

/-- Regular openness eliminates exceptional vertical slits as well.
The local condition now implies a GLOBAL upward cone property. -/
theorem steep_cone_local₉ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hreg : interior (closure Q) = Q)
    (hC : IsOpen C) (hc : Convex ℝ C)
    (hE : E.Finite) (hlocal : ForwardInterior₈ K Q C E)
    {a b : ℂ} (ha : a ∈ Q) (haC : a ∈ C) (hb : b ∈ C) (hd : SteepUp₇ K (b-a)) : b ∈ Q := by
  let V := {w : ℂ | w ∈ C ∧ SteepUp₇ K (w-a)}
  have hdir : IsOpen {w : ℂ | SteepUp₇ K (w-a)} := by
    change IsOpen {w : ℂ | (K:ℝ)*|(w-a).re| < (w-a).im}
    exact isOpen_lt (continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const)).abs)
      (Complex.continuous_im.comp (continuous_id.sub continuous_const))
  have hV : IsOpen V := hC.inter hdir
  have hVC : V ⊆ closure Q := fun w hw => steep_cone_local_closure₉ hQ hC hc hE hlocal ha haC hw.1 hw.2
  rw [← hreg]
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hV.mem_nhds (show b ∈ V from ⟨hb,hd⟩)) hVC)


theorem graph_of_steep_cones_interval₉ {Q : Set ℂ} {l r : ℝ} (K : ℝ≥0) (H : ℝ → ℝ)
    (hQ : IsOpen Q)
    (hsub : ∀ z ∈ Q, z.re ∈ Ioo l r ∧ z.im < H z.re)
    (hne : ∀ u ∈ Ioo l r, ∃ v : ℝ, (⟨u,v⟩:ℂ) ∈ Q)
    (hbounded : ∀ u ∈ Ioo l r, BddBelow {v : ℝ | (⟨u,v⟩:ℂ) ∈ Q})
    (hcone : ∀ a ∈ Q, ∀ b : ℂ, b.re ∈ Ioo l r → b.im < H b.re →
      SteepUp₇ K (b-a) → b ∈ Q) :
    ∃ f : ℝ → ℝ, LipschitzOnWith K f (Ioo l r) ∧
      Q = {z : ℂ | z.re ∈ Ioo l r ∧ f z.re < z.im ∧ z.im < H z.re} := by
  let S (u : ℝ) := {v : ℝ | (⟨u,v⟩:ℂ) ∈ Q}
  let f (u : ℝ) := sInf (S u)
  have hSn (u : ℝ) (hu : u ∈ Ioo l r) : (S u).Nonempty := hne u hu
  have hfmin (u : ℝ) (hu : u ∈ Ioo l r) {v : ℝ} (hv : v ∈ S u) : f u ≤ v :=
    csInf_le (hbounded u hu) hv
  have hnear (u : ℝ) (hu : u ∈ Ioo l r) {v : ℝ} (hv : f u < v) : ∃ s ∈ S u, s < v := by
    by_contra hn
    have hle : v ≤ f u := le_csInf (hSn u hu) (fun s hs => le_of_not_gt (fun h => hn ⟨s,hs,h⟩))
    exact hv.not_ge hle
  have hbelow (u : ℝ) (hu : u ∈ Ioo l r) : f u < H u := by
    obtain ⟨v,hv⟩ := hSn u hu
    exact (hfmin u hu hv).trans_lt (hsub (⟨u,v⟩:ℂ) hv).2
  have hstrict (u : ℝ) (hu : u ∈ Ioo l r) {v : ℝ} (hv : v ∈ S u) : f u < v := by
    let g (t : ℝ) := (u:ℂ)+(t:ℂ)*I
    have hg : Continuous g := by dsimp [g]; fun_prop
    have he (t : ℝ) : g t = (⟨u,t⟩:ℂ) := by apply Complex.ext <;> simp [g,Complex.mul_re,Complex.mul_im]
    have hopen : IsOpen (S u) := by
      have hh : S u = g ⁻¹' Q := by ext t; simp only [S,mem_setOf_eq,mem_preimage,he]
      rw [hh]; exact hQ.preimage hg
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen v hv
    have hs : v-ε/2 ∈ S u := hball (by rw [mem_ball,Real.dist_eq,show v-ε/2-v = -(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]; linarith)
    exact (hfmin u hu hs).trans_lt (by linarith)
  have hmem (u : ℝ) (hu : u ∈ Ioo l r) (v : ℝ) (hv : f u < v) (hvH : v < H u) : (⟨u,v⟩:ℂ) ∈ Q := by
    obtain ⟨s,hs,hsv⟩ := hnear u hu hv
    apply hcone (⟨u,s⟩:ℂ) hs (⟨u,v⟩:ℂ) hu hvH
    unfold SteepUp₇
    simp only [Complex.sub_re,Complex.sub_im,sub_self,abs_zero,mul_zero]
    exact sub_pos.mpr hsv
  have hslope (u v : ℝ) (hu : u ∈ Ioo l r) (hv : v ∈ Ioo l r) : f v-f u ≤ (K:ℝ)*|v-u| := by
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
