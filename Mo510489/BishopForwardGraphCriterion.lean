import Mo510489.BishopChildCutSlope
import Mo510489.BishopShellChartRegularity

/-! An inward-cone version of the R7 criterion. It only needs actual
forward membership at ordinary boundary points; no exterior tangent test.
Candidate; not kernel-checked here. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000

def ForwardInterior₈ (K : ℝ≥0) (Q C E : Set ℂ) : Prop :=
  ∀ w ∈ frontier Q, w ∈ C → w ∉ E → ∀ d : ℂ, SteepUp₇ K d →
    ∃ δ > 0, ∀ s ∈ Ioo (0:ℝ) δ, w+(s:ℂ)*d ∈ Q

/-- To rule out reaching the OPEN exterior, take the first time in the
closure of the exterior-time set, rather than the first time outside Q.
This is why one-sided forward membership suffices. -/
theorem no_exit_steep_segment_forward₈ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hlocal : ForwardInterior₈ K Q C E)
    {a d : ℂ} (ha : a ∈ Q) (hd : SteepUp₇ K d)
    (hC : ∀ t ∈ Icc (0:ℝ) 1, a+(t:ℂ)*d ∈ C)
    (havoid : ∀ t ∈ Icc (0:ℝ) 1, a+(t:ℂ)*d ∉ E) : a+d ∈ closure Q := by
  by_contra hend
  let g (t : ℝ) := a+(t:ℂ)*d
  have hg : Continuous g := by dsimp [g]; fun_prop
  let S := Icc (0:ℝ) 1 ∩ g ⁻¹' (closure Q)ᶜ
  have hSsub : S ⊆ Icc (0:ℝ) 1 := inter_subset_left
  have hclsub := isClosed_Icc.closure_subset_iff.mpr hSsub
  have hSc : IsCompact (closure S) := isCompact_Icc.of_isClosed_subset isClosed_closure hclsub
  have hSne : S.Nonempty := ⟨1,⟨by norm_num,le_rfl⟩,by simpa [g] using hend⟩
  obtain ⟨t,ht,hmin⟩ := hSc.exists_isLeast (hSne.mono subset_closure)
  have htI : t ∈ Icc (0:ℝ) 1 := hclsub ht
  have hzero : (0:ℝ) ∉ closure S := by
    intro h
    have hN : g ⁻¹' Q ∈ 𝓝 (0:ℝ) := (hQ.preimage hg).mem_nhds (by simpa [g] using ha)
    obtain ⟨v,hv,hvS⟩ := mem_closure_iff_nhds.mp h _ hN
    exact hvS.2 (subset_closure hv)
  have htpos : 0 < t := lt_of_le_of_ne htI.1 (fun h => hzero (h.symm ▸ ht))
  have hbefore : g '' Ioo (0:ℝ) t ⊆ closure Q := by
    rintro _ ⟨s,hs,rfl⟩
    by_contra hn
    exact hs.2.not_ge (hmin (subset_closure (show s ∈ S from ⟨⟨hs.1.le,hs.2.le.trans htI.2⟩,hn⟩)))
  have htcl : t ∈ closure (Ioo (0:ℝ) t) := by rw [closure_Ioo htpos.ne]; exact ⟨htpos.le,le_rfl⟩
  have hgtcl : g t ∈ closure Q := by
    have h := closure_mono hbefore (image_closure_subset_closure_image hg (mem_image_of_mem g htcl))
    simpa only [closure_closure] using h
  have hforward : ∃ δ > 0, ∀ s ∈ Ioo (0:ℝ) δ, g (t+s) ∈ Q := by
    by_cases hgt : g t ∈ Q
    · obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (hQ.preimage hg) t hgt
      refine ⟨δ,hδ,fun s hs => hball ?_⟩
      rw [mem_ball,Real.dist_eq,show t+s-t=s by ring,abs_of_pos hs.1]; exact hs.2
    · have hF : g t ∈ frontier Q := by rw [frontier,hQ.interior_eq]; exact ⟨hgtcl,hgt⟩
      obtain ⟨δ,hδ,hf⟩ := hlocal (g t) hF (hC t htI) (havoid t htI) d hd
      refine ⟨δ,hδ,fun s hs => ?_⟩
      have he : g (t+s) = g t+(s:ℂ)*d := by dsimp [g]; push_cast; ring
      rw [he]; exact hf s hs
  obtain ⟨δ,hδ,hf⟩ := hforward
  -- A neighborhood of the least closure point misses every exterior time.
  obtain ⟨s,hs,hS⟩ := mem_closure_iff_nhds.mp ht (ball t δ) (ball_mem_nhds _ hδ)
  have hts : t ≤ s := hmin (subset_closure hS)
  rcases eq_or_lt_of_le hts with he|hlt
  · exact hS.2 (he ▸ hgtcl)
  · have hsδ : s-t < δ := by rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hlt)] at hs; exact hs
    have hmem := hf (s-t) ⟨sub_pos.mpr hlt,hsδ⟩
    rw [show t+(s-t)=s by ring] at hmem
    exact hS.2 (subset_closure hmem)

theorem steep_cone_subset_closure_forward₈ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hC : IsOpen C) (hc : Convex ℝ C) (hsub : Q ⊆ C)
    (hE : E.Finite) (hlocal : ForwardInterior₈ K Q C E)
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
  have hmem := no_exit_steep_segment_forward₈ hQ hlocal ha' hd hseg hmiss
  exact hb'.2 (he ▸ hmem)

/-- Regular openness eliminates exceptional vertical slits as well.
The local condition now implies a GLOBAL upward cone property. -/
theorem steep_cone_subset_forward₈ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hreg : interior (closure Q) = Q)
    (hC : IsOpen C) (hc : Convex ℝ C) (hsub : Q ⊆ C)
    (hE : E.Finite) (hlocal : ForwardInterior₈ K Q C E)
    {a b : ℂ} (ha : a ∈ Q) (hb : b ∈ C) (hd : SteepUp₇ K (b-a)) : b ∈ Q := by
  let V := {w : ℂ | w ∈ C ∧ SteepUp₇ K (w-a)}
  have hdir : IsOpen {w : ℂ | SteepUp₇ K (w-a)} := by
    change IsOpen {w : ℂ | (K:ℝ)*|(w-a).re| < (w-a).im}
    exact isOpen_lt (continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const)).abs)
      (Complex.continuous_im.comp (continuous_id.sub continuous_const))
  have hV : IsOpen V := hC.inter hdir
  have hVC : V ⊆ closure Q := fun w hw => steep_cone_subset_closure_forward₈ hQ hC hc hsub hE hlocal ha hw.1 hw.2
  rw [← hreg]
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hV.mem_nhds (show b ∈ V from ⟨hb,hd⟩)) hVC)


/-- The forward condition is now unconditional on the ORDINARY original
boundary part of the actual chart shell. Only incident cuts and a finite
exception set are excluded; the exception set is in chart coordinates. -/
theorem RegularMedialStoppingTree.shell_chart_forward_off_incident₈
    {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hlo : 0 < lo) (hhi : hi ≤ 1/2)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) (K : ℝ≥0) (hK : 1 ≤ K) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    let Q := J '' T.shell₅ hα hαπ hx
    ∃ E : Set ℂ, E.Finite ∧ ∀ v ∈ frontier Q, v ∉ E →
      v ∉ J '' cutUnion (T.cuts x) →
      (∀ y : T.StopNode, y.val ∈ T.child x.val → v ∉ J '' cutUnion (T.cuts y)) →
      ∀ d : ℂ, SteepUp₇ K d → ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, v+(t:ℂ)*d ∈ Q := by
  intro A J Q
  obtain ⟨hQ,hcl,_,_⟩ := T.shell_chart_regular_bounded₈ hα hαπ hx
  obtain ⟨E,hE,hfor⟩ := T.shell_polygon_forward₈ hlo hhi hα hαπ hx
  refine ⟨J '' E,hE.image J,?_⟩
  intro v hv hvE hvA hvB d hd
  have hvcl : v ∈ J '' closure (T.shell₅ hα hαπ hx) := hcl ▸ frontier_subset_closure hv
  obtain ⟨w,hw,he⟩ := hvcl
  have hwQ : w ∉ T.shell₅ hα hαπ hx := by
    intro h
    have hmem : v ∈ Q := ⟨w,h,he⟩
    exact (fun hq => hv.2 (hQ.interior_eq ▸ hq)) hmem
  have hwF : w ∈ frontier (T.shell₅ hα hαπ hx) := by
    rw [frontier,(T.shell_open₆ hα hαπ hx).interior_eq]; exact ⟨hw,hwQ⟩
  have hwP : w ∈ frontier P := by
    rcases T.frontier_shell_in_incident₇ hα hαπ hx hwF with h|h|⟨y,hy,h⟩
    · exact h
    · exact (hvA ⟨w,h,he⟩).elim
    · exact (hvB y hy ⟨w,h,he⟩).elim
  have hwE : w ∉ E := fun h => hvE ⟨w,h,he⟩
  have hd' : |d.re| < d.im := by
    have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
    exact (show |d.re| ≤ (K:ℝ)*|d.re| by simpa using mul_le_mul_of_nonneg_right hk (abs_nonneg d.re)).trans_lt hd
  obtain ⟨δ,hδ,hmem⟩ := hfor w hw hwP hwE d hd'
  exact ⟨δ,hδ,fun t ht => he ▸ hmem t ht⟩

end
end Mo510489
