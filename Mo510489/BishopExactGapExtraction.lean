import Mo510489.BishopPoleAccessComplete
import Mo510489.BishopActiveTopCut

/-! Exact extraction of the chart interval and its two contact images;
uniqueness of the outgoing branch at a two-contact positive stop. -/
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1500000
private noncomputable abbrev e₃ := Complex.orthonormalBasisOneI.repr

/-- An elementary two-point-set fact. -/
theorem eq_pair_of_two_mem₃ {X : Type*} {C : Set X} {p q a b : X}
    (hC : C = {p,q}) (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) : C = {a,b} := by
  rw [hC,mem_insert_iff,mem_singleton_iff] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (hne (ha.trans hb.symm)).elim
  · rw [hC,ha,hb]
  · ext z
    simp [hC,ha,hb,or_comm]
  · exact (hne (ha.trans hb.symm)).elim

/-- In the actual branch chart, the whole open free arc maps onto the
ordered interval, and the two contacts onto its endpoints. The rotation
is the one already supplied by the original active_top_cut theorem. -/
theorem rotatedGap_exact_images₃ {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hs : s ∈ sphere x (clearance P x) ∩ P)
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hpair : ∃ A B : Plane, medialContacts P x = {A,B})
    {m : ℂ} (hm : m ∈ sphere (e₃.symm x) (clearance P x))
    {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    let f := supportCircleRotation (e₃.symm x) m
    let g := fun t => (bishopMobius (e₃.symm x) (e₃.symm s) (f t)).re
    e₃.symm '' medialNearArc hp hx hy hproper = f '' Ioo (-δ) δ →
    f (-δ) ∈ e₃.symm '' medialContacts P x → f δ ∈ e₃.symm '' medialContacts P x →
    g (-δ) < g δ ∧
    signedSupportChart x s '' medialNearArc hp hx hy hproper = Complex.ofReal '' Ioo (g (-δ)) (g δ) ∧
    signedSupportChart x s '' medialContacts P x = {(g (-δ):ℂ),(g δ:ℂ)} := by
  intro f g hN hL hU
  let N := medialNearArc hp hx hy hproper
  let J := signedSupportChart x s
  have hr := clearance_pos hp.1 hproper hx.1
  have hspan : -δ < δ := by linarith [hδ.1]
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hmiss : e₃.symm s ∉ f '' Icc (-δ) δ := by
    intro h
    have h' : e₃.symm s ∈ closure (e₃.symm '' N) := by
      rw [show e₃.symm '' N = f '' Ioo (-δ) δ from hN]
      apply image_closure_subset_closure_image hf
      rwa [closure_Ioo hspan.ne]
    have hh := image_closure_subset_closure_image e₃.continuous (mem_image_of_mem e₃ h')
    have he : (e₃ : ℂ → Plane) ∘ (e₃.symm : Plane → ℂ) = id :=
      funext fun w => e₃.apply_symm_apply w
    rw [e₃.apply_symm_apply,← image_comp,he,image_id] at hh
    exact hsN hh
  have hR : ‖m-e₃.symm x‖ = clearance P x := by
    rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hsR := chart_norm_radius₂ hs.1
  have hmono := bishopMobius_re_strictMonoOn_rotated_gap (hR ▸ hr) (hsR.trans hR.symm) hmiss
  have hgc : ContinuousOn g (Icc (-δ) δ) := by
    intro t ht
    exact (Complex.continuous_re.continuousAt.comp
      ((hasDerivAt_bishopMobius (fun h => hmiss ⟨t,ht,h⟩)).continuousAt.comp hf.continuousAt)).continuousWithinAt
  have hab := hmono (left_mem_Icc.mpr hspan.le) (right_mem_Icc.mpr hspan.le) hspan
  have himage : g '' Ioo (-δ) δ = Ioo (g (-δ)) (g δ) :=
    hgc.image_Ioo_of_strictMonoOn hspan.le hmono
  have hreal {w : Plane} (hw : w ∈ sphere x (clearance P x)) (hne : w ≠ s) : J w = ((J w).re:ℂ) := by
    have hi : (J w).im = 0 := by
      change (bishopMobius (e₃.symm x) (e₃.symm s) (e₃.symm w)).im = 0
      apply (bishopMobius_im_eq_zero_iff (fun h => hne (e₃.symm.injective h))).mpr
      rw [hsR,← dist_eq_norm,e₃.symm.isometry.dist_eq]
      exact mem_sphere.mp hw
    exact Complex.ext (by simp only [Complex.ofReal_re]) (by simpa only [Complex.ofReal_im] using hi)
  have hgap : J '' N = Complex.ofReal '' Ioo (g (-δ)) (g δ) := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨t,ht,he⟩ := hN ▸ mem_image_of_mem e₃.symm hw
      have hwS := ((nearArc_component_data₂ hp hx hy hproper).2.2 hw).1
      have hwn : w ≠ s := fun he' => hsN (subset_closure (he' ▸ hw))
      have hgr : g t = (J w).re := by simp only [g,he,J,signedSupportChart]
      refine ⟨g t, himage ▸ mem_image_of_mem g ht,?_⟩
      rw [hgr]; exact (hreal hwS hwn).symm
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨t,ht,he⟩ := himage.symm ▸ hv
      obtain ⟨w,hw,hwf⟩ := hN.symm ▸ mem_image_of_mem f ht
      have hwS := ((nearArc_component_data₂ hp hx hy hproper).2.2 hw).1
      have hwn : w ≠ s := fun he' => hsN (subset_closure (he' ▸ hw))
      refine ⟨w,hw,?_⟩
      rw [hreal hwS hwn]
      apply congrArg Complex.ofReal
      change (bishopMobius (e₃.symm x) (e₃.symm s) (e₃.symm w)).re = v
      rw [hwf]; exact he
  obtain ⟨A,hA,hAf⟩ := hL
  obtain ⟨B,hB,hBf⟩ := hU
  have hAs : A ≠ s := by
    intro h
    exact hmiss ⟨-δ,left_mem_Icc.mpr hspan.le,hAf.symm.trans (congrArg e₃.symm h)⟩
  have hBs : B ≠ s := by
    intro h
    exact hmiss ⟨δ,right_mem_Icc.mpr hspan.le,hBf.symm.trans (congrArg e₃.symm h)⟩
  have hJA : J A = (g (-δ):ℂ) := by
    rw [hreal hA.2 hAs]
    change ((bishopMobius (e₃.symm x) (e₃.symm s) (e₃.symm A)).re:ℂ) = _
    rw [hAf]
  have hJB : J B = (g δ:ℂ) := by
    rw [hreal hB.2 hBs]
    change ((bishopMobius (e₃.symm x) (e₃.symm s) (e₃.symm B)).re:ℂ) = _
    rw [hBf]
  have hAB : A ≠ B := by
    intro he
    have hh := hJA.symm.trans ((congrArg J he).trans hJB)
    exact hab.ne (Complex.ofReal_injective hh)
  obtain ⟨p,q,hpq⟩ := hpair
  have hc := eq_pair_of_two_mem₃ hpq hA hB hAB
  refine ⟨hab,hgap,?_⟩
  change J '' medialContacts P x = _
  rw [hc,image_insert_eq,image_singleton,hJA,hJB]

/-- Active centers have two contacts. This uses the actual level recursion. -/
theorem RegularMedialStoppingTree.active_pair₃ {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    ∃ A B : Plane, A ≠ B ∧ medialContacts P x.val = {A,B} := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨p,hp₀,hpx⟩ := mem_iUnion₂.mp hn
  exact ((T.child_spec ⟨p,(T.level_spec n).2.1 hp₀⟩).2.1 x.val hpx).2.2.1

/-- Exact chart data using the actual branch pole, with its rotation
retained for invoking child_visible_below_top. -/
theorem RegularMedialStoppingTree.exists_signedChart₃ {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val)
    (y : ↥(medialAxis P \ {x.val})) (hout : OutwardMedialStep P T.root.val x.val y.val)
    {σ : Curve} (hσ : σ ∈ T.cuts x) :
    ∃ L : SignedGapChart₂ hp hproper x.property.1 y.property α σ,
      L.pole = T.pole ⟨x.val,x.property.1⟩ (medialBranchOf y) := by
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  let s := T.pole X (medialBranchOf y)
  have hs := T.pole_spec X (medialBranchOf y)
  have hsN := hs.notMem_closed_nearArc hp X.property hproper y
  obtain ⟨m,hm,δ,hδ,hN,hL,hU,hcut⟩ := T.active_top_cut hα hαπ hx y hout
  obtain ⟨A,B,_,hpair⟩ := T.active_pair₃ hx
  obtain ⟨hab,hgap,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property y.property hs.1 hsN
    ⟨A,B,hpair⟩ hm hδ hN hL hU
  exact ⟨⟨s,hs.1,fun h => hsN (subset_closure h),_,_,hab,hgap,hcontacts,hcut σ hσ⟩,rfl⟩

/-- If two free arcs are drawn in the SAME pole chart and both endpoint
sets are the same, their ordered intervals and hence the arcs coincide. -/
theorem ordered_real_pair_eq₃ {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (h : ({(a:ℂ),(b:ℂ)} : Set ℂ) = {(c:ℂ),(d:ℂ)}) : a = c ∧ b = d := by
  have ha : (a:ℂ) ∈ ({(c:ℂ),(d:ℂ)} : Set ℂ) := by rw [← h]; simp
  have hb : (b:ℂ) ∈ ({(c:ℂ),(d:ℂ)} : Set ℂ) := by rw [← h]; simp
  simp only [mem_insert_iff,mem_singleton_iff] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · have ha' : a = c := Complex.ofReal_injective ha
    have hb' : b = c := Complex.ofReal_injective hb
    exfalso
    linarith only [hab,ha',hb']
  · exact ⟨Complex.ofReal_injective ha,Complex.ofReal_injective hb⟩
  · have ha' : a = d := Complex.ofReal_injective ha
    have hb' : b = c := Complex.ofReal_injective hb
    exfalso
    linarith only [hab,hcd,ha',hb']
  · have ha' : a = d := Complex.ofReal_injective ha
    have hb' : b = d := Complex.ofReal_injective hb
    exfalso
    linarith only [hab,ha',hb']

/-- At a two-contact stop every outward representative belongs to the
same punctured medial branch. Use a pole on the INCOMING free arc,
which simultaneously avoids both outgoing closed free arcs. -/
theorem JordanPolygon.outward_branch_unique₃ {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {x r y z : Plane} (hx : x ∈ medialAxis P)
    (hr : r ∈ medialAxis P \ {x}) (hy : OutwardMedialStep P r x y)
    (hz : OutwardMedialStep P r x z) (hpair : ∃ A B : Plane, medialContacts P x = {A,B}) :
    z ∈ connectedComponentIn (medialAxis P \ {x}) y := by
  obtain ⟨s,hsN⟩ := (nearArc_component_data₂ hp hx hr hproper).1
  have hs := (sphere_inter_eq_sdiff_medialContacts hp.1
    (clearance_pos hp.1 hproper hx.1)).symm ▸ (nearArc_component_data₂ hp hx hr hproper).2.2 hsN
  have hsy := fun h => disjoint_left.mp (hp.nearArc_disjoint_closure_other hx hr hy.1 hproper hy.2) hsN h
  have hsz := fun h => disjoint_left.mp (hp.nearArc_disjoint_closure_other hx hr hz.1 hproper hz.2) hsN h
  obtain ⟨m,hm,δ,hδ,hNy,hLy,hUy,_,_⟩ := exists_medialNearArc_rotation hp hx hy.1 hproper
  obtain ⟨n,hn,ε,hε,hNz,hLz,hUz,_,_⟩ := exists_medialNearArc_rotation hp hx hz.1 hproper
  obtain ⟨hab,hgapY,hcontactsY⟩ := rotatedGap_exact_images₃ hp hproper hx hy.1 hs hsy hpair hm hδ hNy hLy hUy
  obtain ⟨hcd,hgapZ,hcontactsZ⟩ := rotatedGap_exact_images₃ hp hproper hx hz.1 hs hsz hpair hn hε hNz hLz hUz
  obtain ⟨heA,heB⟩ := ordered_real_pair_eq₃ hab hcd (hcontactsY.symm.trans hcontactsZ)
  have he : signedSupportChart x s '' medialNearArc hp hx hy.1 hproper =
      signedSupportChart x s '' medialNearArc hp hx hz.1 hproper := by
    rw [hgapY,hgapZ,heA,heB]
  apply (medialNearArc_eq_iff_puncturedMedialComponent hp hx hy.1 hz.1 hproper).mp
  ext w
  constructor
  · intro hw
    obtain ⟨v,hv,hvw⟩ := he ▸ mem_image_of_mem (signedSupportChart x s) hw
    have hvw' := chart_inj_off₂ (clearance_pos hp.1 hproper hx.1) hs.1
      (fun h => hsz (subset_closure (by simpa only [h] using hv))) (fun h => hsy (subset_closure (by simpa only [h] using hw))) hvw
    exact hvw' ▸ hv
  · intro hw
    obtain ⟨v,hv,hvw⟩ := he.symm ▸ mem_image_of_mem (signedSupportChart x s) hw
    have hvw' := chart_inj_off₂ (clearance_pos hp.1 hproper hx.1) hs.1
      (fun h => hsy (subset_closure (by simpa only [h] using hv))) (fun h => hsz (subset_closure (by simpa only [h] using hw))) hvw
    exact hvw' ▸ hv
end
end Mo510489
