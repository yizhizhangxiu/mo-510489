import Mo510489.BishopBentPoleInvariance

/-! # Circular barriers for an ancestor cut in its outgoing branch chart -/

namespace Mo510489

open Set Metric Complex
open OMA.S_mo_510489

noncomputable section

/-- When the disks overlap, even a boundary contact of the second closed
disk on the first circle lies on the closure of the initial near arc. -/
theorem rootCircle_closedDisk_subset_closed_nearArc {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hover : dist x y < clearance P x + clearance P y) :
    sphere x (clearance P x) ∩ closedBall y (clearance P y) ⊆
      closure (medialNearArc hp hx hy hproper) := by
  have hne : x ≠ y := fun he => hy.2 he.symm
  obtain ⟨h₁,h₂⟩ := medialDisk_strict_radius_bounds hp.1 hproper hx hy.1 hne
  rw [← closure_sphere_inter_ball (clearance_pos hp.1 hproper hx.1)
    (clearance_pos hp.1 hproper hy.1.1) hne hover h₂ h₁]
  exact closure_mono (fun t ht => mem_medialNearArc_of_mem_closedBall hp hx hy hproper
    (ball_clearance_subset P y ht.2) ht.1 (ball_subset_closedBall ht.2))

/-- Two circular model arcs over nested intervals, with the inner angle
strictly smaller, cannot share any point in the upper half-plane. -/
theorem disjoint_halfPlaneBentArc_images {a b c d α β : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hβ : 0 < β) (hβα : β < α)
    (hαπ : α < Real.pi/2) :
    Disjoint (halfPlaneBentArc a b α '' Ioo (0 : ℝ) 1) (halfPlaneBentArc c d β '' Ioo 0 1) := by
  apply disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  exact (halfPlaneBentArc_im_lt_of_subinterval_of_angle_lt hac hcd hdb hβ hβα hαπ ht hs
    (congrArg Complex.re he)).ne (congrArg Complex.im he)

/-- Locate both real intercepts of a descendant circle in the actual
interval of the top edge, without assuming they are interior domain points. -/
theorem closedDisk_root_intercept_in_top_interval {P : Set Plane} (hp : JordanPolygon P)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hover : dist x y < clearance P x+clearance P y)
    (hs : s ∈ sphere x (clearance P x)) (hsN : s ∉ closure (medialNearArc hp hx hy hproper)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ m ∈ sphere (e x) (clearance P x), ∀ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let g := fun t => (bishopMobius (e x) (e s) (f t)).re
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-δ) δ →
      ∀ w ∈ sphere x (clearance P x) ∩ closedBall y (clearance P y),
        diskPoleCoordinate x s w ∈ Icc (g (-δ)) (g δ) := by
  intro e m hm δ hδ f g hN w hw
  let N := medialNearArc hp hx hy hproper
  have hr := clearance_pos hp.1 hproper hx.1
  have hspan : -δ < δ := by linarith [hδ.1]
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hcl : closure (e '' N) = f '' Icc (-δ) δ := by
    rw [show e '' N = f '' Ioo (-δ) δ from hN]
    exact le_antisymm (closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hf).isClosed)
      (by rw [← closure_Ioo hspan.ne]; exact image_closure_subset_closure_image hf)
  have hmiss : e s ∉ f '' Icc (-δ) δ := by
    rw [← hcl]
    intro h
    have h' := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm h)
    rw [e.symm_apply_apply,← image_comp,e.symm_comp_self,image_id] at h'
    exact hsN h'
  have hR : ‖m-e x‖ = clearance P x := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hsr : ‖e s-e x‖ = clearance P x := by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hs
  have hmono := (bishopMobius_re_strictMonoOn_rotated_gap (hR ▸ hr) (hsr.trans hR.symm) hmiss).monotoneOn
  have hw' := rootCircle_closedDisk_subset_closed_nearArc hp hx hy hproper hover hw
  obtain ⟨t,ht,he⟩ := hcl ▸ image_closure_subset_closure_image e.continuous (mem_image_of_mem e hw')
  change (bishopMobius (e x) (e s) (e w)).re ∈ _
  rw [← he]
  exact ⟨hmono (left_mem_Icc.mpr hspan.le) ht ht.1,hmono ht (right_mem_Icc.mpr hspan.le) ht.2⟩

/-- If the upper part of the descendant cut is the arc over its two real
intercepts with a smaller crossing angle, it misses the actual top edge.
Only the two intersecting support disks enter the hypotheses. -/
theorem disjoint_topCut_of_smaller_crossing_angle {P : Set Plane} (hp : JordanPolygon P)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hs : s ∈ sphere x (clearance P x))
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hover : dist x y < clearance P x+clearance P y)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hαπ : α < Real.pi/2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : Plane => bishopMobius (e x) (e s) (e w)
    ∀ m ∈ sphere (e x) (clearance P x), ∀ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let a := (bishopMobius (e x) (e s) (f (-δ))).re
      let b := (bishopMobius (e x) (e s) (f δ)).re
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-δ) δ →
      ∀ (σ τ : Curve) (c d : ℝ), c < d →
      cutInterior σ = cutInterior (planeBentCrosscut (e x) (e s) a b α) →
      (∀ t ∈ ({c,d} : Set ℝ), ∃ w ∈ sphere x (clearance P x) ∩ closedBall y (clearance P y),
        diskPoleCoordinate x s w = t) →
      (∀ w ∈ cutInterior τ, 0 < (M w).im → M w ∈ halfPlaneBentArc c d β '' Ioo 0 1) →
      Disjoint (cutInterior σ) (cutInterior τ) := by
  intro e M m hm δ hδ f a b hnear σ τ c d hcd hσ hends hτ
  obtain ⟨w,hw,he⟩ := hends c (mem_insert _ _)
  obtain ⟨v,hv,he'⟩ := hends d (mem_insert_of_mem _ rfl)
  have hc := closedDisk_root_intercept_in_top_interval hp hx hy hproper hover hs hsN
    m hm δ hδ hnear w hw
  have hd := closedDisk_root_intercept_in_top_interval hp hx hy hproper hover hs hsN
    m hm δ hδ hnear v hv
  rw [he] at hc
  rw [he'] at hd
  have hab : a < b := hc.1.trans_lt (hcd.trans_le hd.2)
  have hS : e s ≠ e x := by
    apply e.injective.ne
    intro he
    have h := mem_sphere.mp hs
    rw [he,dist_self] at h
    exact (clearance_pos hp.1 hproper hx.1).ne' h.symm
  apply disjoint_left.mpr
  intro z hz hzt
  rw [hσ] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  let u := halfPlaneBentArc a b α t
  have him := halfPlaneBentArc_im_pos hab (hβ.trans hβα) hαπ ht
  have hreg : u ≠ -I := by intro h; change 0 < u.im at him; rw [h] at him; norm_num at him
  have hM : M (planeBentCrosscut (e x) (e s) a b α t) = u := by
    change bishopMobius _ _ (e (e.symm _)) = u
    rw [e.apply_symm_apply]
    exact bishopMobius_bishopMobiusInverse hS hreg
  have hh := hτ _ hzt (hM ▸ him)
  rw [hM] at hh
  exact disjoint_left.mp (disjoint_halfPlaneBentArc_images hc.1 hcd hd.2 hβ hβα hαπ)
    (mem_image_of_mem _ ht) hh

/-- For an injective continuous arc with endpoints on or below the real
axis, any excursion into the upper half-plane realizes both real intercepts
of its model supporting circle. This uses continuity of the whole cut. -/
private theorem real_intercepts_of_visible_circle_arc {g : ℝ → ℂ} {c d β : ℝ}
    (hcd : c < d) (hβ : 0 < β) (hβπ : β < Real.pi/2)
    (hc : ContinuousOn g interval) (hinj : InjOn g interval)
    (h₀ : (g 0).im ≤ 0) (h₁ : (g 1).im ≤ 0)
    (hsphere : MapsTo g interval (sphere (halfPlaneArcCenter c d β) (arcRadius c d β)))
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hpos : 0 < (g t).im) :
    ∀ r ∈ ({c,d} : Set ℝ), ∃ u ∈ interval, g u = (r : ℂ) := by
  let f := fun t => (g t).im
  have hf : ContinuousOn f interval := Complex.continuous_im.comp_continuousOn hc
  have hleft : Icc 0 t ⊆ interval := fun _ hs => ⟨hs.1,hs.2.trans ht.2.le⟩
  have hright : Icc t 1 ⊆ interval := fun _ hs => ⟨ht.1.le.trans hs.1,hs.2⟩
  obtain ⟨u,hu,heu⟩ := intermediate_value_Icc ht.1.le (hf.mono hleft)
    (show (0 : ℝ) ∈ Icc (f 0) (f t) from ⟨h₀,hpos.le⟩)
  obtain ⟨v,hv,hev⟩ := intermediate_value_Icc' ht.2.le (hf.mono hright)
    (show (0 : ℝ) ∈ Icc (f 1) (f t) from ⟨h₁,hpos.le⟩)
  have hune : u ≠ v := by
    intro he
    have hut := le_antisymm hu.2 (he ▸ hv.1)
    exact hpos.ne' (hut ▸ heu)
  have hU := (halfPlaneArcCircle_real_or_visible hcd hβ hβπ (hsphere (hleft hu))).1 heu
  have hV := (halfPlaneArcCircle_real_or_visible hcd hβ hβπ (hsphere (hright hv))).1 hev
  have hUV : (g u).re ≠ (g v).re := fun he =>
    hune (hinj (hleft hu) (hright hv) (Complex.ext he (heu.trans hev.symm)))
  have rep {i : ℝ} (hi : i ∈ interval) (hz : f i = 0) {r : ℝ} (he : (g i).re = r) :
      ∃ u ∈ interval, g u = (r : ℂ) := ⟨i,hi,Complex.ext he hz⟩
  rintro r (rfl|hr)
  · rcases hU with hu'|hu'
    · exact rep (hleft hu) heu hu'
    · rcases hV with hv'|hv'
      · exact rep (hright hv) hev hv'
      · exact (hUV (hu'.trans hv'.symm)).elim
  · obtain rfl : r = d := hr
    rcases hU with hu'|hu'
    · rcases hV with hv'|hv'
      · exact (hUV (hu'.trans hv'.symm)).elim
      · exact rep (hright hv) hev hv'
    · exact rep (hleft hu) heu hu'

/-- For an actual descendant crosscut, the entire separation conclusion
follows from one small-angle supporting-circle certificate in the ancestor
chart. The first and last real intersections and the upper model arc are
deduced inside this theorem. -/
theorem disjoint_topCut_of_descendant_circle {P : Set Plane} (hp : JordanPolygon P)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hs : s ∈ sphere x (clearance P x))
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hsafe : s ∉ closedBall y (clearance P y))
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hαπ : α < Real.pi/2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : Plane => bishopMobius (e x) (e s) (e w)
    ∀ m ∈ sphere (e x) (clearance P x), ∀ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let a := (bishopMobius (e x) (e s) (f (-δ))).re
      let b := (bishopMobius (e x) (e s) (f δ)).re
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-δ) δ →
      ∀ (σ τ : Curve) (c d : ℝ), c < d → IsCrosscut P τ →
      MapsTo τ interval (closedBall y (clearance P y)) →
      cutInterior σ = cutInterior (planeBentCrosscut (e x) (e s) a b α) →
      MapsTo (fun t => M (τ t)) interval (sphere (halfPlaneArcCenter c d β) (arcRadius c d β)) →
      Disjoint (cutInterior σ) (cutInterior τ) := by
  intro e M m hm δ hδ f a b hnear σ τ c d hcd hτ hball hσ hcircle
  let g := fun t => M (τ t)
  have hn (t : ℝ) (ht : t ∈ interval) : e (τ t) ≠ e s := fun he => hsafe (e.injective he ▸ hball ht)
  have hR : ‖e s-e x‖ = clearance P x := by
    rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hs
  have hqx := sub_ne_zero.mp (norm_pos_iff.mp (hR ▸ clearance_pos hp.1 hproper hx.1))
  have hecont : ContinuousOn (fun t => e (τ t)) interval := e.continuous.comp_continuousOn hτ.1
  have hMcont : ContinuousOn g interval := by
    intro t ht
    exact ContinuousAt.comp_continuousWithinAt (f := fun v : ℝ => e (τ v))
      (hasDerivAt_bishopMobius (x := e x) (hn t ht)).continuousAt (hecont t ht)
  have hMinj : InjOn g interval := by
    intro t ht u hu he
    have h := congrArg (bishopMobiusInverse (e x) (e s)) he
    change bishopMobiusInverse _ _ (bishopMobius _ _ (e (τ t))) =
      bishopMobiusInverse _ _ (bishopMobius _ _ (e (τ u))) at h
    rw [bishopMobiusInverse_bishopMobius hqx (hn t ht),bishopMobiusInverse_bishopMobius hqx (hn u hu)] at h
    exact hτ.2.1 ht hu (e.injective h)
  have hbelow {t : ℝ} (ht : t ∈ interval) (hfront : τ t ∈ frontier P) : (g t).im ≤ 0 := by
    by_contra! h
    have hlt := (bishopMobius_im_pos_iff (hn t ht)).mp h
    rw [hR,← dist_eq_norm,e.isometry.dist_eq] at hlt
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hfront
      (ball_clearance_subset P x (mem_ball.mpr hlt))
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hcl : f '' Icc (-δ) δ ⊆ closure (e '' medialNearArc hp hx hy hproper) := by
    rw [hnear,← closure_Ioo (show -δ ≠ δ by linarith [hδ.1])]
    exact image_closure_subset_closure_image hf
  have hmiss : e s ∉ f '' Icc (-δ) δ := by
    intro h
    have hh := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm (hcl h))
    rw [e.symm_apply_apply,← image_comp,e.symm_comp_self,image_id] at hh
    exact hsN hh
  have hmR : ‖m-e x‖ = clearance P x := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hspan : -δ < δ := by linarith [hδ.1]
  have hab : a < b := bishopMobius_re_strictMonoOn_rotated_gap
    (hmR ▸ clearance_pos hp.1 hproper hx.1) (hR.trans hmR.symm) hmiss
    (left_mem_Icc.mpr hspan.le) (right_mem_Icc.mpr hspan.le) hspan
  by_contra hfail
  obtain ⟨w,hw,hwt⟩ := not_disjoint_iff_nonempty_inter.mp hfail
  obtain ⟨t,ht,het⟩ := hwt
  obtain ⟨u,hu,heu⟩ := hσ ▸ hw
  have him := halfPlaneBentArc_im_pos hab (hβ.trans hβα) hαπ hu
  have hreg : halfPlaneBentArc a b α u ≠ -I := by intro he; rw [he] at him; norm_num at him
  have hM : g t = halfPlaneBentArc a b α u := by
    dsimp only [g]
    rw [het,← heu]
    change bishopMobius _ _ (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    exact bishopMobius_bishopMobiusInverse hqx hreg
  have hp₀ : (g 0).im ≤ 0 := hbelow (left_mem_Icc.mpr zero_le_one) hτ.2.2.1
  have hp₁ : (g 1).im ≤ 0 := hbelow (right_mem_Icc.mpr zero_le_one) hτ.2.2.2.1
  have hends := real_intercepts_of_visible_circle_arc hcd hβ (hβα.trans hαπ)
    hMcont hMinj hp₀ hp₁ hcircle ht (hM ▸ him)
  have hphys : τ t ∈ ball x (clearance P x) := by
    have hi := (bishopMobius_im_pos_iff (hn t (Ioo_subset_Icc_self ht))).mp (hM ▸ him)
    rwa [hR,← dist_eq_norm,e.isometry.dist_eq] at hi
  have hover : dist x y < clearance P x + clearance P y := by
    have hh := dist_triangle x (τ t) y
    rw [dist_comm x (τ t)] at hh
    exact hh.trans_lt (add_lt_add_of_lt_of_le (mem_ball.mp hphys) (mem_closedBall.mp (hball (Ioo_subset_Icc_self ht))))
  apply hfail
  apply disjoint_topCut_of_smaller_crossing_angle hp hx hy hproper hs hsN hover
    hβ hβα hαπ m hm δ hδ hnear σ τ c d hcd hσ
  · intro r hr
    obtain ⟨v,hv,he⟩ := hends r hr
    refine ⟨τ v,⟨?_,hball hv⟩,congrArg Complex.re he⟩
    rw [mem_sphere,← e.isometry.dist_eq,dist_eq_norm,← hR]
    exact (bishopMobius_im_eq_zero_iff (hn v hv)).mp (by change (g v).im = 0; rw [he]; rfl)
  · rintro _ ⟨t,ht,rfl⟩ him
    exact (halfPlaneArcCircle_real_or_visible hcd hβ (hβα.trans hαπ) (hcircle (Ioo_subset_Icc_self ht))).2 him

/-- No angle estimate is required when the ancestor and descendant
support disks are disjoint. -/
theorem disjoint_cuts_of_disjoint_support_disks {P : Set Plane} {x y : Plane}
    {σ τ : Curve} (hσ : cutInterior σ ⊆ ball x (clearance P x))
    (hτ : cutInterior τ ⊆ ball y (clearance P y)) (hd : clearance P x+clearance P y ≤ dist x y) :
    Disjoint (cutInterior σ) (cutInterior τ) := (ball_disjoint_ball hd).mono hσ hτ

end

end Mo510489
