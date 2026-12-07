import Mo510489.BishopFarArcSignContinuation

/-! Round 6. Seed the audited sign-continuation theorem from actual
medial paths. Candidate source, not kernel-checked in this environment. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₆ := Complex.orthonormalBasisOneI.repr

/-- A disk containing a+i but not a, with a real, has center above height 1/2. -/
theorem diskCenter_im_gt_half₆ {a C : ℂ} {R : ℝ} (ha : a.im = 0) (hR : 0 < R)
    (hin : a + I ∈ ball C R) (hout : a ∉ ball C R) : 1/2 < C.im := by
  have h₁ := (sq_lt_sq₀ dist_nonneg hR.le).mpr (mem_ball.mp hin)
  have hout' : R ≤ dist a C := le_of_not_gt (fun h => hout (mem_ball.mpr h))
  have h₂ := (sq_le_sq₀ hR.le dist_nonneg).mpr hout'
  rw [dist_eq_norm,Complex.sq_norm] at h₁ h₂
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.I_re,Complex.I_im,ha,add_zero,zero_add] at h₁ h₂
  nlinarith only [h₁,h₂]

/-- Frontier points have nonpositive imaginary coordinate in a support chart. -/
theorem frontier_chart_im_nonpos₆ {P : Set Plane} (hp : JordanPolygon P)
    {x q w : Plane} (hq : q ∈ sphere x (clearance P x)) (hw : w ∈ frontier P) :
    (signedSupportChart x q w).im ≤ 0 := by
  have hwP : w ∉ P := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hw h
  have hd : clearance P x ≤ dist w x := le_of_not_gt (fun h => hwP (ball_clearance_subset P x (mem_ball.mpr h)))
  have hd' : ‖e₆.symm q - e₆.symm x‖ ≤ ‖e₆.symm w - e₆.symm x‖ := by
    rw [chart_norm_radius₂ hq,← dist_eq_norm,e₆.symm.isometry.dist_eq]
    exact hd
  unfold signedSupportChart
  rw [bishopMobius_im]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hd')) (sq_nonneg _)

/-- Produce a negative seed without imposing a direction assumption. The
near-root disk need only contain one chosen interior point of the parent. -/
theorem farArc_seed_of_near_disks₆ {P : Set Plane} (hp : JordanPolygon P)
    {x q : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hq : q ∈ sphere x (clearance P x) ∩ P) (S : Set ↥(medialAxis P \ {x}))
    (hsafe : ∀ t : S, q ∉ closedBall t.val.val (clearance P t.val.val))
    (hnear : ∀ v ∈ ball x (clearance P x), ∃ t : S, v ∈ ball t.val.val (clearance P t.val.val)) :
    ∃ t : S, ∃ w ∈ rootMedialFarArc hp hx hproper t.val,
      (signedSupportChart x q w - bishopDiskCenter (e₆.symm x) (e₆.symm q)
        (e₆.symm t.val.val) (clearance P t.val.val)).im < 0 := by
  obtain ⟨A,hA⟩ := medialContacts_nonempty hproper hx.1
  have hAP : A ∉ P := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hA.1 h
  have hAq : A ≠ q := fun h => hAP (h.symm ▸ hq.2)
  have ha : (signedSupportChart x q A).im = 0 := by
    unfold signedSupportChart
    apply (bishopMobius_im_eq_zero_iff (e₆.symm.injective.ne hAq)).mpr
    rw [chart_norm_radius₂ hq.1,chart_norm_radius₂ hA.2]
  let a := signedSupportChart x q A
  have hapos : 0 < (a + I).im := by simp only [Complex.add_im,Complex.I_im]; change 0 < (signedSupportChart x q A).im + 1; rw [ha]; norm_num
  have hqx := chart_pole_ne_center₂ (clearance_pos hp.1 hproper hx.1) hq.1
  obtain ⟨v,hv,hJv⟩ : a + I ∈ bishopMobius (e₆.symm x) (e₆.symm q) '' ball (e₆.symm x) ‖e₆.symm q-e₆.symm x‖ :=
    (bishopMobius_image_ball hqx).symm ▸ hapos
  have hvx : e₆ v ∈ ball x (clearance P x) := by
    have hh := mem_ball.mp hv
    rw [chart_norm_radius₂ hq.1] at hh
    apply mem_ball.mpr
    calc
      dist (e₆ v) x = dist (e₆ v) (e₆ (e₆.symm x)) := by rw [e₆.apply_symm_apply]
      _ = dist v (e₆.symm x) := e₆.isometry.dist_eq _ _
      _ < clearance P x := hh
  obtain ⟨t,ht⟩ := hnear (e₆ v) hvx
  let z := t.val
  let C := bishopDiskCenter (e₆.symm x) (e₆.symm q) (e₆.symm z.val) (clearance P z.val)
  let R := bishopDiskRadius (e₆.symm x) (e₆.symm q) (e₆.symm z.val) (clearance P z.val)
  obtain ⟨hR,hD,_⟩ := normalized_closed_disk_bound hp hx hproper hq.1 z (hsafe t) le_rfl
  have hD' : signedSupportChart x q '' ball z.val (clearance P z.val) = ball C R := by
    change (bishopMobius (e₆.symm x) (e₆.symm q) ∘ e₆.symm) '' ball z.val (clearance P z.val) = _
    rw [image_comp]
    exact hD
  have hvin : a + I ∈ ball C R := by
    rw [← hD']
    refine ⟨e₆ v,ht,?_⟩
    unfold signedSupportChart
    rw [e₆.symm_apply_apply]
    exact hJv
  have haout : a ∉ ball C R := by
    rw [← hD']
    rintro ⟨w,hw,he⟩
    have hwq : w ≠ q := fun h => hsafe t (h ▸ ball_subset_closedBall hw)
    have hew := chart_inj_off₂ (clearance_pos hp.1 hproper hx.1) hq.1 hwq hAq he
    exact hAP (hew ▸ ball_clearance_subset P z.val hw)
  have hC := diskCenter_im_gt_half₆ ha hR hvin haout
  obtain ⟨B,hB⟩ := medialContacts_nonempty hproper z.property.1.1
  refine ⟨t,B,contact_mem_rootMedialFarArc hp hx hproper z hB,?_⟩
  change (signedSupportChart x q B - C).im < 0
  rw [Complex.sub_im]
  linarith [frontier_chart_im_nonpos₆ hp hq.1 hB.1]

/-- The actual seed and the audited continuation imply a uniform lower
semicircle for the whole family. -/
theorem farArc_negative_of_near_disks₆ {P : Set Plane} (hp : JordanPolygon P)
    {x q : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hq : q ∈ sphere x (clearance P x) ∩ P) (S : Set ↥(medialAxis P \ {x})) (hS : IsPreconnected S)
    (hsafe : ∀ t : S, q ∉ closedBall t.val.val (clearance P t.val.val))
    (hsmall : ∀ t : S, rootFarArcSineMax hp hx hproper (e₆.symm q) t.val < 1)
    (hnear : ∀ v ∈ ball x (clearance P x), ∃ t : S, v ∈ ball t.val.val (clearance P t.val.val)) :
    ∀ t : S, ∀ w ∈ rootMedialFarArc hp hx hproper t.val,
      (signedSupportChart x q w - bishopDiskCenter (e₆.symm x) (e₆.symm q)
        (e₆.symm t.val.val) (clearance P t.val.val)).im < 0 := by
  exact farArc_sign_continuation₅ hp hx hproper hq.1 S hS hsafe hsmall
    (farArc_seed_of_near_disks₆ hp hx hproper hq S hsafe hnear)

/-- A nonconstant Lipschitz medial path starting at x supplies the near-disk
hypothesis; only the branch safety and angle estimates are needed on (0,N]. -/
theorem farArc_negative_on_path₆ {P : Set Plane} (hp : JordanPolygon P)
    {x q : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hq : q ∈ sphere x (clearance P x) ∩ P) {N : ℝ} (hN : 0 < N)
    {g : Curve} {K : ℝ≥0} (h₀ : g 0 = x) (hM : MapsTo g (Icc 0 N) (medialAxis P))
    (hLip : LipschitzOnWith K g (Icc 0 N)) (hInj : InjOn g (Icc 0 N))
    (hsafe : ∀ z : ↥(medialAxis P \ {x}), z.val ∈ g '' Ioc 0 N → q ∉ closedBall z.val (clearance P z.val))
    (hsmall : ∀ z : ↥(medialAxis P \ {x}), z.val ∈ g '' Ioc 0 N →
      rootFarArcSineMax hp hx hproper (e₆.symm q) z < 1) :
    ∀ z : ↥(medialAxis P \ {x}), z.val ∈ g '' Ioc 0 N → ∀ w ∈ rootMedialFarArc hp hx hproper z,
      (signedSupportChart x q w - bishopDiskCenter (e₆.symm x) (e₆.symm q)
        (e₆.symm z.val) (clearance P z.val)).im < 0 := by
  let I := Ioc (0:ℝ) N
  have hmem (t : I) : g t.val ∈ medialAxis P \ {x} := by
    have ht : t.val ∈ Icc 0 N := ⟨t.property.1.le,t.property.2⟩
    exact ⟨hM ht,fun h => t.property.1.ne (hInj ht ⟨le_rfl,hN.le⟩ (h.trans h₀.symm)).symm⟩
  let f (t : I) : ↥(medialAxis P \ {x}) := ⟨g t.val,hmem t⟩
  have hg : Continuous (fun t : I => g t.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hLip.continuousOn.mono (fun _ ht => ⟨ht.1.le,ht.2⟩))
  have hf : Continuous f := hg.subtype_mk hmem
  let S := range f
  have hS : IsPreconnected S := by
    let := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Ioc : IsPreconnected I)
    exact isPreconnected_range hf
  have himg (t : S) : t.val.val ∈ g '' Ioc 0 N := by
    obtain ⟨s,hs⟩ := t.property
    exact ⟨s.val,s.property,congrArg Subtype.val hs⟩
  have hnear : ∀ v ∈ ball x (clearance P x), ∃ t : S, v ∈ ball t.val.val (clearance P t.val.val) := by
    intro v hv
    let d := clearance P x - dist v x
    have hd : 0 < d := sub_pos.mpr (mem_ball.mp hv)
    let t := min N (d / (4*((K:ℝ)+1)))
    have ht : t ∈ I := ⟨lt_min hN (div_pos hd (by positivity)),min_le_left _ _⟩
    let s : I := ⟨t,ht⟩
    have ht' : t ∈ Icc 0 N := ⟨ht.1.le,ht.2⟩
    have hdist := hLip.dist_le_mul t ht' 0 ⟨le_rfl,hN.le⟩
    rw [h₀,Real.dist_eq,sub_zero,abs_of_pos ht.1] at hdist
    have htbound : t ≤ d / (4*((K:ℝ)+1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (show 0 < 4*((K:ℝ)+1) by positivity)).mp htbound
    have hdn : 0 ≤ dist (g t) x := dist_nonneg
    have hclose : 2 * dist (g t) x < d := by
      nlinarith only [hdist,hmul,ht.1,hd,hdn]
    have hr : clearance P x ≤ clearance P (g t) + dist x (g t) := infDist_le_infDist_add_dist
    refine ⟨⟨f s,mem_range_self s⟩,?_⟩
    change v ∈ ball (g t) (clearance P (g t))
    apply mem_ball.mpr
    have htri := dist_triangle v x (g t)
    rw [dist_comm x (g t)] at hr htri
    dsimp only [d] at hclose
    linarith only [hr,htri,hclose]
  intro z hz w hw
  obtain ⟨t,ht,he⟩ := hz
  let s : I := ⟨t,ht⟩
  have hzS : z ∈ S := ⟨s,Subtype.ext he⟩
  exact farArc_negative_of_near_disks₆ hp hx hproper hq S hS
    (fun t => hsafe t.val (himg t)) (fun t => hsmall t.val (himg t)) hnear ⟨z,hzS⟩ w hw

/-- Every positive path parameter stays in the punctured branch of its end. -/
theorem medial_path_same_branch₆ {P : Set Plane} {x : Plane} {z : ↥(medialAxis P \ {x})}
    {N : ℝ} {g : Curve} (h₀ : g 0 = x) (h₁ : g N = z.val)
    (hM : MapsTo g (Icc 0 N) (medialAxis P)) (hg : ContinuousOn g (Icc 0 N))
    (hi : InjOn g (Icc 0 N)) {v : ↥(medialAxis P \ {x})} (hv : v.val ∈ g '' Ioc 0 N) :
    v.val ∈ (medialBranchOf z).val := by
  obtain ⟨s,hs,he⟩ := hv
  apply (isPreconnected_Icc.image g (hg.mono (Icc_subset_Icc_left hs.1.le))).subset_connectedComponentIn
    ⟨N,⟨hs.2,le_rfl⟩,h₁⟩ _ ⟨s,⟨le_rfl,hs.2⟩,he⟩
  rintro _ ⟨t,ht,rfl⟩
  have ht' : t ∈ Icc 0 N := ⟨hs.1.le.trans ht.1,ht.2⟩
  exact ⟨hM ht',fun hh => (hs.1.trans_le ht.1).ne (hi ⟨le_rfl,hs.1.le.trans hs.2⟩ ht' (h₀.trans hh.symm))⟩

/-- Construct the path inside the uncut subtree, rather than postulating that
an arbitrary path cannot meet a child. Tree separation certifies avoidance. -/
theorem RegularMedialStoppingTree.exists_uncut_medial_path₆ {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (x : medialAxis P) (z : ↥(medialAxis P \ {x.val}))
    (hu : z.val ∈ uncutMedialSubtree P x.val (T.child x.val)) :
    ∃ N : ℝ, 0 < N ∧ ∃ (g : Curve) (K : ℝ≥0), g 0 = x.val ∧ g N = z.val ∧
      MapsTo g (Icc 0 N) (uncutMedialSubtree P x.val (T.child x.val)) ∧
      LipschitzOnWith K g (Icc 0 N) ∧ InjOn g (Icc 0 N) := by
  classical
  obtain ⟨n,hn,g,K,h₀,h₁,hM,hLip,hInj,_⟩ := hp.exists_simple_quadratic_medial_path x.property z.property.1 (Ne.symm z.property.2)
  obtain ⟨E,hE,_,hV,_⟩ := hp.exists_medialAxis_tree {x.val,z.val}
  let r : E.Vertex := ⟨x.val,hV _ (by simp) x.property⟩
  let v : E.Vertex := ⟨z.val,hV _ (by simp) z.property.1⟩
  obtain ⟨p,hp'⟩ := hE.connected.exists_isPath r v
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have htrace := hp.medial_path_image_eq_walkImage hE (r := r) (z := v) x.property hp' hN.le hLip.continuousOn hInj hM h₀ h₁
  have hsub : g '' Icc 0 (n:ℝ) ⊆ medialAxis P \ T.child x.val := by
    intro w hw
    refine ⟨hM.image_subset hw,?_⟩
    intro hc
    have hne : x.val ≠ w := Ne.symm ((T.child_spec x).2.1 w hc).1.1.2
    have hsep := E.walkImage_point_separates subset_closure hE
      (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) x.property hp' (htrace ▸ hw) hne
    exact hsep (connectedComponentIn_mono x.val (sdiff_subset_sdiff_right (singleton_subset_iff.mpr hc)) hu)
  refine ⟨n,hN,g,K,h₀,h₁,?_,hLip,hInj⟩
  intro t ht
  exact (isPreconnected_Icc.image g hLip.continuousOn).subset_connectedComponentIn
    ⟨0,⟨le_rfl,hN.le⟩,h₀⟩ hsub (mem_image_of_mem g ht)

/-- No seed hypothesis remains for any actual outward uncut disk, including
branches without a stopping child. -/
theorem RegularMedialStoppingTree.uncut_farArc_lower₆ {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hhi : hi ≤ 1/2) (x : medialAxis P) (z : ↥(medialAxis P \ {x.val}))
    (hout : OutwardMedialStep P T.root.val x.val z.val)
    (hu : z.val ∈ uncutMedialSubtree P x.val (T.child x.val)) :
    let q := T.pole x (medialBranchOf z)
    ∀ w ∈ rootMedialFarArc hp x.property hproper z,
      (signedSupportChart x.val q w - bishopDiskCenter (e₆.symm x.val) (e₆.symm q)
        (e₆.symm z.val) (clearance P z.val)).im < 0 := by
  intro q
  obtain ⟨N,hN,g,K,h₀,h₁,hU,hLip,hInj⟩ := T.exists_uncut_medial_path₆ x z hu
  have hM : MapsTo g (Icc 0 N) (medialAxis P) := fun t ht => (connectedComponentIn_subset _ _ (hU ht)).1
  have hbranch (v : ↥(medialAxis P \ {x.val})) (hv : v.val ∈ g '' Ioc 0 N) : v.val ∈ (medialBranchOf z).val :=
    medial_path_same_branch₆ h₀ h₁ hM hLip.continuousOn hInj hv
  have hs := T.pole_spec x (medialBranchOf z)
  have hsafe (v : ↥(medialAxis P \ {x.val})) (hv : v.val ∈ g '' Ioc 0 N) := hs.2 v (hbranch v hv)
  have hsmall (v : ↥(medialAxis P \ {x.val})) (hv : v.val ∈ g '' Ioc 0 N) :
      rootFarArcSineMax hp x.property hproper (e₆.symm q) v < 1 := by
    have hvo : OutwardMedialStep P T.root.val x.val v.val := by
      refine ⟨v.property,?_⟩
      intro h
      apply hout.2
      rw [connectedComponentIn_eq h,← connectedComponentIn_eq (hbranch v hv)]
      exact mem_connectedComponentIn z.property
    have hbv : v.val ∈ (medialBranchOf z).val := hbranch v hv
    obtain ⟨t,ht,he⟩ := hv
    have hvU : v.val ∈ uncutMedialSubtree P x.val (T.child x.val) := he ▸ hU ⟨ht.1.le,ht.2⟩
    have hc := (T.controlled_uncut_branch hhi x (medialBranchOf z) v hbv hvo hvU).1
    exact hc.trans ((T.threshold_bounds x).2.trans_le (hhi.trans (by norm_num)))
  exact farArc_negative_on_path₆ hp x.property hproper hs.1 hN h₀ hM hLip hInj hsafe hsmall z ⟨N,⟨hN,le_rfl⟩,h₁⟩

/-- Actual stopping children also have lower far arcs, including the threshold
endpoint. The same pole is used on the entire path. -/
theorem RegularMedialStoppingTree.child_farArc_lower₆ {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hhi : hi ≤ 1/2) (x : medialAxis P) (z : ↥(medialAxis P \ {x.val}))
    (hz : z.val ∈ T.child x.val) :
    let q := T.pole x (medialBranchOf z)
    ∀ w ∈ rootMedialFarArc hp x.property hproper z,
      (signedSupportChart x.val q w - bishopDiskCenter (e₆.symm x.val) (e₆.symm q)
        (e₆.symm z.val) (clearance P z.val)).im < 0 := by
  intro q
  obtain ⟨n,hn,g,K,h₀,h₁,hM,hLip,hInj,_⟩ := hp.exists_simple_quadratic_medial_path x.property z.property.1 (Ne.symm z.property.2)
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hs := T.pole_spec x (medialBranchOf z)
  have hsafe (v : ↥(medialAxis P \ {x.val})) (hv : v.val ∈ g '' Ioc 0 (n:ℝ)) :=
    hs.2 v (medial_path_same_branch₆ h₀ h₁ hM hLip.continuousOn hInj hv)
  have hsmall (v : ↥(medialAxis P \ {x.val})) (hv : v.val ∈ g '' Ioc 0 (n:ℝ)) :
      rootFarArcSineMax hp x.property hproper (e₆.symm q) v < 1 := by
    obtain ⟨t,ht,he⟩ := hv
    rcases lt_or_eq_of_le ht.2 with hlt|heq
    · obtain ⟨v',hv',_,hangle,_⟩ := T.controlled_prefix_to_child hhi x z hz hN.le h₀ h₁ hLip.continuousOn hInj hM ⟨ht.1,hlt⟩
      have hvv : v' = v := Subtype.ext (hv'.trans he)
      rw [hvv] at hangle
      exact hangle.trans ((T.threshold_bounds x).2.trans_le (hhi.trans (by norm_num)))
    · have hvz : v = z := Subtype.ext (he.symm.trans (heq ▸ h₁))
      subst v
      have he' := (T.controlled_child_endpoint hhi x z hz).1
      rw [he']
      exact (T.threshold_bounds x).2.trans_le (hhi.trans (by norm_num))
  exact farArc_negative_on_path₆ hp x.property hproper hs.1 hN h₀ hM hLip hInj hsafe hsmall z ⟨n,⟨hN,le_rfl⟩,h₁⟩

end
end Mo510489
