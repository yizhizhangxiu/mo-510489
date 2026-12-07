import Mo510489.BishopRootDiskBridge

/-! R11: root sides avoid the whole protected root lens; distinct medial
branches have disjoint outward sides. All points outside the root lens and
its two cuts lie in some actual root branch side. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- Transport the reference outer bridge by the actual root chart. -/
theorem rootPhysical_outer_bridge₁₁ {x A B : Plane} {D : ℝ≥0} {t : ℝ}
    (hpoly : JordanPolygon P)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hr : 0 < clearance P x) (hA : A ∈ medialContacts P x)
    (hpair : medialContacts P x = {A,B})
    (H : IsRootLensComponentFor P (Real.tan α/2) x A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm x)) (e.symm A*I) t I))
    {w : Plane} (hw : w ∈ ball x (clearance P x)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm x)) (e.symm A*I) t I
    w ∉ M '' rootLens c → w ∉ cutUnion (rootLensCuts M c) →
    ∃ E : Set Plane, IsPreconnected E ∧ w ∈ E ∧ E ⊆ remainder P (rootLensCuts M c) ∧
      ∃ p ∈ E, p ∈ sphere x (clearance P x) ∩ P := by
  intro c M hW hcuts
  let X := e.symm x
  let A' := e.symm A
  let F (z : ℂ) := e (rootExplicitComplex X A' t z)
  have hnorm : ‖A'-X‖ = clearance P x := chart_norm_radius₂ hA.2
  have hnorm_pos : 0 < ‖A'-X‖ := by rw [hnorm]; exact hr
  have hAX : A' ≠ X := sub_ne_zero.mp (norm_ne_zero_iff.mp hnorm_pos.ne')
  have hw' : e.symm w ∈ ball X ‖A'-X‖ := by
    rw [mem_ball,hnorm]
    change dist (e.symm w) (e.symm x) < clearance P x
    rw [e.symm.isometry.dist_eq]
    exact mem_ball.mp hw
  obtain ⟨z,hz,hzw⟩ := rootExplicit_disk_preimage₁₁ hAX t hw'
  have hFM (v : ℂ) : F v = M (e v) := by simp only [F,M,X,A',fractionalLinearPlane,rootExplicitComplex,e.symm_apply_apply]
  have hFw : F z = w := by dsimp only [F]; rw [hzw,e.apply_symm_apply]
  have hzL : e z ∉ rootLens c := by
    intro h
    exact hW ⟨e z,h,(hFM z).symm.trans hFw⟩
  have hzC (u : Bool) : e z ∉ cutInterior (rootLensArc c u) := by
    rintro ⟨s,hs,he⟩
    exact hcuts (mem_iUnion₂.mpr ⟨M ∘ rootLensArc c u,mem_range_self u,
      ⟨s,hs,by change M (rootLensArc c u s)=w; rw [he,← hFM,hFw]⟩⟩)
  have hc : 0 < c := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num)
  obtain ⟨S,hS,hzS,hSD,hsh,p,hpS,hps⟩ := rootReference_outer_bridge₁₁ hc hz hzL hzC
  have hFc : ContinuousOn F (closedBall (1/2:ℂ) (1/2)) := by
    change ContinuousOn (fun z => e (rootExplicitComplex X A' t z)) _
    apply e.continuous.comp_continuousOn
    unfold rootExplicitComplex
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro v hv; exact rootExplicit_den_ne t hv
  have hFi : InjOn F (closedBall (1/2:ℂ) (1/2)) := by
    intro v hv u hu he
    exact rootExplicit_injOn₁₁ hAX t hv hu (e.injective he)
  have hFs (v : ℂ) (hv : v ∈ sphere (1/2:ℂ) (1/2)) : F v ∈ sphere x (clearance P x) := by
    have hh := rootExplicit_sphere₁₁ (X := X) (A := A') t hv
    rw [mem_sphere,hnorm] at hh
    rw [mem_sphere,← e.symm.isometry.dist_eq]
    simpa only [F,e.symm_apply_apply,X] using hh
  have hF0 : F 0 = A := by
    rw [hFM]
    have he := (H.1 true).2.1
    have h0 : rootLensArc (Real.tan α / 2) true 0 = 0 := (rootLensArc_start_end hc true).1
    simpa only [Function.comp_apply, h0, map_zero, M] using he
  have hF1 : F 1 = B := by
    rw [hFM]
    have he := (H.1 true).2.2
    have h1 : rootLensArc (Real.tan α / 2) true 1 = e (1:ℂ) := (rootLensArc_start_end hc true).2
    simpa only [Function.comp_apply, h1, M] using he
  have hzero : (0:ℂ) ∈ closedBall (1/2:ℂ) (1/2) := by
    have hh := rootLensArc_mem_closedDisk hc true (t := 0) (by norm_num [interval] : (0:ℝ) ∈ interval)
    rw [(rootLensArc_start_end hc true).1] at hh
    rw [mem_closedBall,← e.isometry.dist_eq,map_zero]
    exact mem_closedBall.mp hh
  have hone : (1:ℂ) ∈ closedBall (1/2:ℂ) (1/2) := by
    have hh := rootLensArc_mem_closedDisk hc true (t := 1) (by norm_num [interval] : (1:ℝ) ∈ interval)
    rw [(rootLensArc_start_end hc true).2] at hh
    rw [mem_closedBall,← e.isometry.dist_eq]
    exact mem_closedBall.mp hh
  have hFP (v : ℂ) (hv : v ∈ S) : F v ∈ P := by
    by_cases hi : v ∈ ball (1/2:ℂ) (1/2)
    · apply ball_clearance_subset P x
      have hh := rootExplicit_mem_ball hAX t hi
      rw [mem_ball,hnorm] at hh
      rw [mem_ball,← e.symm.isometry.dist_eq]
      simpa only [F,e.symm_apply_apply,X] using hh
    · have hs : v ∈ sphere (1/2:ℂ) (1/2) := mem_sphere.mpr (le_antisymm (mem_closedBall.mp (hSD hv)) (le_of_not_gt hi))
      have hfree : F v ∉ medialContacts P x := by
        rw [hpair]
        simp only [mem_insert_iff,mem_singleton_iff]
        rintro (he|he)
        · have h := hFi (hSD hv) hzero (he.trans hF0.symm)
          exact (hsh v hv).1.1.ne' (by simp [h])
        · have he' : F v = B := he
          have h := hFi (hSD hv) hone (he'.trans hF1.symm)
          exact (hsh v hv).1.2.ne (by simp [h])
      exact ((sphere_inter_eq_sdiff_medialContacts hpoly.1 hr).symm ▸ (show F v ∈ sphere x (clearance P x) \ medialContacts P x from ⟨hFs v hs,hfree⟩)).2
  refine ⟨F '' S,hS.image F (hFc.mono hSD),⟨z,hzS,hFw⟩,?_,F p,mem_image_of_mem F hpS,hFs p hps,hFP p hpS⟩
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨hFP v hv,?_⟩
  intro h
  obtain ⟨γ,hγ,s,hs,he⟩ := mem_iUnion₂.mp h
  obtain ⟨u,rfl⟩ := hγ
  let q := e.symm (rootLensArc c u s)
  have hq : q ∈ closedBall (1/2:ℂ) (1/2) := by
    rw [mem_closedBall,← e.isometry.dist_eq]
    simpa only [q,e.apply_symm_apply] using mem_closedBall.mp (rootLensArc_mem_closedDisk hc u (mem_Icc_of_Ioo hs))
  have he' : F q = F v := by
    rw [hFM]
    change M (e (e.symm (rootLensArc c u s))) = F v
    rw [e.apply_symm_apply]
    exact he
  have hqv := hFi hq (hSD hv) he'
  have hbad := (hsh v hv).2
  rw [← hqv] at hbad
  have hqre : q.re = s := by simp [q,rootLensArc]
  have hqim : |q.im| = circularCapHeight c s := by
    have hh : 0 ≤ circularCapHeight c s := capHeight_nonneg₅ hc (mem_Icc_of_Ioo hs)
    cases u <;> simp [q,rootLensArc,abs_of_nonneg hh]
  rw [hqre,hqim] at hbad
  exact (lt_irrefl _) hbad

/-- Root lens and both raw edges avoid every actual root outward side. -/
theorem RegularMedialStoppingTree.rootBranch_protected₁₁
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I))
    {z : T.StopNode} {σ : Curve} (L : SignedGapChart₂ hp hproper T.root.property z.property α σ) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
    Disjoint (M '' rootLens c ∪ cutUnion (rootLensCuts M c)) (L.toOpenCutSide hα hαπ).outward := by
  intro c M
  have hA : A ∈ medialContacts P T.root.val := by rw [hpair]; simp
  have hB : B ∈ medialContacts P T.root.val := by rw [hpair]; simp
  have hAs : A ≠ L.pole := fun he => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hA.1 (he.symm ▸ L.pole_mem.2)
  have hBs : B ≠ L.pole := fun he => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hB.1 (he.symm ▸ L.pole_mem.2)
  have hr := clearance_pos hp.1 hproper T.root.property.1
  have ho := root_contact_order₃ hr L.pole_mem.1 hAs hBs hAB hpair L.contact_image
  exact L.protected_disjoint (rootLens_actual_protected_barrier hα hαπ L.ab hA hB hr L.pole_mem.1 hAs hBs ho H)

/-- Distinct branches have disjoint actual outward sides. This argument
uses one free-circle witness and the already proved open partition. -/
theorem RegularMedialStoppingTree.rootBranch_sides_disjoint₁₁
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I))
    {z y : T.StopNode} (hd : y.val ∉ connectedComponentIn (medialAxis P \ {T.root.val}) z.val)
    (u v : Bool)
    (L : SignedGapChart₂ hp hproper T.root.property z.property α
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I ∘ rootLensArc (Real.tan α/2) u))
    (N : SignedGapChart₂ hp hproper T.root.property y.property α
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I ∘ rootLensArc (Real.tan α/2) v)) :
    Disjoint (L.toOpenCutSide hα hαπ).outward (N.toOpenCutSide hα hαπ).outward := by
  let c := Real.tan α/2
  let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
  let W := L.toOpenCutSide hα hαπ
  let V := N.toOpenCutSide hα hαπ
  have hcut : ∀ p ∈ V.outward, p ∉ cutInterior (M ∘ rootLensArc c u) := by
    intro p hpV hpC
    exact disjoint_left.mp (T.rootBranch_protected₁₁ hα hαπ hAB hpair H N)
      (Or.inr (mem_iUnion₂.mpr ⟨_,mem_range_self u,hpC⟩)) hpV
  have hsub : V.outward ⊆ P \ cutInterior (M ∘ rootLensArc c u) := by
    intro p hpV
    have hpP : p ∈ P \ cutInterior (M ∘ rootLensArc c v) := V.partition ▸ Or.inl hpV
    exact ⟨hpP.1,hcut p hpV⟩
  obtain ⟨s,hs⟩ := (nearArc_component_data₂ hp T.root.property y.property hproper).1
  have hsV : s ∈ V.outward := N.nearArc_subset_outward hs
  have hsfree := (nearArc_component_data₂ hp T.root.property y.property hproper).2.2 hs
  have hsW : s ∉ W.outward := by
    intro h
    change s ∈ actualSignedOutward P T.root.val z.val L.pole L.a L.b α at h
    rcases h with h|h
    · exact (mem_ball.mp h.1.2).ne (mem_sphere.mp hsfree.1)
    · exact disjoint_left.mp (hp.spokeComponents_disjoint_of_medial₂ hproper T.root.property z.property y.property hd)
        h.2 ((hp.mem_medialNearArc_iff_spokeComponent T.root.property y.property hproper hsfree).mp hs)
  have hsOther : s ∈ W.other := by
    have hh : s ∈ W.outward ∪ W.other := W.partition.symm ▸ hsub hsV
    exact hh.resolve_left hsW
  have hvOther := preconnected_subset_of_open_partition₂ V.outward_connected W.other_open W.outward_open
    W.separated.symm ((union_comm _ _).trans W.partition) hsub ⟨s,hsV,hsOther⟩
  exact W.separated.mono_right hvOther

/-- Complete root-side cover, without a cardinality claim about branches.
Exterior points are assigned by maximal disks; interior points reach the
free circle without crossing either root edge. -/
theorem RegularMedialStoppingTree.rootBranch_cover₁₁
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
    ∀ w ∈ remainder P (rootLensCuts M c), w ∉ M '' rootLens c →
    ∃ z : T.StopNode, ∃ u : Bool, ∃ L : SignedGapChart₂ hp hproper T.root.property z.property α (M ∘ rootLensArc c u),
      L.pole = T.pole T.root (medialBranchOf z) ∧ w ∈ (L.toOpenCutSide hα hαπ).outward := by
  intro c M w hw hWL
  have houter (p : Plane) (hpP : p ∈ P) (hpout : p ∉ ball T.root.val (clearance P T.root.val)) :
      ∃ z : T.StopNode, ∃ u : Bool, ∃ L : SignedGapChart₂ hp hproper T.root.property z.property α (M ∘ rootLensArc c u),
        L.pole = T.pole T.root (medialBranchOf z) ∧ p ∈ (L.toOpenCutSide hα hαπ).outward := by
    have hpD : p ∈ (⋃ x ∈ medialAxis P, ball x (clearance P x)) := hp.iUnion_medialDisks.symm ▸ hpP
    obtain ⟨x,hx,hpx⟩ := mem_iUnion₂.mp hpD
    have hne : x ≠ T.root.val := fun he => hpout (he ▸ hpx)
    let z : T.StopNode := ⟨x,hx,hne⟩
    obtain ⟨u,L,hL⟩ := T.exists_root_branch_chart₁₀ hα hαπ hAB hpair H z
    exact ⟨z,u,L,hL,(L.outer_disk_outward_iff₇ hα hαπ z.property hpx hpout).mpr (mem_connectedComponentIn z.property)⟩
  by_cases hb : w ∈ ball T.root.val (clearance P T.root.val)
  · have hA : A ∈ medialContacts P T.root.val := by rw [hpair]; simp
    obtain ⟨E,hE,hwE,hER,p,hpE,hpS,hpP⟩ := rootPhysical_outer_bridge₁₁ hp hα hαπ
      (clearance_pos hp.1 hproper T.root.property.1) hA hpair H hb hWL hw.2
    obtain ⟨z,u,L,hL,hpW⟩ := houter p hpP (fun h => (mem_ball.mp h).ne (mem_sphere.mp hpS))
    let W := L.toOpenCutSide hα hαπ
    have hsub : E ⊆ P \ cutInterior (M ∘ rootLensArc c u) := by
      intro v hv
      exact ⟨(hER hv).1,fun h => (hER hv).2 (mem_iUnion₂.mpr ⟨_,mem_range_self u,h⟩)⟩
    exact ⟨z,u,L,hL,preconnected_subset_of_open_partition₂ hE W.outward_open W.other_open W.separated
      W.partition hsub ⟨p,hpE,hpW⟩ hwE⟩
  · exact houter w hw.1 hb

end
end Mo510489
