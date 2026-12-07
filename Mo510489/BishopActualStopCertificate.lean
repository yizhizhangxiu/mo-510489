import Mo510489.BishopExactGapExtraction

/-! Assemble the actual positive-depth StopSideCertificate. No assumption
of cross-generation separation or actual side nesting is introduced. -/
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₃ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- A single chart chosen at an active node. Its representative need not
itself be a selected stop, which covers leaves of the stopping tree. -/
structure ActiveSignedNode₃ (T : RegularMedialStoppingTree hp hproper lo hi α) (x : T.StopNode) where
  z : ↥(medialAxis P \ {x.val})
  outward : OutwardMedialStep P T.root.val x.val z.val
  σ : Curve
  σmem : σ ∈ T.cuts x
  chart : SignedGapChart₂ hp hproper x.property.1 z.property α σ
  pole_eq : chart.pole = T.pole ⟨x.val,x.property.1⟩ (medialBranchOf z)

theorem RegularMedialStoppingTree.activeSignedNode_exists₃
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) : Nonempty (ActiveSignedNode₃ T x) := by
  obtain ⟨A,B,_,hpair⟩ := T.active_pair₃ hx
  obtain ⟨z,hz⟩ := hp.exists_outward_at_two_contacts
    ⟨T.root.property,Ne.symm x.property.2⟩ x.property.1 hproper hpair
  obtain ⟨σ,hσ,_⟩ := T.unique_cut_at_active hx
  obtain ⟨L,hL⟩ := T.exists_signedChart₃ hα hαπ hx z hz hσ
  exact ⟨⟨z,hz,σ,hσ,L,hL⟩⟩

noncomputable def RegularMedialStoppingTree.activeSignedNode₃
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) : ActiveSignedNode₃ T x :=
  Classical.choice (T.activeSignedNode_exists₃ hα hαπ hx)

/-- Chart for the actual edge x -> y, in the exact same pole coordinates
as the stored chart at x. The endpoint sets identify the ordered a,b. -/
theorem ActiveSignedNode₃.edge_geometry {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x y : T.StopNode} (A : ActiveSignedNode₃ T x)
    (hx : x ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) :
    (A.chart.pole ∉ closedBall y.val (clearance P y.val)) ∧
    (∀ τ ∈ T.cuts y, cutInterior τ ⊆ (A.chart.toOpenCutSide hα hαπ).outward) := by
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have hstep := ((T.child_spec X).2.1 y.val hxy).1
  let Y : ↥(medialAxis P \ {x.val}) := ⟨y.val,hstep.1⟩
  obtain ⟨p,q,_,hpq⟩ := T.active_pair₃ hx
  have hbranch := hp.outward_branch_unique₃ hproper x.property.1
    ⟨T.root.property,Ne.symm x.property.2⟩ A.outward hstep ⟨p,q,hpq⟩
  have hBeq : medialBranchOf A.z = medialBranchOf Y := by
    apply Subtype.ext
    change connectedComponentIn (medialAxis P \ {x.val}) A.z.val =
      connectedComponentIn (medialAxis P \ {x.val}) y.val
    first | exact connectedComponentIn_eq hbranch | exact (connectedComponentIn_eq hbranch).symm
  let s := T.pole X (medialBranchOf Y)
  have hsEq : A.chart.pole = s := by rw [A.pole_eq,hBeq]
  have hs := T.pole_spec X (medialBranchOf Y)
  have hsafe : A.chart.pole ∉ closedBall y.val (clearance P y.val) := by
    rw [hsEq]
    exact hs.2 Y (mem_connectedComponentIn Y.property)
  obtain ⟨m,hm,δ,hδ,hN,hL,hU,hcut⟩ := T.active_top_cut hα hαπ hx Y hstep
  obtain ⟨hab,_,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property Y.property hs.1
    (hs.notMem_closed_nearArc hp X.property hproper Y) ⟨p,q,hpq⟩ hm hδ hN hL hU
  have he := A.chart.contact_image
  rw [hsEq] at he
  obtain ⟨ha,hb⟩ := ordered_real_pair_eq₃ A.chart.ab hab (he.symm.trans hcontacts)
  refine ⟨hsafe,?_⟩
  intro τ hτ
  have hτball := ((T.cuts_spec y).1.2.2.1 τ hτ).2.2.2.2
  -- The chart uses A.z rather than Y. Distinct representatives in the
  -- same medial branch also have the same spoke component.
  have hsp : connectedComponentIn (P \ medialSpokes P x.val) y.val =
      connectedComponentIn (P \ medialSpokes P x.val) A.z.val := by
    have hsub : medialAxis P \ {x.val} ⊆ P \ medialSpokes P x.val := by
      intro w hw
      refine ⟨hw.1.1,fun h => hw.2 ?_⟩
      exact (medialAxis_ball_maximal hp.1 hproper hw.1
        (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x.val)).1.symm
    have hmem : y.val ∈ connectedComponentIn (P \ medialSpokes P x.val) A.z.val :=
      connectedComponentIn_mono A.z.val hsub hbranch
    first | exact connectedComponentIn_eq hmem | exact (connectedComponentIn_eq hmem).symm
  intro w hw
  by_cases hwB : w ∈ ball x.val (clearance P x.val)
  · have hvis := chart_ball_im₂ hs.1.1 hwB
    have hf := T.child_visible_below_top hlo hhi hα hαπ hgap X Y hxy m hm δ hδ hN τ hτ w hw hvis
    have hf' : 0 < orientedTopBarrier A.chart.a A.chart.b α
        (signedSupportChart x.val A.chart.pole w) := by
      rw [hsEq,ha,hb]
      exact hf
    change w ∈ actualSignedOutward P x.val A.z.val A.chart.pole A.chart.a A.chart.b α
    refine Or.inl ⟨⟨ball_clearance_subset P x.val hwB,hwB⟩,?_⟩
    change 0 < signedSupportPolynomial x.val A.chart.pole A.chart.a A.chart.b α w
    rw [chart_ball_polynomial₂ A.chart.pole_mem.1 hwB]
    have hn : e₃.symm w-e₃.symm A.chart.pole ≠ 0 := by
      intro h
      have h' := e₃.symm.injective (sub_eq_zero.mp h)
      exact (mem_ball.mp hwB).ne (h'.symm ▸ mem_sphere.mp A.chart.pole_mem.1)
    exact mul_pos (Complex.normSq_pos.mpr hn) hf'
  · change w ∈ actualSignedOutward P x.val A.z.val A.chart.pole A.chart.a A.chart.b α
    refine Or.inr ⟨⟨ball_clearance_subset P y.val (hτball hw),hwB⟩,?_⟩
    rw [← hsp]
    exact hp.outer_medialDisk_subset_spokeComponent X.property Y.property hproper ⟨hτball hw,hwB⟩

/-- Adjacent nested sides for actual chosen nodes: no side assumption. -/
theorem ActiveSignedNode₃.edge_nested {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x y : T.StopNode} (A : ActiveSignedNode₃ T x) (B : ActiveSignedNode₃ T y)
    (hx : x ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) :
    (B.chart.toOpenCutSide hα hαπ).outward ⊆ (A.chart.toOpenCutSide hα hαπ).outward := by
  obtain ⟨hsafe,hnext⟩ := A.edge_geometry hx hxy hlo hhi hα hαπ hgap
  have hstep := ((T.child_spec ⟨x.val,x.property.1⟩).2.1 y.val hxy).1
  have hs := B.chart.parent_pole_other_of_steps (hx := x.property.1) T.root.property hstep B.outward
    A.chart.pole_mem hsafe hα hαπ
  have hσ := ((T.cuts_spec x).1.2.2.1 A.σ A.σmem).1
  have hw : A.σ (1/2) ∈ cutInterior A.σ := mem_image_of_mem _ (by norm_num)
  obtain ⟨C,hC,hwC,hsC,hCP⟩ := A.chart.pole_access hα hαπ hw
  have hτne : (cutInterior B.σ).Nonempty :=
    ⟨B.σ (1/2),mem_image_of_mem B.σ (by norm_num)⟩
  have hCσ : (C ∩ cutInterior A.σ).Nonempty := ⟨A.σ (1/2),hwC,hw⟩
  exact signedLocal_nested_of_pole_access (A.chart.toOpenCutSide hα hαπ)
    (B.chart.toOpenCutSide hα hαπ) hσ (hnext B.σ B.σmem) hs hC hCP hsC hCσ hτne

/-- Chosen outward sides, empty at inactive nodes. -/
noncomputable def RegularMedialStoppingTree.actualSide₃
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (x : T.StopNode) : Set Plane := by
  classical
  exact if h : x ∈ activeStopCenters P T.child T.root.val then
    ((T.activeSignedNode₃ hα hαπ h).chart.toOpenCutSide hα hαπ).outward else ∅

theorem RegularMedialStoppingTree.actualSide_active₃
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    T.actualSide₃ hα hαπ x = ((T.activeSignedNode₃ hα hαπ hx).chart.toOpenCutSide hα hαπ).outward := by
  simp only [RegularMedialStoppingTree.actualSide₃,dif_pos hx]

/-- Candidate complete certificate on the existing stopping tree. -/
noncomputable def RegularMedialStoppingTree.actualStopSideCertificate₃
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) : StopSideCertificate T := by
  refine ⟨T.actualSide₃ hα hαπ,?_,?_,?_⟩
  · intro x hx σ hσ
    rw [T.actualSide_active₃ hα hαπ hx]
    let A := T.activeSignedNode₃ hα hαπ hx
    obtain ⟨τ,_,huniq⟩ := T.unique_cut_at_active hx
    have he := (huniq σ hσ).trans (huniq A.σ A.σmem).symm
    rw [he]
    exact (A.chart.toOpenCutSide hα hαπ).self_disjoint
  · intro x hx y hy hxy σ hσ
    rw [T.actualSide_active₃ hα hαπ hx]
    exact ((T.activeSignedNode₃ hα hαπ hx).edge_geometry hx hxy hlo hhi hα hαπ hgap).2 σ hσ
  · intro x hx y hy hxy
    rw [T.actualSide_active₃ hα hαπ hx,T.actualSide_active₃ hα hαπ hy]
    exact (T.activeSignedNode₃ hα hαπ hx).edge_nested (T.activeSignedNode₃ hα hαπ hy)
      hx hxy hlo hhi hα hαπ hgap

/-- First requested target, with no remaining side hypotheses. -/
theorem RegularMedialStoppingTree.pairwise_positive_all_levels₃
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) :
    T.positiveCuts.Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) :=
  (T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap).pairwise_positive
end
end Mo510489
