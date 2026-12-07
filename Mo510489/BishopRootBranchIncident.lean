import Mo510489.BishopRootBranchShell
import Mo510489.BishopShellFullForward

/-! Incident cuts of the actual initial shell. Candidate, not kernel checked here. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₁₀ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

theorem RegularMedialStoppingTree.rootBranch_edge_geometry₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) (y : T.RootBranchChild₁₀ z)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) :
    (L.pole ∉ closedBall y.val.val (clearance P y.val.val)) ∧
    (∀ τ ∈ T.cuts y.val, cutInterior τ ⊆ (L.toOpenCutSide hα hαπ).outward) := by
  let X := T.root
  have hstep := ((T.child_spec X).2.1 y.val.val y.property.1).1
  let Y : ↥(medialAxis P \ {T.root.val}) := ⟨y.val.val,hstep.1⟩
  obtain ⟨p,q,_,hpq⟩ := T.root_pair
  have hbranch : y.val.val ∈ connectedComponentIn (medialAxis P \ {T.root.val}) z.val := y.property.2
  let s := T.pole X (medialBranchOf Y)
  have hsEq : L.pole = s := T.rootBranch_child_pole₁₀ L hL y
  have hs := T.pole_spec X (medialBranchOf Y)
  have hsafe : L.pole ∉ closedBall y.val.val (clearance P y.val.val) := by
    rw [hsEq]
    exact hs.2 Y (mem_connectedComponentIn Y.property)
  obtain ⟨m,hm,δ,hδ,hN,hLeft,hU,_,_⟩ := exists_medialNearArc_rotation hp X.property Y.property hproper
  obtain ⟨hab,_,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property Y.property hs.1
    (hs.notMem_closed_nearArc hp X.property hproper Y) ⟨p,q,hpq⟩ hm hδ hN hLeft hU
  have he := L.contact_image
  rw [hsEq] at he
  obtain ⟨ha,hb⟩ := ordered_real_pair_eq₃ L.ab hab (he.symm.trans hcontacts)
  refine ⟨hsafe,?_⟩
  intro τ hτ
  have hτball := ((T.cuts_spec y.val).1.2.2.1 τ hτ).2.2.2.2
  -- The chart uses z rather than Y. Distinct representatives in the
  -- same medial branch also have the same spoke component.
  have hsp : connectedComponentIn (P \ medialSpokes P T.root.val) y.val.val =
      connectedComponentIn (P \ medialSpokes P T.root.val) z.val := by
    have hsub : medialAxis P \ {T.root.val} ⊆ P \ medialSpokes P T.root.val := by
      intro w hw
      refine ⟨hw.1.1,fun h => hw.2 ?_⟩
      exact (medialAxis_ball_maximal hp.1 hproper hw.1
        (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P T.root.val)).1.symm
    have hmem : y.val.val ∈ connectedComponentIn (P \ medialSpokes P T.root.val) z.val :=
      connectedComponentIn_mono z.val hsub hbranch
    first | exact connectedComponentIn_eq hmem | exact (connectedComponentIn_eq hmem).symm
  intro w hw
  by_cases hwB : w ∈ ball T.root.val (clearance P T.root.val)
  · have hvis := chart_ball_im₂ hs.1.1 hwB
    have hf := T.child_visible_below_top hlo hhi hα hαπ hgap X Y y.property.1 m hm δ hδ hN τ hτ w hw hvis
    have hf' : 0 < orientedTopBarrier L.a L.b α
        (signedSupportChart T.root.val L.pole w) := by
      rw [hsEq,ha,hb]
      exact hf
    change w ∈ actualSignedOutward P T.root.val z.val L.pole L.a L.b α
    refine Or.inl ⟨⟨ball_clearance_subset P T.root.val hwB,hwB⟩,?_⟩
    change 0 < signedSupportPolynomial T.root.val L.pole L.a L.b α w
    rw [chart_ball_polynomial₂ L.pole_mem.1 hwB]
    have hn : e₁₀.symm w-e₁₀.symm L.pole ≠ 0 := by
      intro h
      have h' := e₁₀.symm.injective (sub_eq_zero.mp h)
      exact (mem_ball.mp hwB).ne (h'.symm ▸ mem_sphere.mp L.pole_mem.1)
    exact mul_pos (Complex.normSq_pos.mpr hn) hf'
  · change w ∈ actualSignedOutward P T.root.val z.val L.pole L.a L.b α
    refine Or.inr ⟨⟨ball_clearance_subset P y.val.val (hτball hw),hwB⟩,?_⟩
    rw [← hsp]
    exact hp.outer_medialDisk_subset_spokeComponent X.property Y.property hproper ⟨hτball hw,hwB⟩


/-- Actual first-child nesting in the selected raw root edge. -/
theorem RegularMedialStoppingTree.rootBranch_edge_nested₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) (hσ : IsCrosscut P σ)
    (y : T.RootBranchChild₁₀ z)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) :
    T.actualSide₃ hα hαπ y.val ⊆ (L.toOpenCutSide hα hαπ).outward := by
  let B := T.rootBranchChildNode₁₀ hα hαπ y
  obtain ⟨hsafe,hnext⟩ := T.rootBranch_edge_geometry₁₀ L hL y hlo hhi hα hαπ hgap
  have hstep := ((T.child_spec T.root).2.1 y.val.val y.property.1).1
  have hs := B.chart.parent_pole_other_of_steps (hx := T.root.property) T.root.property hstep B.outward
    L.pole_mem hsafe hα hαπ
  have hw : σ (1/2) ∈ cutInterior σ := mem_image_of_mem _ (by norm_num)
  obtain ⟨C,hC,hwC,hsC,hCP⟩ := L.pole_access hα hαπ hw
  have hτne : (cutInterior B.σ).Nonempty := ⟨B.σ (1/2),mem_image_of_mem _ (by norm_num)⟩
  have hCσ : (C ∩ cutInterior σ).Nonempty := ⟨σ (1/2),hwC,hw⟩
  rw [T.actualSide_active₃ hα hαπ (T.first_child_active₁₀ y.property.1)]
  exact signedLocal_nested_of_pole_access (L.toOpenCutSide hα hαπ)
    (B.chart.toOpenCutSide hα hαπ) hσ (hnext B.σ B.σmem) hs hC hCP hsC hCσ hτne

/-- The shell is the true component restricted to the shell whenever the
full remainder avoids its incident cuts. This conclusion does not assert
that the shell is connected or avoids nonincident cuts. -/
theorem RegularMedialStoppingTree.rootBranch_component_restricted₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ) {R : Set Plane} {p : Plane}
    (hR : R ⊆ P \ cutInterior σ)
    (hRi : ∀ y : T.RootBranchChild₁₀ z, R ⊆ P \ cutInterior (T.rootBranchChildNode₁₀ hα hαπ y).σ)
    (hpR : p ∈ R) (hpQ : p ∈ T.rootBranchShell₁₀ hα hαπ L) :
    connectedComponentIn R p = connectedComponentIn (R ∩ T.rootBranchShell₁₀ hα hαπ L) p := by
  exact (L.toOpenCutSide hα hαπ).component_eq_restricted_shell₅
    (fun y : T.RootBranchChild₁₀ z => (T.rootBranchChildNode₁₀ hα hαπ y).chart.toOpenCutSide hα hαπ)
    hR hRi hpR hpQ

theorem RegularMedialStoppingTree.rootBranch_shell_child_forward₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) (y : T.RootBranchChild₁₀ z)
    (K : ℝ≥0) (hK : 1/Real.cos (2*α) ≤ (K:ℝ))
    {w : Plane} (hwcl : w ∈ closure (T.rootBranchShell₁₀ hα hαπ L)) (hw : w ∈ cutUnion (T.cuts y.val))
    (d : ℂ) (hd : SteepUp₇ K d) :
    let J := signedSupportChart T.root.val L.pole
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, J w+(t:ℂ)*d ∈ J '' T.rootBranchShell₁₀ hα hαπ L := by
  intro J
  let I := T.RootBranchChild₁₀ z
  let j : I := y
  let B (i : I) := T.rootBranchChildNode₁₀ hα hαπ i
  let W := L.toOpenCutSide hα hαπ
  let V (i : I) := (B i).chart.toOpenCutSide hα hαπ
  let Q := W.shell₅ V
  have hwQ : w ∈ closure Q := hwcl
  have hcut : w ∈ cutInterior (B j).σ := by
    obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hw
    obtain ⟨κ,_,huniq⟩ := T.unique_cut_at_active (T.first_child_active₁₀ y.property.1)
    rwa [(huniq τ hτ).trans (huniq (B j).σ (B j).σmem).symm] at hwτ
  have hwW : w ∈ W.outward := (T.rootBranch_edge_geometry₁₀ L hL y hlo hhi hα hαπ hgap).2 (B j).σ (B j).σmem hcut
  have hwP : w ∈ P := ball_clearance_subset P y.val.val (((B j).chart.cut_zero hα hαπ).1 hcut)
  have hV (i : I) (hi : i ≠ j) : w ∈ (V i).other := by
    have hsub : Q ⊆ (V i).other := by
      change W.shell₅ V ⊆ (V i).other
      rw [OpenCutSide₂.shell_eq_inter₅]; exact fun _ h => mem_iInter.mp h.2 i
    apply (V i).mem_other_of_closure₉ (closure_mono hsub hwQ) hwP
    have hn : i.val.val ≠ y.val.val := fun h => hi (Subtype.ext (Subtype.ext h))
    have hiL : i.val.val ∈ medialStopLevel T.child T.root.val 1 := by
      rw [medialStopLevel_one₃]; exact i.property.1
    have hyL : y.val.val ∈ medialStopLevel T.child T.root.val 1 := by
      rw [medialStopLevel_one₃]; exact y.property.1
    have hanti := (T.level_spec 1).2.2
    have hdis := disjoint_cuts_of_directed_medialStopFamilies hp T.root.property i.val.property y.val.property hproper
      hn (hanti i.val.val hiL y.val.val hyL hn) (hanti y.val.val hyL i.val.val hiL hn.symm)
      (T.cuts_spec i.val) (T.cuts_spec y.val) (B i).σ (B i).σmem (B j).σ (B j).σmem
    exact fun h => disjoint_left.mp hdis h hcut
  let I' := {i : I // i ≠ j}
  let U := W.outward ∩ ⋂ i : I', (V i.val).other
  have hinj : Function.Injective (fun i : I => i.val.val) := fun u v h => Subtype.ext (Subtype.ext h)
  let : Finite ↥(T.child T.root.val) := ((T.child_spec T.root).1).to_subtype
  let : Finite I := Finite.of_injective (fun i : I => (⟨i.val.val,i.property.1⟩ : T.child T.root.val))
    (fun u v h => hinj (by simpa using congrArg Subtype.val h))
  have hU : IsOpen U := W.outward_open.inter (isOpen_iInter_of_finite (fun i : I' => (V i.val).other_open))
  have hwU : w ∈ U := ⟨hwW,mem_iInter.mpr (fun i => hV i.val i.property)⟩
  have hsafe := (T.rootBranch_edge_geometry₁₀ L hL y hlo hhi hα hαπ hgap).1
  have hwne : w ≠ L.pole := fun h => hsafe (h ▸ ball_subset_closedBall (((B j).chart.cut_zero hα hαπ).1 hcut))
  have hstep := T.branch_child_other_forward₁₀ T.root (B j) y.property.1 hlo hhi hα hαπ hgap hsmall K hK hcut d hd
  have hstep' : ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
      signedSupportChart T.root.val L.pole w+(t:ℂ)*d ∈ signedSupportChart T.root.val L.pole ''
        ((V j).other ∩ ball y.val.val (clearance P y.val.val)) := by
    rw [T.rootBranch_child_pole₁₀ L hL y]
    exact hstep
  obtain ⟨δ,hδ,hδU⟩ := chart_forward_inter_open₉ (clearance_pos hp.1 hproper T.root.property.1) L.pole_mem.1
    hwne hU hwU (show L.pole ∉ (V j).other ∩ ball y.val.val (clearance P y.val.val) from
      fun h => hsafe (ball_subset_closedBall h.2)) hstep'
  refine ⟨δ,hδ,fun t ht => ?_⟩
  obtain ⟨v,hv,he⟩ := hδU t ht
  refine ⟨v,?_,he⟩
  change v ∈ W.shell₅ V
  rw [OpenCutSide₂.shell_eq_inter₅]
  refine ⟨hv.1.1,mem_iInter.mpr fun i => ?_⟩
  by_cases hi : i = j
  · rw [hi]; exact hv.2.1
  · exact mem_iInter.mp hv.1.2 ⟨i,hi⟩


end
end Mo510489
