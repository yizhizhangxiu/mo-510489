import Mo510489.BishopRegularSubtreeGeometry

/-! # Every medial disk belongs to a selected stopping subtree -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 (Plane)

noncomputable section

/-- Follow the actual root-to-target walk and take its last selected center.
Only finitely many centers meet this particular compact walk, even if the
complete stopping construction has unbounded depth. The entire remaining
suffix avoids its children. -/
theorem RegularMedialStoppingTree.exists_last_center_before {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (z : medialAxis P) :
    ∃ n, ∃ c ∈ medialStopLevel T.child T.root.val n,
      z.val ∈ uncutMedialSubtree P c (T.child c) ∧ (z.val = c ∨ OutwardMedialStep P T.root.val c z.val) := by
  classical
  obtain ⟨E,htree,hmed,hV,hleaf,hquad⟩ := hp.exists_medialAxis_tree_with_quadratic {T.root.val,z.val}
  let r : E.Vertex := ⟨T.root.val,hV _ (by simp) T.root.property⟩
  let v : E.Vertex := ⟨z.val,hV _ (by simp) z.property⟩
  obtain ⟨p,hpath⟩ := htree.connected.exists_isPath r v
  let H {u v' : E.Vertex} (h : E.graph.Adj u v') := E.quadraticStepOfAdj hquad h
  let g := EmbeddedArcGraph.walkParameter H p
  let N : ℝ := p.length
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hzero : (0:ℝ) ∈ Icc 0 N := ⟨le_rfl,hN⟩
  have hg₀ : g 0 = T.root.val := EmbeddedArcGraph.walkParameter_zero H p
  have hgend : g N = z.val := EmbeddedArcGraph.walkParameter_end H p
  obtain ⟨_,hlip⟩ := EmbeddedArcGraph.walkParameter_lipschitz H p
  have hinj := EmbeddedArcGraph.walkParameter_injective H hpath
  have haxis : MapsTo g (Icc 0 N) (medialAxis P) := fun t ht =>
    medialAxisTree_path_image_subset hmed hleaf (u := r) (v := v) T.root.property.1 z.property.1 hpath
      (EmbeddedArcGraph.walkParameter_mem_walkImage H p ht)
  let f := fun t => clearance P (g t)
  have hf : ContinuousOn f (Icc 0 N) := (continuous_infDist_pt Pᶜ).comp_continuousOn hlip.continuousOn
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,hzero⟩ hf
  have hd : 0 < f u := clearance_pos hp.1 hproper (haxis hu).1
  let S := {t ∈ Icc 0 N | g t ∈ ⋃ n, medialStopLevel T.child T.root.val n}
  have hs : S.Finite := by
    apply (finite_image_iff (hinj.mono fun t (ht : t ∈ S) => ht.1)).mp
    apply (T.finite_above (f u) hd).subset
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨ht.2,hmin ht.1⟩
  have h₀ : (0:ℝ) ∈ S := ⟨hzero,mem_iUnion.mpr ⟨0,by rw [hg₀]; exact rfl⟩⟩
  obtain ⟨t,ht,hmax⟩ := hs.isCompact.exists_isGreatest ⟨0,h₀⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp ht.2
  refine ⟨n,g t,hn,?_,?_⟩
  · have hsub : g '' Icc t N ⊆ medialAxis P \ T.child (g t) := by
      rintro _ ⟨s,hs,rfl⟩
      have hsI : s ∈ Icc 0 N := ⟨ht.1.1.trans hs.1,hs.2⟩
      refine ⟨haxis hsI,?_⟩
      intro hchild
      have hg : g s ∈ medialStopLevel T.child T.root.val (n+1) := mem_iUnion₂.mpr ⟨g t,hn,hchild⟩
      have hst : s = t := le_antisymm (hmax ⟨hsI,mem_iUnion.mpr ⟨n+1,hg⟩⟩) hs.1
      exact ((T.child_spec ⟨g t,haxis ht.1⟩).2.1 (g s) hchild).1.1.2 (congrArg g hst)
    apply (isPreconnected_Icc.image g (hlip.continuousOn.mono (Icc_subset_Icc ht.1.1 le_rfl)))
      |>.subset_connectedComponentIn (mem_image_of_mem g ⟨le_rfl,ht.1.2⟩) hsub
    exact ⟨N,⟨ht.1.2,le_rfl⟩,hgend⟩
  · rcases eq_or_lt_of_le ht.1.2 with he|hlt
    · exact Or.inl (he ▸ hgend.symm)
    refine Or.inr ⟨⟨z.property,fun he => hlt.ne' (hinj ⟨hN,le_rfl⟩ ht.1 (hgend.trans he))⟩,?_⟩
    rcases eq_or_lt_of_le ht.1.1 with he|hpos
    · rw [← he,hg₀,connectedComponentIn_eq_empty]
      exact fun h => h
      exact fun h => h.2 rfl
    · rw [← hgend]
      exact E.walkParameter_earlier_separates_later subset_closure htree
        (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) H hpath hpos hlt le_rfl

/-- Consequently the outward pieces, including their selected roots, cover
the polygon by their actual maximal disks. This assertion of coverage does
not require identifying the components of the cut-open polygon. -/
theorem RegularMedialStoppingTree.cover_by_subtree_disks {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α) (w : P) :
    ∃ n, ∃ c ∈ medialStopLevel T.child T.root.val n, ∃ z : medialAxis P,
      z.val ∈ uncutMedialSubtree P c (T.child c) ∧ (z.val = c ∨ OutwardMedialStep P T.root.val c z.val) ∧
      w.val ∈ ball z.val (clearance P z.val) := by
  obtain ⟨w,hw⟩ := w
  rw [← hp.iUnion_medialDisks] at hw
  obtain ⟨z,hz,hw⟩ := mem_iUnion₂.mp hw
  obtain ⟨n,c,hc,hu,hs⟩ := T.exists_last_center_before ⟨z,hz⟩
  exact ⟨n,c,hc,⟨z,hz⟩,hu,hs,hw⟩


/-- Compactifying the locus of centers covers the closed polygon, with
radius zero allowed for a disk centered on the boundary. -/
theorem JordanPolygon.closed_medial_disks_cover_closure {P : Set Plane} (hp : JordanPolygon P)
    {w : Plane} (hw : w ∈ closure P) :
    ∃ c ∈ closure (medialAxis P), w ∈ closedBall c (clearance P c) := by
  let M := closure (medialAxis P)
  have hcompact : IsCompact M :=
    (hp.2.1.subset (show medialAxis P ⊆ P from fun _ h => h.1)).isCompact_closure
  let := isCompact_iff_compactSpace.mp hcompact
  let D := {p : M × Plane | dist p.2 p.1.val ≤ clearance P p.1.val}
  have hD : IsClosed D := isClosed_le (continuous_snd.dist (continuous_subtype_val.comp continuous_fst))
    ((continuous_infDist_pt Pᶜ).comp (continuous_subtype_val.comp continuous_fst))
  have hc := isClosedMap_snd_of_compactSpace D hD
  have hsub : P ⊆ Prod.snd '' D := by
    intro z hz
    have hUnion : z ∈ ⋃ c ∈ medialAxis P, ball c (clearance P c) := hp.iUnion_medialDisks.symm ▸ hz
    obtain ⟨c,hc,hz⟩ := mem_iUnion₂.mp hUnion
    exact ⟨(⟨c,subset_closure hc⟩,z),(mem_ball.mp hz).le,rfl⟩
  obtain ⟨⟨c,z⟩,hcz,rfl⟩ := closure_minimal hsub hc hw
  exact ⟨c.val,c.property,hcz⟩

/-- Apart from finitely many polygon vertices, every boundary point is a
contact of a genuine maximal disk in a selected outward subtree. -/
theorem RegularMedialStoppingTree.boundary_contacts_of_subtrees {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α) :
    ∃ V : Set Plane, V.Finite ∧ ∀ w ∈ frontier P, w ∉ V →
      ∃ n, ∃ c ∈ medialStopLevel T.child T.root.val n, ∃ z : medialAxis P,
        w ∈ medialContacts P z.val ∧ z.val ∈ uncutMedialSubtree P c (T.child c) ∧
        (z.val = c ∨ OutwardMedialStep P T.root.val c z.val) := by
  obtain ⟨_,v,_,hV⟩ := hp.exists_medialAxis_boundary_vertex_cover
  obtain ⟨_,_,_,_,hF,hne,_⟩ := hp.exists_indexed_frontier
  refine ⟨range v,finite_range _,?_⟩
  intro w hw hnot
  obtain ⟨z,hz,hwz⟩ := hp.closed_medial_disks_cover_closure (frontier_subset_closure hw)
  have hP : z ∈ P := by
    by_contra hzP
    have hd : clearance P z = 0 := infDist_zero_of_mem hzP
    have he : w = z := dist_le_zero.mp (hd ▸ mem_closedBall.mp hwz)
    exact hnot (he ▸ hV ⟨hz,hzP⟩)
  have hM := medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne hP hz
  have hwP : w ∉ P := disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hw
  have hs : w ∈ sphere z (clearance P z) := mem_sphere.mpr (le_antisymm
    (mem_closedBall.mp hwz) ((infDist_le_dist_of_mem hwP).trans_eq (dist_comm z w)))
  obtain ⟨n,c,hc,hu,ho⟩ := T.exists_last_center_before ⟨z,hM⟩
  exact ⟨n,c,hc,⟨z,hM⟩,⟨hw,hs⟩,hu,ho⟩



/-- Every boundary point except a countable set of vertices and selected-disk
contacts lies on a controlled far arc of an uncut outward branch. The chart and
the threshold are those of the selected parent, shared by that whole branch. -/
theorem RegularMedialStoppingTree.controlled_boundary_contact_cover {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hhi : hi ≤ 1/2) :
    ∃ E : Set Plane, E.Countable ∧ ∀ w ∈ frontier P, w ∉ E →
      ∃ n, ∃ x : medialAxis P, x.val ∈ medialStopLevel T.child T.root.val n ∧
      ∃ z : ↥(medialAxis P \ {x.val}), w ∈ medialContacts P z.val ∧
        w ∈ rootMedialFarArc hp x.property hproper z ∧
        ControlledMedialDisk hp x.property hproper (T.pole x (medialBranchOf z)) (T.threshold x).toNNReal z := by
  obtain ⟨V,hV,hcov⟩ := T.boundary_contacts_of_subtrees
  obtain ⟨_,_,_,_,hF,_,_⟩ := hp.exists_indexed_frontier
  let stops := ⋃ n, ⋃ c ∈ medialStopLevel T.child T.root.val n, medialContacts P c
  have hs : stops.Countable := countable_iUnion fun n =>
    ((T.level_spec n).1.biUnion fun c _ => (medialContacts_finite_of_indexed_frontier hp.1 hF c).1).countable
  refine ⟨V ∪ stops,hV.countable.union hs,?_⟩
  intro w hw hnot
  obtain ⟨n,c,hc,z,hcontact,hunc,he | hout⟩ := hcov w hw (fun h => hnot (Or.inl h))
  · exact (hnot (Or.inr (mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨c,hc,he ▸ hcontact⟩⟩))).elim
  · let x : medialAxis P := ⟨c,(T.level_spec n).2.1 hc⟩
    let y : ↥(medialAxis P \ {c}) := ⟨z.val,hout.1⟩
    have hgraph := T.controlled_uncut_branch hhi x (medialBranchOf y) y
      (mem_connectedComponentIn y.property) hout hunc
    exact ⟨n,x,hc,y,hcontact,contact_mem_rootMedialFarArc hp x.property hproper y hcontact,hgraph.2⟩


end
end Mo510489
