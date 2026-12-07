import Mo510489.BishopFiniteShellDescent
import Mo510489.BishopFarArcActualDirection
import Mo510489.BishopSubtreeCover

/-! Round 7: actual positive shell boundary ownership through restricted
medial-disk coverage and compactness. Candidate, not kernel-checked here. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₇ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- A component is relatively closed in the set in which it is taken. -/
theorem component_mem_of_closure₇ {S : Set Plane} {x z : Plane}
    (hx : x ∈ S) (hz : z ∈ S) (h : z ∈ closure (connectedComponentIn S x)) :
    z ∈ connectedComponentIn S x := by
  have hc : IsPreconnected (insert z (connectedComponentIn S x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert ..) (insert_subset h subset_closure)
  exact hc.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
    (insert_subset hz (connectedComponentIn_subset _ _)) (mem_insert ..)

/-- A boundary point in a closed support disk is a contact. -/
theorem frontier_closedBall_contact₇ (ho : IsOpen P) {x w : Plane}
    (hw : w ∈ frontier P) (hb : w ∈ closedBall x (clearance P x)) :
    w ∈ medialContacts P x := by
  have hn : w ∉ P := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hw h
  exact ⟨hw,mem_sphere.mpr (le_antisymm (mem_closedBall.mp hb)
    ((infDist_le_dist_of_mem hn).trans_eq (dist_comm x w)))⟩

/-- Compactification of ANY restricted medial-center family. No closure
of the full polygon or of the stopping shell is inserted into the center set. -/
theorem JordanPolygon.closed_disks_cover_closure_restricted₇ (hp : JordanPolygon P)
    {S : Set Plane} (hS : S ⊆ medialAxis P) {w : Plane}
    (hw : w ∈ closure (⋃ z ∈ S, ball z (clearance P z))) :
    ∃ z ∈ closure S, w ∈ closedBall z (clearance P z) := by
  let M := closure S
  have hcompact : IsCompact M :=
    (hp.2.1.subset (hS.trans (fun _ h => h.1))).isCompact_closure
  let := isCompact_iff_compactSpace.mp hcompact
  let D := {p : M × Plane | dist p.2 p.1.val ≤ clearance P p.1.val}
  have hD : IsClosed D := isClosed_le (continuous_snd.dist (continuous_subtype_val.comp continuous_fst))
    ((continuous_infDist_pt Pᶜ).comp (continuous_subtype_val.comp continuous_fst))
  have hc := isClosedMap_snd_of_compactSpace D hD
  have hsub : (⋃ z ∈ S, ball z (clearance P z)) ⊆ Prod.snd '' D := by
    intro v hv
    obtain ⟨z,hz,hv⟩ := mem_iUnion₂.mp hv
    exact ⟨(⟨z,subset_closure hz⟩,v),(mem_ball.mp hv).le,rfl⟩
  obtain ⟨⟨z,v⟩,hz,rfl⟩ := closure_minimal hsub hc hw
  exact ⟨z.val,z.property,hz⟩

/-- Exact branch test for a point of another medial disk outside the
parent disk. This works for root charts as well as positive charts. -/
theorem SignedGapChart₂.outer_disk_outward_iff₇ {x y z : Plane}
    {hx : x ∈ medialAxis P} {hy : y ∈ medialAxis P \ {x}} {σ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hz : z ∈ medialAxis P \ {x}) {w : Plane}
    (hw : w ∈ ball z (clearance P z)) (hout : w ∉ ball x (clearance P x)) :
    w ∈ (L.toOpenCutSide hα hαπ).outward ↔ z ∈ connectedComponentIn (medialAxis P \ {x}) y := by
  have hwZ := hp.outer_medialDisk_subset_spokeComponent hx hz hproper ⟨hw,hout⟩
  have hsub : medialAxis P \ {x} ⊆ P \ medialSpokes P x := by
    intro v hv
    refine ⟨hv.1.1,fun h => hv.2 ?_⟩
    exact (medialAxis_ball_maximal hp.1 hproper hv.1
      (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x)).1.symm
  constructor
  · intro hW
    change w ∈ actualSignedOutward P x y L.pole L.a L.b α at hW
    rcases hW with h|h
    · exact (hout h.1.2).elim
    · by_contra hn
      exact disjoint_left.mp (hp.spokeComponents_disjoint_of_medial₂ hproper hx hy hz hn) h.2 hwZ
  · intro hb
    have he := connectedComponentIn_eq (connectedComponentIn_mono y hsub hb)
    change w ∈ actualSignedOutward P x y L.pole L.a L.b α
    exact Or.inr ⟨⟨ball_clearance_subset P z hw,hout⟩,he.symm ▸ hwZ⟩

/-- If a center is on the parent's side of each deleted child, it is in
the uncut subtree. The proof uses the unique finite medial-tree path. -/
theorem JordanPolygon.mem_uncut_of_parent_sides₇ (hp : JordanPolygon P)
    {x z : Plane} (hx : x ∈ medialAxis P) (hz : z ∈ medialAxis P) (hne : x ≠ z)
    (C : Set Plane) (hside : ∀ c ∈ C, z ∈ connectedComponentIn (medialAxis P \ {c}) x)
    (hxC : x ∉ C) : z ∈ uncutMedialSubtree P x C := by
  classical
  obtain ⟨n,hn,g,K,h₀,h₁,hM,hLip,hInj,_⟩ := hp.exists_simple_quadratic_medial_path hx hz hne
  obtain ⟨E,hE,_,hV,_⟩ := hp.exists_medialAxis_tree {x,z}
  let r : E.Vertex := ⟨x,hV _ (by simp) hx⟩
  let v : E.Vertex := ⟨z,hV _ (by simp) hz⟩
  obtain ⟨p,hp'⟩ := hE.connected.exists_isPath r v
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have htrace := hp.medial_path_image_eq_walkImage hE (r := r) (z := v) hx hp' hN hLip.continuousOn hInj hM h₀ h₁
  have hsub : g '' Icc 0 (n:ℝ) ⊆ medialAxis P \ C := by
    intro w hw
    refine ⟨hM.image_subset hw,?_⟩
    intro hc
    have hn' : x ≠ w := fun he => hxC (he.symm ▸ hc)
    exact E.walkImage_point_separates subset_closure hE
      (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) hx hp' (htrace ▸ hw) hn' (hside w hc)
  exact (isPreconnected_Icc.image g hLip.continuousOn).subset_connectedComponentIn
    ⟨0,⟨le_rfl,hN⟩,h₀⟩ hsub ⟨n,⟨hN,le_rfl⟩,h₁⟩

/-- The relevant center locus, in the actual stored branch. -/
def ActiveSignedNode₃.uncutBranch₇ {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x : T.StopNode} (A : ActiveSignedNode₃ T x) : Set Plane :=
  uncutMedialSubtree P x.val (T.child x.val) ∩ connectedComponentIn (medialAxis P \ {x.val}) A.z.val

/-- Open exterior of the parent and immediate-child CLOSED support disks. -/
def RegularMedialStoppingTree.shellDiskExterior₇ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (x : T.StopNode) : Set Plane :=
  (closedBall x.val (clearance P x.val))ᶜ ∩ ⋂ y : T.child x.val, (closedBall y.val (clearance P y.val))ᶜ

theorem RegularMedialStoppingTree.shellDiskExterior_open₇ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (x : T.StopNode) : IsOpen (T.shellDiskExterior₇ x) := by
  let : Finite ↥(T.child x.val) := ((T.child_spec ⟨x.val,x.property.1⟩).1).to_subtype
  exact isClosed_closedBall.isOpen_compl.inter (isOpen_iInter_of_finite fun _ => isClosed_closedBall.isOpen_compl)

/-- The actual positive shell agrees, OFF all incident disks, with the
union of the uncut outgoing medial disks. Both inclusions are proved. -/
theorem RegularMedialStoppingTree.shell_disk_cover₇ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) {w : Plane}
    (hw : w ∈ T.shellDiskExterior₇ x) :
    w ∈ T.shell₅ hα hαπ hx ↔ ∃ z ∈ (T.activeSignedNode₃ hα hαπ hx).uncutBranch₇,
      w ∈ ball z (clearance P z) := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have hxout : w ∉ ball x.val (clearance P x.val) := fun h => hw.1 (ball_subset_closedBall h)
  have hyout (y : T.StopNode) (hy : y.val ∈ T.child x.val) : w ∉ ball y.val (clearance P y.val) :=
    fun h => (mem_iInter.mp hw.2 ⟨y.val,hy⟩) (ball_subset_closedBall h)
  have hnot (z : Plane) (hz : w ∈ ball z (clearance P z)) : z ≠ x.val := by
    intro he; exact hxout (he ▸ hz)
  have hznot (z : Plane) (hz : w ∈ ball z (clearance P z)) (y : T.StopNode) (hy : y.val ∈ T.child x.val) : z ≠ y.val := by
    intro he; exact hyout y hy (he ▸ hz)
  have htest (z : Plane) (hz : z ∈ medialAxis P) (hzw : w ∈ ball z (clearance P z)) :
      w ∈ T.actualSide₃ hα hαπ x ↔ z ∈ connectedComponentIn (medialAxis P \ {x.val}) A.z.val := by
    rw [T.actualSide_active₃ hα hαπ hx]
    exact A.chart.outer_disk_outward_iff₇ hα hαπ ⟨hz,hnot z hzw⟩ hzw hxout
  have hchildtest (z : Plane) (hz : z ∈ medialAxis P) (hzw : w ∈ ball z (clearance P z))
      (y : T.StopNode) (hy : y.val ∈ T.child x.val) :
      w ∉ T.actualSide₃ hα hαπ y ↔ z ∈ connectedComponentIn (medialAxis P \ {y.val}) x.val := by
    let hya := T.child_active₅ hx hy
    let B := T.activeSignedNode₃ hα hαπ hya
    have hstep := ((T.child_spec X).2.1 y.val hy).1
    have hxr := hstep.parent_on_root_side hp T.root.property x.property.1
    have ht : w ∈ T.actualSide₃ hα hαπ y ↔ z ∈ connectedComponentIn (medialAxis P \ {y.val}) B.z.val := by
      rw [T.actualSide_active₃ hα hαπ hya]
      exact B.chart.outer_disk_outward_iff₇ hα hαπ ⟨hz,hznot z hzw y hy⟩ hzw (hyout y hy)
    constructor
    · intro hn
      by_contra hc
      have ho : OutwardMedialStep P T.root.val y.val z := ⟨⟨hz,hznot z hzw y hy⟩,fun h => hc (connectedComponentIn_eq hxr ▸ h)⟩
      obtain ⟨a,b,_,hab⟩ := T.active_pair₃ hya
      exact hn (ht.mpr (hp.outward_branch_unique₃ hproper y.property.1
        ⟨T.root.property,Ne.symm y.property.2⟩ B.outward ho ⟨a,b,hab⟩))
    · intro hc hW
      have hzB := ht.mp hW
      apply B.outward.2
      rw [connectedComponentIn_eq hxr,connectedComponentIn_eq hc,← connectedComponentIn_eq hzB]
      exact mem_connectedComponentIn B.z.property
  rw [T.shell_eq_actual_sides₅ hα hαπ hx]
  constructor
  · rintro ⟨hW,havoid⟩
    have hwP : w ∈ P := by
      have hwA := hW
      rw [T.actualSide_active₃ hα hαπ hx] at hwA
      exact (((A.chart.toOpenCutSide hα hαπ).partition ▸ Or.inl hwA) : w ∈ P \ cutInterior A.σ).1
    have hUnion : w ∈ ⋃ z ∈ medialAxis P, ball z (clearance P z) := hp.iUnion_medialDisks.symm ▸ hwP
    obtain ⟨z,hz,hzw⟩ := mem_iUnion₂.mp hUnion
    have hc (c : Plane) (hcy : c ∈ T.child x.val) : z ∈ connectedComponentIn (medialAxis P \ {c}) x.val := by
      obtain ⟨n,hn⟩ := hx
      have hlevel : c ∈ medialStopLevel T.child T.root.val ((n+1)+1) := mem_iUnion₂.mpr ⟨x.val,hn,hcy⟩
      let y : T.StopNode := ⟨c,T.positive_level_mem_punctured hlevel⟩
      exact (hchildtest z hz hzw y hcy).mp (fun h => havoid (mem_iUnion.mpr ⟨⟨y,hcy⟩,Or.inl h⟩))
    have hxC : x.val ∉ T.child x.val := fun h => ((T.child_spec X).2.1 x.val h).1.1.2 rfl
    exact ⟨z,⟨hp.mem_uncut_of_parent_sides₇ x.property.1 hz (Ne.symm (hnot z hzw)) _ hc hxC,(htest z hz hzw).mp hW⟩,hzw⟩
  · rintro ⟨z,⟨hu,hb⟩,hzw⟩
    have hz := (connectedComponentIn_subset _ _ hb).1
    refine ⟨(htest z hz hzw).mpr hb,?_⟩
    intro h
    obtain ⟨y,hy⟩ := mem_iUnion.mp h
    have hparent := connectedComponentIn_mono x.val (sdiff_subset_sdiff_right (singleton_subset_iff.mpr y.property)) hu
    rcases hy with hW|hcut
    · exact ((hchildtest z hz hzw y.val y.property).mpr hparent) hW
    · obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hcut
      exact hyout y.val y.property (((T.cuts_spec y.val).1.2.2.1 τ hτ).2.2.2.2 hwτ)

/-- A closure point in the polygon, away from all incident cuts, is
already in the shell. No local connectedness of the shell is required. -/
theorem OpenCutSide₂.closure_shell_mem₇ {σ : Curve} {ι : Type*} {τ : ι → Curve}
    (A : OpenCutSide₂ P σ) (B : ∀ i, OpenCutSide₂ P (τ i)) {w : Plane}
    (hw : w ∈ closure (A.shell₅ B)) (hwP : w ∈ P) (hσ : w ∉ cutInterior σ)
    (hτ : ∀ i, w ∉ cutInterior (τ i)) : w ∈ A.shell₅ B := by
  have hwA : w ∈ closure A.outward := closure_mono (show A.shell₅ B ⊆ A.outward from sdiff_subset) hw
  have hpart : w ∈ A.outward ∪ A.other := A.partition.symm ▸ ⟨hwP,hσ⟩
  have hA : w ∈ A.outward := hpart.elim id (fun h => (disjoint_left.mp
    (disjoint_open_of_disjoint_closure_side A.other_open A.separated) hwA h).elim)
  rw [A.shell_eq_inter₅ B]
  refine ⟨hA,mem_iInter.mpr fun i => ?_⟩
  have hsub : A.shell₅ B ⊆ (B i).other := by
    rw [A.shell_eq_inter₅ B]
    exact fun _ hv => mem_iInter.mp hv.2 i
  have hwB := closure_mono hsub hw
  have hpartB : w ∈ (B i).outward ∪ (B i).other := (B i).partition.symm ▸ ⟨hwP,hτ i⟩
  exact hpartB.elim (fun h => (disjoint_left.mp
    (disjoint_open_of_disjoint_closure_side (B i).outward_open (B i).separated.symm) hwB h).elim) id

/-- There are no mysterious additional interior frontier pieces: the
frontier of the actual shell in P consists only of incident cuts.
This is an inclusion, not an equality. -/
theorem RegularMedialStoppingTree.frontier_shell_in_incident₇
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) {w : Plane}
    (hw : w ∈ frontier (T.shell₅ hα hαπ hx)) :
    w ∈ frontier P ∨ w ∈ cutUnion (T.cuts x) ∨
      ∃ y : T.StopNode, y.val ∈ T.child x.val ∧ w ∈ cutUnion (T.cuts y) := by
  classical
  let A := T.activeSignedNode₃ hα hαπ hx
  let J := {y : T.StopNode // y.val ∈ T.child x.val}
  let B (y : J) := T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)
  let U := A.chart.toOpenCutSide hα hαπ
  let V (y : J) := (B y).chart.toOpenCutSide hα hαπ
  have hcl : w ∈ closure (U.shell₅ V) := frontier_subset_closure hw
  have hsub : U.shell₅ V ⊆ P := by
    intro v hv
    have hvP : v ∈ P \ cutInterior A.σ := U.partition ▸ Or.inl hv.1
    exact hvP.1
  have hwclP := closure_mono hsub hcl
  by_cases hP : w ∈ frontier P
  · exact Or.inl hP
  have hwP : w ∈ P := by
    by_contra hn
    exact hP (by rw [frontier,hp.1.interior_eq]; exact ⟨hwclP,hn⟩)
  by_cases hA : w ∈ cutInterior A.σ
  · exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨A.σ,A.σmem,hA⟩))
  by_cases hB : ∃ y : J, w ∈ cutInterior (B y).σ
  · obtain ⟨y,hy⟩ := hB
    exact Or.inr (Or.inr ⟨y.val,y.property,mem_iUnion₂.mpr ⟨(B y).σ,(B y).σmem,hy⟩⟩)
  have hmem := U.closure_shell_mem₇ V hcl hwP hA (fun i h => hB ⟨i,h⟩)
  have hno : w ∉ T.shell₅ hα hαπ hx := by
    rw [frontier,(T.shell_open₆ hα hαπ hx).interior_eq] at hw
    exact hw.2
  exact (hno hmem).elim

/-- The ordinary (polygon) boundary part of a positive shell is supported
by a disk from its OWN uncut outgoing subtree, apart from incident
contacts and medial-axis boundary leaves. Moreover the local portion of
that disk actually lies in the shell, not just in P. -/
theorem RegularMedialStoppingTree.shell_boundary_contact₇
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) {w : Plane}
    (hwQ : w ∈ closure (T.shell₅ hα hαπ hx)) (hwF : w ∈ frontier P)
    (hwleaf : w ∉ closure (medialAxis P)) (hwx : w ∉ medialContacts P x.val)
    (hwy : ∀ y ∈ T.child x.val, w ∉ medialContacts P y) :
    ∃ z ∈ (T.activeSignedNode₃ hα hαπ hx).uncutBranch₇,
      w ∈ medialContacts P z ∧
      ball z (clearance P z) ∩ T.shellDiskExterior₇ x ⊆ T.shell₅ hα hαπ hx := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let S := A.uncutBranch₇
  let U := T.shellDiskExterior₇ x
  have hS : S ⊆ medialAxis P := fun _ hz => (connectedComponentIn_subset _ _ hz.2).1
  have hwU : w ∈ U := by
    refine ⟨fun h => hwx (frontier_closedBall_contact₇ hp.1 hwF h),mem_iInter.mpr fun y h => ?_⟩
    exact hwy y.val y.property (frontier_closedBall_contact₇ hp.1 hwF h)
  have hU := T.shellDiskExterior_open₇ x
  have hwcl : w ∈ closure (⋃ z ∈ S, ball z (clearance P z)) := by
    apply mem_closure_iff_nhds.mpr
    intro N hN
    obtain ⟨v,hv,hvQ⟩ := mem_closure_iff_nhds.mp hwQ (N ∩ U) (inter_mem hN (hU.mem_nhds hwU))
    obtain ⟨z,hz,hvB⟩ := (T.shell_disk_cover₇ hα hαπ hx hv.2).mp hvQ
    exact ⟨v,hv.1,mem_iUnion₂.mpr ⟨z,hz,hvB⟩⟩
  obtain ⟨z,hz,hzw⟩ := hp.closed_disks_cover_closure_restricted₇ hS hwcl
  have hzMcl := closure_mono hS hz
  have hzP : z ∈ P := by
    by_contra hn
    have hd : clearance P z = 0 := infDist_zero_of_mem hn
    have he : w = z := dist_le_zero.mp (hd ▸ mem_closedBall.mp hzw)
    exact hwleaf (he.symm ▸ hzMcl)
  obtain ⟨_,_,_,_,hF,hne,_⟩ := hp.exists_indexed_frontier
  have hzM := medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne hzP hzMcl
  have hcontact := frontier_closedBall_contact₇ hp.1 hwF hzw
  have hzx : z ≠ x.val := fun h => hwx (h ▸ hcontact)
  have hzchild : z ∉ T.child x.val := fun h => hwy z h hcontact
  have hxchild : x.val ∉ T.child x.val := fun h => ((T.child_spec ⟨x.val,x.property.1⟩).2.1 x.val h).1.1.2 rfl
  have hu : z ∈ uncutMedialSubtree P x.val (T.child x.val) :=
    component_mem_of_closure₇ ⟨x.property.1,hxchild⟩ ⟨hzM,hzchild⟩ (closure_mono inter_subset_left hz)
  have hb : z ∈ connectedComponentIn (medialAxis P \ {x.val}) A.z.val :=
    component_mem_of_closure₇ A.z.property ⟨hzM,hzx⟩ (closure_mono inter_subset_right hz)
  refine ⟨z,⟨hu,hb⟩,hcontact,?_⟩
  intro v hv
  exact (T.shell_disk_cover₇ hα hαπ hx hv.2).mpr ⟨z,⟨hu,hb⟩,hv.1⟩

/-- There is ONE finite exception set for the ordinary boundary of each
positive shell. It contains the polygon vertices and incident contacts. -/
theorem RegularMedialStoppingTree.shell_boundary_finite_exceptions₇
    (T : RegularMedialStoppingTree hp hproper lo hi α) (x : T.StopNode) :
    ∃ E : Set Plane, E.Finite ∧ ∀ w ∈ frontier P, w ∉ E →
      w ∉ closure (medialAxis P) ∧ w ∉ medialContacts P x.val ∧
        ∀ y ∈ T.child x.val, w ∉ medialContacts P y := by
  obtain ⟨_,v,_,hV⟩ := hp.exists_medialAxis_boundary_vertex_cover
  obtain ⟨_,_,_,_,hF,_,_⟩ := hp.exists_indexed_frontier
  let E := range v ∪ medialContacts P x.val ∪ ⋃ y ∈ T.child x.val, medialContacts P y
  have hE : E.Finite := ((finite_range v).union (medialContacts_finite_of_indexed_frontier hp.1 hF x.val).1).union
    (((T.child_spec ⟨x.val,x.property.1⟩).1).biUnion fun y _ => (medialContacts_finite_of_indexed_frontier hp.1 hF y).1)
  refine ⟨E,hE,fun w hw hn => ⟨?_,?_,?_⟩⟩
  · intro h
    exact hn (Or.inl (Or.inl (hV ⟨h,fun hP => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hw hP⟩)))
  · exact fun h => hn (Or.inl (Or.inr h))
  · exact fun y hy h => hn (Or.inr (mem_iUnion₂.mpr ⟨y,hy,h⟩))

/-- Actual local lower circular support in the STORED parent chart at all
ordinary polygon-boundary points except a finite set. Includes the
supporting disk portion inside the actual shell. -/
theorem RegularMedialStoppingTree.shell_boundary_controlled₇
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hhi : hi ≤ 1/2)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) :
    let A := T.activeSignedNode₃ hα hαπ hx
    ∃ E : Set Plane, E.Finite ∧ ∀ w ∈ closure (T.shell₅ hα hαπ hx), w ∈ frontier P → w ∉ E →
      ∃ z : ↥(medialAxis P \ {x.val}), z.val ∈ A.uncutBranch₇ ∧
        w ∈ medialContacts P z.val ∧
        w ∈ rootMedialFarArc hp x.property.1 hproper z ∧
        ControlledMedialDisk hp x.property.1 hproper A.chart.pole (T.threshold ⟨x.val,x.property.1⟩).toNNReal z ∧
        (signedSupportChart x.val A.chart.pole w - bishopDiskCenter (e₇.symm x.val) (e₇.symm A.chart.pole)
          (e₇.symm z.val) (clearance P z.val)).im < 0 ∧
        ball z.val (clearance P z.val) ∩ T.shellDiskExterior₇ x ⊆ T.shell₅ hα hαπ hx := by
  intro A
  obtain ⟨E,hE,hExc⟩ := T.shell_boundary_finite_exceptions₇ x
  refine ⟨E,hE,?_⟩
  intro w hwQ hwF hwn
  obtain ⟨hwl,hwx,hwy⟩ := hExc w hwF hwn
  obtain ⟨z,hz,hcontact,hlocal⟩ := T.shell_boundary_contact₇ hα hαπ hx hwQ hwF hwl hwx hwy
  let Z : ↥(medialAxis P \ {x.val}) := ⟨z,connectedComponentIn_subset _ _ hz.2⟩
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have ho : OutwardMedialStep P T.root.val x.val z := by
    refine ⟨Z.property,?_⟩
    intro h
    apply A.outward.2
    rw [connectedComponentIn_eq h,← connectedComponentIn_eq hz.2]
    exact mem_connectedComponentIn A.z.property
  have hbranch : medialBranchOf Z = medialBranchOf A.z := Subtype.ext (connectedComponentIn_eq hz.2).symm
  have hpole : A.chart.pole = T.pole X (medialBranchOf Z) := by rw [A.pole_eq,hbranch]
  have hctl := (T.controlled_uncut_branch hhi X (medialBranchOf Z) Z (mem_connectedComponentIn Z.property) ho hz.1).2
  have hfar := contact_mem_rootMedialFarArc hp X.property hproper Z hcontact
  have hneg := T.uncut_farArc_lower₆ hhi X Z ho hz.1 w hfar
  refine ⟨Z,hz,hcontact,hfar,?_,?_,hlocal⟩
  · rw [hpole]; exact hctl
  · rw [hpole]; exact hneg

end
end Mo510489
