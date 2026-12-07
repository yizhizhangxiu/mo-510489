import Mo510489.BishopRootBranchIncident
import Mo510489.BishopShellForwardSupport

/-! Initial-shell disk coverage and actual ordinary boundary support.
Candidate, not kernel checked here. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₁₀ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

def RegularMedialStoppingTree.rootBranchUncut₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (z : ↥(medialAxis P \ {T.root.val})) : Set Plane :=
  uncutMedialSubtree P T.root.val (T.child T.root.val) ∩ connectedComponentIn (medialAxis P \ {T.root.val}) z.val

def RegularMedialStoppingTree.rootBranchExterior₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α) : Set Plane :=
  (closedBall T.root.val (clearance P T.root.val))ᶜ ∩ ⋂ y : T.child T.root.val, (closedBall y.val (clearance P y.val))ᶜ

theorem RegularMedialStoppingTree.rootBranchExterior_open₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α) :
    IsOpen T.rootBranchExterior₁₀ := by
  let : Finite ↥(T.child T.root.val) := ((T.child_spec T.root).1).to_subtype
  exact isClosed_closedBall.isOpen_compl.inter (isOpen_iInter_of_finite fun _ => isClosed_closedBall.isOpen_compl)

/-- Exact coverage away from ALL first-generation closed disks. First
stops in other branches are handled by the tree separation theorem. -/
theorem RegularMedialStoppingTree.rootBranch_disk_cover₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ) {w : Plane}
    (hw : w ∈ T.rootBranchExterior₁₀) :
    w ∈ T.rootBranchShell₁₀ hα hαπ L ↔ ∃ v ∈ T.rootBranchUncut₁₀ z, w ∈ ball v (clearance P v) := by
  let X := T.root
  let W := L.toOpenCutSide hα hαπ
  let V (i : T.RootBranchChild₁₀ z) := (T.rootBranchChildNode₁₀ hα hαπ i).chart.toOpenCutSide hα hαπ
  have hxout : w ∉ ball X.val (clearance P X.val) := fun h => hw.1 (ball_subset_closedBall h)
  have hyout (y : T.StopNode) (hy : y.val ∈ T.child X.val) : w ∉ ball y.val (clearance P y.val) :=
    fun h => (mem_iInter.mp hw.2 ⟨y.val,hy⟩) (ball_subset_closedBall h)
  have hnot (v : Plane) (hv : w ∈ ball v (clearance P v)) : v ≠ X.val := by
    intro he; exact hxout (he ▸ hv)
  have hznot (v : Plane) (hv : w ∈ ball v (clearance P v)) (y : T.StopNode) (hy : y.val ∈ T.child X.val) : v ≠ y.val := by
    intro he; exact hyout y hy (he ▸ hv)
  have htest (v : Plane) (hv : v ∈ medialAxis P) (hvw : w ∈ ball v (clearance P v)) :
      w ∈ W.outward ↔ v ∈ connectedComponentIn (medialAxis P \ {X.val}) z.val :=
    L.outer_disk_outward_iff₇ hα hαπ ⟨hv,hnot v hvw⟩ hvw hxout
  have hchildtest (z : Plane) (hz : z ∈ medialAxis P) (hzw : w ∈ ball z (clearance P z))
      (y : T.StopNode) (hy : y.val ∈ T.child X.val) :
      w ∉ T.actualSide₃ hα hαπ y ↔ z ∈ connectedComponentIn (medialAxis P \ {y.val}) X.val := by
    let hya := T.first_child_active₁₀ hy
    let B := T.activeSignedNode₃ hα hαπ hya
    have hstep := ((T.child_spec X).2.1 y.val hy).1
    have hxr := hstep.parent_on_root_side hp T.root.property X.property
    have ht : w ∈ T.actualSide₃ hα hαπ y ↔ z ∈ connectedComponentIn (medialAxis P \ {y.val}) B.z.val := by
      rw [T.actualSide_active₃ hα hαπ hya]
      exact B.chart.outer_disk_outward_iff₇ hα hαπ ⟨hz,hznot z hzw y hy⟩ hzw (hyout y hy)
    constructor
    · intro hn
      by_contra hc
      have ho : OutwardMedialStep P T.root.val y.val z := ⟨⟨hz,hznot z hzw y hy⟩,hc⟩
      obtain ⟨a,b,_,hab⟩ := T.active_pair₃ hya
      exact hn (ht.mpr (hp.outward_branch_unique₃ hproper y.property.1
        ⟨T.root.property,Ne.symm y.property.2⟩ B.outward ho ⟨a,b,hab⟩))
    · intro hc hW
      have hzB := ht.mp hW
      apply B.outward.2
      rw [connectedComponentIn_eq hc,← connectedComponentIn_eq hzB]
      exact mem_connectedComponentIn B.z.property
  change w ∈ W.shell₅ V ↔ _
  rw [OpenCutSide₂.shell_eq_inter₅]
  constructor
  · rintro ⟨hW,havoid⟩
    have hwP : w ∈ P := (((W.partition ▸ Or.inl hW) : w ∈ P \ cutInterior σ)).1
    have hUnion : w ∈ ⋃ v ∈ medialAxis P, ball v (clearance P v) := hp.iUnion_medialDisks.symm ▸ hwP
    obtain ⟨v,hv,hvw⟩ := mem_iUnion₂.mp hUnion
    have hb := (htest v hv hvw).mp hW
    have hc (c : Plane) (hcy : c ∈ T.child X.val) : v ∈ connectedComponentIn (medialAxis P \ {c}) X.val := by
      have hlevel : c ∈ medialStopLevel T.child T.root.val 1 := by
        rw [medialStopLevel_one₃]; exact hcy
      let y : T.StopNode := ⟨c,T.positive_level_mem_punctured hlevel⟩
      by_cases hcb : c ∈ connectedComponentIn (medialAxis P \ {X.val}) z.val
      · let i : T.RootBranchChild₁₀ z := ⟨y,hcy,hcb⟩
        have hother : w ∈ (V i).other := mem_iInter.mp havoid i
        apply (hchildtest v hv hvw y hcy).mp
        rw [T.actualSide_active₃ hα hαπ (T.first_child_active₁₀ hcy)]
        exact fun h => disjoint_left.mp (V i).separated h hother
      · have hcm := ((T.child_spec X).2.1 c hcy).1.1
        apply hp.opposite_branch_in_ancestor_component X.property hcm ⟨hv,hnot v hvw⟩
        intro hvc
        apply hcb
        rw [connectedComponentIn_eq hb,← connectedComponentIn_eq hvc]
        exact mem_connectedComponentIn hcm
    have hxC : X.val ∉ T.child X.val := fun h => ((T.child_spec X).2.1 X.val h).1.1.2 rfl
    exact ⟨v,⟨hp.mem_uncut_of_parent_sides₇ X.property hv (Ne.symm (hnot v hvw)) _ hc hxC,hb⟩,hvw⟩
  · rintro ⟨v,⟨hu,hb⟩,hvw⟩
    have hv := (connectedComponentIn_subset _ _ hb).1
    refine ⟨(htest v hv hvw).mpr hb,mem_iInter.mpr fun i => ?_⟩
    have hparent := connectedComponentIn_mono X.val (sdiff_subset_sdiff_right (singleton_subset_iff.mpr i.property.1)) hu
    have hno := (hchildtest v hv hvw i.val i.property.1).mpr hparent
    rw [T.actualSide_active₃ hα hαπ (T.first_child_active₁₀ i.property.1)] at hno
    have hcut : w ∉ cutInterior (T.rootBranchChildNode₁₀ hα hαπ i).σ := fun h => hyout i.val i.property.1
      (((T.rootBranchChildNode₁₀ hα hαπ i).chart.cut_zero hα hαπ).1 h)
    have hpart : w ∈ (V i).outward ∪ (V i).other := (V i).partition.symm ▸ ⟨ball_clearance_subset P v hvw,hcut⟩
    exact hpart.elim (fun h => (hno h).elim) id

theorem RegularMedialStoppingTree.rootBranch_boundary_contact₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ) {w : Plane}
    (hwQ : w ∈ closure (T.rootBranchShell₁₀ hα hαπ L)) (hwF : w ∈ frontier P)
    (hwleaf : w ∉ closure (medialAxis P)) (hwx : w ∉ medialContacts P T.root.val)
    (hwy : ∀ y ∈ T.child T.root.val, w ∉ medialContacts P y) :
    ∃ z ∈ T.rootBranchUncut₁₀ z₀,
      w ∈ medialContacts P z ∧
      ball z (clearance P z) ∩ T.rootBranchExterior₁₀ ⊆ T.rootBranchShell₁₀ hα hαπ L := by
  let S := T.rootBranchUncut₁₀ z₀
  let U := T.rootBranchExterior₁₀
  have hS : S ⊆ medialAxis P := fun _ hz => (connectedComponentIn_subset _ _ hz.2).1
  have hwU : w ∈ U := by
    refine ⟨fun h => hwx (frontier_closedBall_contact₇ hp.1 hwF h),mem_iInter.mpr fun y h => ?_⟩
    exact hwy y.val y.property (frontier_closedBall_contact₇ hp.1 hwF h)
  have hU := T.rootBranchExterior_open₁₀
  have hwcl : w ∈ closure (⋃ z ∈ S, ball z (clearance P z)) := by
    apply mem_closure_iff_nhds.mpr
    intro N hN
    obtain ⟨v,hv,hvQ⟩ := mem_closure_iff_nhds.mp hwQ (N ∩ U) (inter_mem hN (hU.mem_nhds hwU))
    obtain ⟨z,hz,hvB⟩ := (T.rootBranch_disk_cover₁₀ hα hαπ L hv.2).mp hvQ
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
  have hzx : z ≠ T.root.val := fun h => hwx (h ▸ hcontact)
  have hzchild : z ∉ T.child T.root.val := fun h => hwy z h hcontact
  have hxchild : T.root.val ∉ T.child T.root.val := fun h => ((T.child_spec T.root).2.1 T.root.val h).1.1.2 rfl
  have hu : z ∈ uncutMedialSubtree P T.root.val (T.child T.root.val) :=
    component_mem_of_closure₇ ⟨T.root.property,hxchild⟩ ⟨hzM,hzchild⟩ (closure_mono inter_subset_left hz)
  have hb : z ∈ connectedComponentIn (medialAxis P \ {T.root.val}) z₀.val :=
    component_mem_of_closure₇ z₀.property ⟨hzM,hzx⟩ (closure_mono inter_subset_right hz)
  refine ⟨z,⟨hu,hb⟩,hcontact,?_⟩
  intro v hv
  exact (T.rootBranch_disk_cover₁₀ hα hαπ L hv.2).mpr ⟨z,⟨hu,hb⟩,hv.1⟩

theorem RegularMedialStoppingTree.rootBranch_boundary_finite_exceptions₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) :
    ∃ E : Set Plane, E.Finite ∧ ∀ w ∈ frontier P, w ∉ E →
      w ∉ closure (medialAxis P) ∧ w ∉ medialContacts P T.root.val ∧
        ∀ y ∈ T.child T.root.val, w ∉ medialContacts P y := by
  obtain ⟨_,v,_,hV⟩ := hp.exists_medialAxis_boundary_vertex_cover
  obtain ⟨_,_,_,_,hF,_,_⟩ := hp.exists_indexed_frontier
  let E := range v ∪ medialContacts P T.root.val ∪ ⋃ y ∈ T.child T.root.val, medialContacts P y
  have hE : E.Finite := ((finite_range v).union (medialContacts_finite_of_indexed_frontier hp.1 hF T.root.val).1).union
    (((T.child_spec T.root).1).biUnion fun y _ => (medialContacts_finite_of_indexed_frontier hp.1 hF y).1)
  refine ⟨E,hE,fun w hw hn => ⟨?_,?_,?_⟩⟩
  · intro h
    exact hn (Or.inl (Or.inl (hV ⟨h,fun hP => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hw hP⟩)))
  · exact fun h => hn (Or.inl (Or.inr h))
  · exact fun y hy h => hn (Or.inr (mem_iUnion₂.mpr ⟨y,hy,h⟩))

theorem RegularMedialStoppingTree.rootBranch_boundary_controlled₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hhi : hi ≤ 1/2)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z₀)) :
    ∃ E : Set Plane, E.Finite ∧ ∀ w ∈ closure (T.rootBranchShell₁₀ hα hαπ L), w ∈ frontier P → w ∉ E →
      ∃ z : ↥(medialAxis P \ {T.root.val}), z.val ∈ T.rootBranchUncut₁₀ z₀ ∧
        w ∈ medialContacts P z.val ∧
        w ∈ rootMedialFarArc hp T.root.property hproper z ∧
        ControlledMedialDisk hp T.root.property hproper L.pole (T.threshold T.root).toNNReal z ∧
        (signedSupportChart T.root.val L.pole w - bishopDiskCenter (e₁₀.symm T.root.val) (e₁₀.symm L.pole)
          (e₁₀.symm z.val) (clearance P z.val)).im < 0 ∧
        ball z.val (clearance P z.val) ∩ T.rootBranchExterior₁₀ ⊆ T.rootBranchShell₁₀ hα hαπ L := by
  obtain ⟨E,hE,hExc⟩ := T.rootBranch_boundary_finite_exceptions₁₀
  refine ⟨E,hE,?_⟩
  intro w hwQ hwF hwn
  obtain ⟨hwl,hwx,hwy⟩ := hExc w hwF hwn
  obtain ⟨z,hz,hcontact,hlocal⟩ := T.rootBranch_boundary_contact₁₀ hα hαπ L hwQ hwF hwl hwx hwy
  let Z : ↥(medialAxis P \ {T.root.val}) := ⟨z,connectedComponentIn_subset _ _ hz.2⟩
  let X : medialAxis P := T.root
  have ho : OutwardMedialStep P T.root.val T.root.val z := by
    refine ⟨Z.property,?_⟩
    rw [connectedComponentIn_eq_empty (show T.root.val ∉ medialAxis P \ {T.root.val} from fun h => h.2 rfl)] <;> simp
  have hbranch : medialBranchOf Z = medialBranchOf z₀ := Subtype.ext (connectedComponentIn_eq hz.2).symm
  have hpole : L.pole = T.pole X (medialBranchOf Z) := by rw [hL,hbranch]
  have hctl := (T.controlled_uncut_branch hhi X (medialBranchOf Z) Z (mem_connectedComponentIn Z.property) ho hz.1).2
  have hfar := contact_mem_rootMedialFarArc hp X.property hproper Z hcontact
  have hneg := T.uncut_farArc_lower₆ hhi X Z ho hz.1 w hfar
  refine ⟨Z,hz,hcontact,hfar,?_,?_,hlocal⟩
  · rw [hpole]; exact hctl
  · rw [hpole]; exact hneg
theorem RegularMedialStoppingTree.rootBranch_polygon_forward₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hlo : 0 < lo) (hhi : hi ≤ 1/2)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z₀)) :
    let J := signedSupportChart T.root.val L.pole
    ∃ E : Set Plane, E.Finite ∧ ∀ w ∈ closure (T.rootBranchShell₁₀ hα hαπ L), w ∈ frontier P → w ∉ E →
      ∀ d : ℂ, |d.re| < d.im → ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, J w+(t:ℂ)*d ∈ J '' T.rootBranchShell₁₀ hα hαπ L := by
  intro J
  obtain ⟨E,hE,hctl⟩ := T.rootBranch_boundary_controlled₁₀ hhi hα hαπ L hL
  obtain ⟨F,hF,hExc⟩ := T.rootBranch_boundary_finite_exceptions₁₀
  refine ⟨E∪F,hE.union hF,?_⟩
  intro w hw hwF hwEF d hd
  obtain ⟨_,hwx,hwy⟩ := hExc w hwF (fun h => hwEF (Or.inr h))
  obtain ⟨z,hz,_,hfar,hctrl,hneg,hlocal⟩ := hctl w hw hwF (fun h => hwEF (Or.inl h))
  let U := T.rootBranchExterior₁₀
  let C := bishopDiskCenter (e₁₀.symm T.root.val) (e₁₀.symm L.pole) (e₁₀.symm z.val) (clearance P z.val)
  let R := bishopDiskRadius (e₁₀.symm T.root.val) (e₁₀.symm L.pole) (e₁₀.symm z.val) (clearance P z.val)
  let X : medialAxis P := T.root
  have hθ : 0 ≤ T.threshold X := (hlo.trans (T.threshold_bounds X).1).le
  have hκ : ((T.threshold X).toNNReal:ℝ) ≤ 1/2 := by
    rw [Real.coe_toNNReal _ hθ]; exact (T.threshold_bounds X).2.le.trans hhi
  have hwU : w ∈ U := by
    refine ⟨fun h => hwx (frontier_closedBall_contact₇ hp.1 hwF h),mem_iInter.mpr fun y h => ?_⟩
    exact hwy y.val y.property (frontier_closedBall_contact₇ hp.1 hwF h)
  have hsafe : L.pole ∉ closedBall z.val (clearance P z.val) := by
    rw [hL]
    exact (T.pole_spec X (medialBranchOf z₀)).2 z hz.2
  have hws : w ≠ L.pole := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hwF (h.symm ▸ L.pole_mem.2)
  have hctrl' : 0 < R ∧ J '' ball z.val (clearance P z.val) = ball C R ∧
      (∀ v ∈ rootMedialFarArc hp T.root.property hproper z,
        J v ∈ sphere C R ∧ |(J v-C).re| < (T.threshold X).toNNReal*R) ∧
      MedialFarArcGraph hp T.root.property hproper L.pole (T.threshold X).toNNReal z := hctrl
  obtain ⟨hR,himage,hbound,_⟩ := hctrl'
  have hstrip : |(J w-C).re| ≤ R/2 := (hbound w hfar).2.le.trans (by
    linarith only [mul_le_mul_of_nonneg_right hκ hR.le])
  exact chart_forward_from_disk₈ (clearance_pos hp.1 hproper T.root.property.1) L.pole_mem.1 hws
    (T.rootBranchExterior_open₁₀) hwU (fun h => hsafe (ball_subset_closedBall h))
    himage hlocal hR (hbound w hfar).1 hneg hstrip hd

end
end Mo510489
