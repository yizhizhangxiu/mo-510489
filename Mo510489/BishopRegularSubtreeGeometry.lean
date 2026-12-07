import Mo510489.BishopUncutSubtree
import Mo510489.BishopRegularStoppingTree

/-! # Far-arc graphs for one actual regular stopping tree -/

namespace Mo510489.RegularMedialStoppingTree

open Set Metric
open scoped NNReal
open OMA.S_mo_510489 (Plane Curve)

noncomputable section

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α)

/-- All disks in an uncut outgoing branch use the one pole and the one threshold
chosen by this tree at the fixed parent. -/
theorem controlled_uncut_branch (hhi : hi ≤ 1/2) (x : medialAxis P)
    (B : ↥(medialBranches P x.val)) (z : ↥(medialAxis P \ {x.val})) (hzB : z.val ∈ B.val)
    (hout : OutwardMedialStep P T.root.val x.val z.val)
    (hu : z.val ∈ uncutMedialSubtree P x.val (T.child x.val)) :
    rootFarArcSineMax hp x.property hproper (Complex.orthonormalBasisOneI.repr.symm (T.pole x B)) z < T.threshold x ∧
      ControlledMedialDisk hp x.property hproper (T.pole x B) (T.threshold x).toNNReal z := by
  obtain ⟨w,hw⟩ := B.property
  change connectedComponentIn (medialAxis P \ {x.val}) w.val = B.val at hw
  have hwz : z.val ∈ connectedComponentIn (medialAxis P \ {x.val}) w.val := by rwa [hw]
  have he : medialBranchOf z = B := Subtype.ext ((connectedComponentIn_eq hwz).symm.trans hw)
  have hl := below_threshold_on_uncut_subtree hp x.property hproper (T.pole x) (T.child x.val)
    (T.child_spec x).2.2 hout hu
  rw [he] at hl
  have hk := Real.coe_toNNReal _ ((rootFarArcSineMax_mem_unit hp x.property hproper _ z).1.trans hl.le)
  exact ⟨hl,controlledMedialDisk_of_below hp x.property hproper (T.pole_spec x B).1.1 z
    ((T.pole_spec x B).2 z hzB) _ (hk.trans_le ((T.threshold_bounds x).2.le.trans hhi)) (hl.trans_eq hk.symm)⟩

private theorem generation_of_child (x : medialAxis P) {c : ↥(medialAxis P \ {x.val})}
    (hc : c.val ∈ T.child x.val) : c ∈ rootStopGeneration hp x.property hproper (T.pole x) (T.threshold x) := by
  obtain ⟨w,hw,he⟩ := ((T.child_spec x).2.1 c.val hc).2.2.2
  exact (Subtype.ext he : w = c) ▸ hw

/-- At a child of this tree the maximum equals the exact parent threshold,
and an actual point of the far arc reaches the corresponding strip edge. -/
theorem controlled_child_endpoint (hhi : hi ≤ 1/2) (x : medialAxis P) (c : ↥(medialAxis P \ {x.val}))
    (hc : c.val ∈ T.child x.val) :
    let q := T.pole x (medialBranchOf c)
    rootFarArcSineMax hp x.property hproper (Complex.orthonormalBasisOneI.repr.symm q) c = T.threshold x ∧
      ThresholdMedialDisk hp x.property hproper q (T.threshold x).toNNReal c := by
  have hgen := T.generation_of_child x hc
  have he := hgen.1
  have hk := Real.coe_toNNReal _ ((rootFarArcSineMax_mem_unit hp x.property hproper _ c).1.trans he.le)
  refine ⟨he,thresholdMedialDisk_of_eq hp x.property hproper (T.pole_spec x _).1.1 c
    ((T.pole_spec x _).2 c (mem_connectedComponentIn c.property)) _ ?_ (he.trans hk.symm)⟩
  exact hk.trans_le ((T.threshold_bounds x).2.le.trans hhi)

/-- Along any simple medial path to this child every interior disk has the
strict strip estimate, with the same pole used at the endpoint. -/
theorem controlled_prefix_to_child (hhi : hi ≤ 1/2) (x : medialAxis P) (c : ↥(medialAxis P \ {x.val}))
    (hc : c.val ∈ T.child x.val) {a b : ℝ} {g : Curve} (hab : a ≤ b) (h₀ : g a = x.val)
    (h₁ : g b = c.val) (hg : ContinuousOn g (Icc a b)) (hinj : InjOn g (Icc a b))
    (hM : MapsTo g (Icc a b) (medialAxis P)) {s : ℝ} (hs : s ∈ Ioo a b) :
    let q := T.pole x (medialBranchOf c)
    ∃ z : ↥(medialAxis P \ {x.val}), z.val = g s ∧ medialBranchOf z = medialBranchOf c ∧
      rootFarArcSineMax hp x.property hproper (Complex.orthonormalBasisOneI.repr.symm q) z < T.threshold x ∧
      ControlledMedialDisk hp x.property hproper q (T.threshold x).toNNReal z := by
  have hgen := T.generation_of_child x hc
  have hk := Real.coe_toNNReal _ ((rootFarArcSineMax_mem_unit hp x.property hproper _ c).1.trans hgen.1.le)
  have hsml := hk.trans_le ((T.threshold_bounds x).2.le.trans hhi)
  have hg' : c ∈ rootStopGeneration hp x.property hproper (T.pole x) (T.threshold x).toNNReal := by rwa [hk]
  simpa only [hk] using controlled_disks_on_path_to_child hp x.property hproper (T.pole x) (T.pole_spec x)
    (T.threshold x).toNNReal hsml c hg' hab h₀ h₁ hg hinj hM hs

/-- A finite tree walk may end at a polygon boundary leaf. Until a child is
encountered each positive interior parameter has this same parent chart. -/
theorem controlled_prefix_before_leaf (hhi : hi ≤ 1/2)
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {x v : E.Vertex} (hx : x.val ∈ medialAxis P) {p : E.graph.Walk x v} (hinj : p.IsPath)
    {t : ℝ} (ht : t ∈ Ioo 0 (p.length : ℝ))
    (hactive : EmbeddedArcGraph.walkParameter H p t ∉ connectedComponentIn (medialAxis P \ {x.val}) T.root.val)
    (havoid : MapsTo (EmbeddedArcGraph.walkParameter H p) (Icc 0 t) (T.child x.val)ᶜ) :
    let X : medialAxis P := ⟨x.val,hx⟩
    ∃ z : ↥(medialAxis P \ {x.val}), z.val = EmbeddedArcGraph.walkParameter H p t ∧
      rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm (T.pole X (medialBranchOf z))) z < T.threshold X ∧
      ControlledMedialDisk hp hx hproper (T.pole X (medialBranchOf z)) (T.threshold X).toNNReal z := by
  intro X
  have hlow : T.threshold X ≤ (T.threshold X).toNNReal := by
    rw [Real.coe_toNNReal']; exact le_max_left _ _
  have hsmall : ((T.threshold X).toNNReal : ℝ) ≤ 1/2 := by
    rw [Real.coe_toNNReal']
    exact max_le ((T.threshold_bounds X).2.le.trans hhi) (by norm_num)
  obtain ⟨z,hz,hl,hg⟩ := controlled_disk_before_leaf hp hmed hleaf H hx hinj hproper (T.pole X)
    (T.pole_spec X) (T.child x.val) (T.threshold X).toNNReal hsmall
    (fun y hy hm => by
      have hm' := (T.child_spec X).2.2 y hy (hlow.trans hm)
      by_cases hθ : 0 ≤ T.threshold X
      · simpa only [Real.coe_toNNReal _ hθ] using hm'
      · obtain ⟨c,hc,_⟩ := hm'
        obtain ⟨w,hw,_⟩ := ((T.child_spec X).2.1 c hc).2.2.2
        exact (hθ ((rootFarArcSineMax_mem_unit hp hx hproper _ w).1.trans hw.1.le)).elim)
    ht hactive havoid
  rw [Real.coe_toNNReal',lt_max_iff] at hl
  exact ⟨z,hz,hl.resolve_right (not_lt_of_ge (rootFarArcSineMax_mem_unit hp hx hproper _ z).1),hg⟩

end

end Mo510489.RegularMedialStoppingTree
