import Mo510489.BishopStopCuts
import Mo510489.BishopMovingFarArc

/-! # Support disks on different branches of a punctured medial tree -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

noncomputable section

private theorem outside_mem_slit {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {x z : Plane} (hz : z ∈ P) (ho : clearance P x ≤ dist z x) :
    z ∈ P \ medialSpokes P x := by
  refine ⟨hz,fun he => ?_⟩
  have h := ball_clearance_subset_of_mem_medialSpokes hp.1 he
  exact ho.not_gt (mem_ball.mp (h (mem_ball_self (clearance_pos hp.1 hproper hz))))

/-- The part of a branch disk outside the open root disk belongs to the
component of the branch center after the root contact spokes are removed. -/
theorem JordanPolygon.outer_medialDisk_subset_spokeComponent {P : Set Plane}
    (hp : JordanPolygon P) {x y : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    ball y (clearance P y) \ ball x (clearance P x) ⊆
      connectedComponentIn (P \ medialSpokes P x) y := by
  let D := ball y (clearance P y)
  let R := clearance P x
  let W := P \ medialSpokes P x
  have hDP : D ⊆ P := ball_clearance_subset P y
  intro w hw
  have hwout : R ≤ dist w x := le_of_not_gt hw.2
  by_cases hdis : Disjoint D (ball x R)
  · have hDW : D ⊆ W := fun z hz => outside_mem_slit hp hproper (hDP hz)
      (le_of_not_gt (fun h => disjoint_left.mp hdis hz (mem_ball.mpr h)))
    exact (convex_ball _ _).isPreconnected.subset_connectedComponentIn
      (mem_ball_self (clearance_pos hp.1 hproper hy.1.1)) hDW hw.1
  obtain ⟨v,hvD,hv⟩ := not_disjoint_iff_nonempty_inter.mp hdis
  let f := AffineMap.lineMap (k := ℝ) w v
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hfD : MapsTo f (Icc (0 : ℝ) 1) D := fun t ht =>
    (convex_ball _ _).segment_subset hw.1 hvD (lineMap_mem_segment ℝ w v ht)
  let T := Icc (0 : ℝ) 1 ∩ (fun t => dist (f t) x) ⁻¹' {R}
  have hT : IsCompact T := isCompact_Icc.inter_right
    (isClosed_singleton.preimage (hf.dist continuous_const))
  have hne : T.Nonempty := by
    have hi : R ∈ Icc (dist (f 1) x) (dist (f 0) x) := by
      simpa [f] using And.intro (mem_ball.mp hv).le hwout
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one (hf.dist continuous_const).continuousOn hi
    exact ⟨t,ht,he⟩
  obtain ⟨t,ht,htmin⟩ := hT.exists_isLeast hne
  have hfront : f t ∈ sphere x R := mem_sphere.mpr ht.2
  have hN : f t ∈ medialNearArc hp hx hy hproper :=
    mem_medialNearArc_of_mem_closedBall hp hx hy hproper (hDP (hfD ht.1)) hfront
      (ball_subset_closedBall (hfD ht.1))
  have hC : f t ∈ connectedComponentIn W y :=
    (hp.mem_medialNearArc_iff_spokeComponent hx hy hproper ⟨hfront,fun h =>
      disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) h.1 (hDP (hfD ht.1))⟩).mp hN
  have hpre : f '' Icc 0 t ⊆ W := by
    rintro _ ⟨s,hs,rfl⟩
    apply outside_mem_slit hp hproper (hDP (hfD ⟨hs.1,hs.2.trans ht.1.2⟩))
    by_contra! hslt
    obtain ⟨u,hu,heu⟩ := intermediate_value_Icc' hs.1 (hf.dist continuous_const).continuousOn
      (show R ∈ Icc (dist (f s) x) (dist (f 0) x) from ⟨hslt.le,by simpa [f] using hwout⟩)
    have htu := htmin (show u ∈ T from ⟨⟨hu.1,hu.2.trans (hs.2.trans ht.1.2)⟩,heu⟩)
    have he : u = s := le_antisymm hu.2 (hs.2.trans htu)
    exact hslt.ne (he ▸ heu)
  have hcm := (isPreconnected_Icc.image f hf.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem f (right_mem_Icc.mpr ht.1.1)) hpre
    (mem_image_of_mem f (left_mem_Icc.mpr ht.1.1))
  rw [← connectedComponentIn_eq hC] at hcm
  simpa [f] using hcm

private theorem nearArc_subset_freeCircle {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    medialNearArc hp hx hy hproper ⊆ sphere x (clearance P x) \ medialContacts P x := by
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨a,_,hN⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx v
  rw [← hv,hN]
  exact connectedComponentIn_subset _ _

/-- Distinct punctured medial branches can have overlapping support disks
only in the interior of the ancestor disk. -/
theorem JordanPolygon.inter_medialDisks_subset_of_different_branches {P : Set Plane}
    (hp : JordanPolygon P) {x y z : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y) :
    ball y (clearance P y) ∩ ball z (clearance P z) ⊆ ball x (clearance P x) := by
  intro w hw
  by_contra hout
  have hyw := hp.outer_medialDisk_subset_spokeComponent hx hy hproper ⟨hw.1,hout⟩
  have hzw := hp.outer_medialDisk_subset_spokeComponent hx hz hproper ⟨hw.2,hout⟩
  have heq := (connectedComponentIn_eq hyw).trans (connectedComponentIn_eq hzw).symm
  apply hdiff
  apply (medialNearArc_eq_iff_puncturedMedialComponent hp hx hy hz hproper).mp
  ext v
  by_cases hv : v ∈ sphere x (clearance P x) \ medialContacts P x
  · rw [hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hv,
      hp.mem_medialNearArc_iff_spokeComponent hx hz hproper hv,heq]
  · exact iff_of_false (fun h => hv (nearArc_subset_freeCircle hp hx hy hproper h))
      (fun h => hv (nearArc_subset_freeCircle hp hx hz hproper h))

/-- Cuts in the support disks of two distinct branches can intersect only
inside the intervening ancestor disk. -/
theorem JordanPolygon.inter_branchCuts_subset_ancestorDisk {P : Set Plane}
    (hp : JordanPolygon P) {x y z : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y)
    {σ τ : Curve} (hσ : cutInterior σ ⊆ ball y (clearance P y))
    (hτ : cutInterior τ ⊆ ball z (clearance P z)) :
    cutInterior σ ∩ cutInterior τ ⊆ ball x (clearance P x) :=
  (inter_subset_inter hσ hτ).trans
    (hp.inter_medialDisks_subset_of_different_branches hx hy hz hproper hdiff)

/-- Across different branches one disk disjoint from the ancestor suffices
to separate the cuts, regardless of the distance between the two centers. -/
theorem JordanPolygon.disjoint_branchCuts_of_ancestor_disk_disjoint {P : Set Plane}
    (hp : JordanPolygon P) {x y z : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y)
    {σ τ : Curve} (hσ : cutInterior σ ⊆ ball y (clearance P y))
    (hτ : cutInterior τ ⊆ ball z (clearance P z))
    (hdis : Disjoint (ball y (clearance P y)) (ball x (clearance P x))) :
    Disjoint (cutInterior σ) (cutInterior τ) := by
  apply disjoint_left.mpr
  intro w hw hv
  exact disjoint_left.mp hdis (hσ hw)
    (hp.inter_branchCuts_subset_ancestorDisk hx hy hz hproper hdiff hσ hτ ⟨hw,hv⟩)

end

end Mo510489
