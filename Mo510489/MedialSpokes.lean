import Mo510489.MedialAxisRetraction
import Mathlib.Analysis.Convex.StrictConvexBetween

/-! # Fibers of the medial projection and punctured medial trees -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

noncomputable section

/-- The segments joining a medial center to its boundary contacts. -/
def medialSpokes (P : Set Plane) (x : Plane) : Set Plane :=
  ⋃ a ∈ medialContacts P x, segment ℝ x a

private theorem contact_notMem {P : Set Plane} (ho : IsOpen P) {y a : Plane}
    (ha : a ∈ medialContacts P y) : a ∉ P :=
  fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) ha.1 h

/-- An included centered disk shares its boundary contacts with the
containing disk. Its center lies on the segment from the larger center
to each such contact. -/
theorem contact_and_mem_segment_of_ball_clearance_subset {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x y a : Plane} (hy : y ∈ P)
    (ha : a ∈ medialContacts P y) (hsub : ball y (clearance P y) ⊆ ball x (clearance P x)) :
    a ∈ medialContacts P x ∧ y ∈ segment ℝ x a := by
  have hR := (containing_ball_center_ray ho hproper hy ha hsub (ball_clearance_subset P x)).1
  have hya : dist y a = clearance P y := (dist_comm _ _).trans (mem_sphere.mp ha.2)
  have hle : clearance P x ≤ dist x a := infDist_le_dist_of_mem (contact_notMem ho ha)
  have he : dist x y + dist y a = dist x a := by
    apply le_antisymm
    · rwa [hya, ← hR]
    · exact dist_triangle _ _ _
  have haEq : dist a x = clearance P x := by rw [dist_comm a x, ← he, hya, hR]
  exact ⟨⟨ha.1, mem_sphere.mpr haEq⟩, mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp he)⟩

/-- Any point of the segment from a disk center to a contact has its own
centered disk contained in the original disk. -/
theorem ball_clearance_subset_of_mem_medialSpokes {P : Set Plane} (ho : IsOpen P)
    {x y : Plane} (hy : y ∈ medialSpokes P x) :
    ball y (clearance P y) ⊆ ball x (clearance P x) := by
  unfold medialSpokes at hy
  obtain ⟨a, ha, hseg⟩ := mem_iUnion₂.mp hy
  have he : dist x y + dist y a = dist x a := dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp hseg)
  have hxa : dist x a = clearance P x := (dist_comm _ _).trans (mem_sphere.mp ha.2)
  have hle : clearance P y ≤ dist y a := infDist_le_dist_of_mem (contact_notMem ho ha)
  apply ball_subset_ball'
  rw [dist_comm y x]
  linarith only [he, hxa, hle]

/-- The fiber of the medial projection is exactly the part in the domain
of the contact segments. -/
theorem medialProjection_val_eq_iff_mem_medialSpokes {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x : Plane} (hx : x ∈ medialAxis P)
    {f : P → medialAxis P}
    (hf : ∀ p : P, ball p.val (clearance P p.val) ⊆ ball (f p).val (clearance P (f p).val))
    (huniq : ∀ p : P, ∃! c, c ∈ medialAxis P ∧ ball p.val (clearance P p.val) ⊆ ball c (clearance P c))
    (y : P) : (f y).val = x ↔ y.val ∈ medialSpokes P x := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := medialContacts_nonempty hproper y.property
    have hsub := hf y
    rw [h] at hsub
    obtain ⟨ha', hy⟩ := contact_and_mem_segment_of_ball_clearance_subset ho hproper y.property ha hsub
    exact mem_iUnion₂.mpr ⟨a, ha', hy⟩
  · intro hy
    exact (huniq y).unique ⟨(f y).property, hf y⟩ ⟨hx, ball_clearance_subset_of_mem_medialSpokes ho hy⟩

private theorem ball_subset_along_projection_segment {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {y c z : Plane} (hy : y ∈ P)
    (hsub : ball y (clearance P y) ⊆ ball c (clearance P c))
    (hz : z ∈ segment ℝ c y) :
    z ∈ P ∧ ball z (clearance P z) ⊆ ball c (clearance P c) := by
  have hr := clearance_pos ho hproper hy
  have hbig := dist_add_le_of_ball_subset hr hsub
  have hp : 0 < clearance P c := hr.trans_le ((le_add_of_nonneg_left dist_nonneg).trans hbig)
  have hzP : z ∈ P := ball_clearance_subset P _
    ((convex_ball _ _).segment_subset (mem_ball_self hp) (hsub (mem_ball_self hr)) hz)
  obtain ⟨a, ha⟩ := medialContacts_nonempty hproper hy
  obtain ⟨hac, hyc⟩ := contact_and_mem_segment_of_ball_clearance_subset ho hproper hy ha hsub
  have hza : z ∈ segment ℝ c a :=
    (convex_segment c a).segment_subset (left_mem_segment ℝ _ _) hyc hz
  exact ⟨hzP, ball_clearance_subset_of_mem_medialSpokes ho (mem_iUnion₂.mpr ⟨a, hac, hza⟩)⟩


/-- A point outside the spokes can slide to its medial projection without
meeting the spokes. -/
theorem JordanPolygon.segment_medialProjection_subset_spokeComplement {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P)
    {f : P → medialAxis P}
    (hf : ∀ p : P, ball p.val (clearance P p.val) ⊆ ball (f p).val (clearance P (f p).val))
    (y : P) (hy : y.val ∉ medialSpokes P x) :
    segment ℝ (f y).val y.val ⊆ P \ medialSpokes P x := by
  have hproper : P ≠ univ := fun h =>
    hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
  obtain ⟨m, a, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  have huniq (p : P) :=
    existsUnique_medialDisk_extension_of_indexed_frontier hp.1 hproper hp.2.1 hF p.property
  intro z hz
  obtain ⟨hzP, hzB⟩ := ball_subset_along_projection_segment hp.1 hproper y.property (hf y) hz
  refine ⟨hzP, fun h => hy ?_⟩
  apply (medialProjection_val_eq_iff_mem_medialSpokes hp.1 hproper hx hf huniq y).mp
  exact (huniq ⟨z, hzP⟩).unique ⟨(f y).property, hzB⟩
    ⟨hx, ball_clearance_subset_of_mem_medialSpokes hp.1 h⟩

/-- The medial projection restricts to a homotopy equivalence after
removing the contact segments and their medial center, respectively. -/
theorem JordanPolygon.medialSpokeComplementHomotopyEquiv {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(P \ medialSpokes P x) ↥(medialAxis P \ {x})) := by
  let W := P \ medialSpokes P x
  let M := medialAxis P \ {x}
  have hp' : P ≠ univ := fun h => hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
  obtain ⟨m, a, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  let f := hp.exists_continuous_medialProjection.choose
  have hf := hp.exists_continuous_medialProjection.choose_spec
  have huniq (p : P) :=
    existsUnique_medialDisk_extension_of_indexed_frontier hp.1 hp' hp.2.1 hF p.property
  have hfib (p : P) : (f p).val = x ↔ p.val ∈ medialSpokes P x :=
    medialProjection_val_eq_iff_mem_medialSpokes hp.1 hp' hx hf.2 huniq p
  let incl (p : W) : P := ⟨p.val, p.property.1⟩
  let F (p : W) : M := ⟨(f (incl p)).val, (f (incl p)).property, fun h => p.property.2 ((hfib (incl p)).mp h)⟩
  have hW {y : Plane} (hy : y ∈ M) : y ∈ W := by
    refine ⟨hy.1.1, fun h => hy.2 ?_⟩
    exact (medialAxis_ball_maximal hp.1 hp' hy.1 (ball_clearance_subset_of_mem_medialSpokes hp.1 h)
      (ball_clearance_subset P x)).1.symm
  let G (p : M) : W := ⟨p.val, hW p.property⟩
  have hFcont : Continuous F := (continuous_subtype_val.comp (hf.1.comp
    (continuous_subtype_val.subtype_mk (fun p : W => p.property.1)))).subtype_mk _
  have hGcont : Continuous G := continuous_subtype_val.subtype_mk _
  let H (z : unitInterval × W) : Plane := AffineMap.lineMap (F z.2).val z.2.val z.1.val
  have hH : Continuous H := by
    have hc : Continuous fun z : unitInterval × W => (F z.2).val :=
      continuous_subtype_val.comp (hFcont.comp continuous_snd)
    unfold H
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hHW (z : unitInterval × W) : H z ∈ W := by
    let y := incl z.2
    have h := ball_subset_along_projection_segment hp.1 hp' y.property (hf.2 y)
      (lineMap_mem_segment ℝ (f y).val y.val z.1.property)
    change H z ∈ P ∧ ball (H z) (clearance P (H z)) ⊆ ball (f y).val (clearance P (f y).val) at h
    refine ⟨h.1, ?_⟩
    intro hsp
    have he : (f y).val = x := (huniq ⟨H z, h.1⟩).unique
      ⟨(f y).property, h.2⟩ ⟨hx, ball_clearance_subset_of_mem_medialSpokes hp.1 hsp⟩
    exact (F z.2).property.2 he
  refine ⟨{
    toFun := ⟨F, hFcont⟩
    invFun := ⟨G, hGcont⟩
    left_inv := ⟨{
      toFun := fun z => ⟨H z, hHW z⟩
      continuous_toFun := hH.subtype_mk hHW
      map_zero_left := fun p => Subtype.ext (AffineMap.lineMap_apply_zero _ _)
      map_one_left := fun p => Subtype.ext (AffineMap.lineMap_apply_one _ _) }⟩
    right_inv := ?_ }⟩
  have he : (⟨F, hFcont⟩ : C(W, M)).comp ⟨G, hGcont⟩ = ContinuousMap.id M := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    exact (medialAxis_ball_maximal hp.1 hp' p.property.1 (hf.2 (incl (G p)))
      (ball_clearance_subset P (F (G p)).val)).1
  exact he.symm ▸ ContinuousMap.Homotopic.refl _

end

end Mo510489
