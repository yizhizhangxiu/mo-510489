import Mo510489.BishopRegularStops

/-! # Selection of an ordinary two-contact root for a polygon -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 (Plane)

/-- Finite medial centers would give a finite cover by closed support
disks. Each meets the polygon boundary in finitely many contact points,
whereas even the first polygon side has infinitely many points. -/
theorem JordanPolygon.infinite_medialAxis {P : Set Plane} (hp : JordanPolygon P) :
    (medialAxis P).Infinite := by
  intro hfinite
  obtain ⟨m,v,hm,_,hF,hne,_⟩ := hp.exists_indexed_frontier
  have hfiniteF : (frontier P).Finite := by
    apply (hfinite.biUnion (fun x _ => (medialContacts_finite_of_indexed_frontier hp.1 hF x).1)).subset
    intro z hz
    have hcl := frontier_subset_closure hz
    rw [← hp.iUnion_medialDisks,hfinite.closure_biUnion] at hcl
    obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.mp hcl
    have hle := mem_closedBall.mp (closure_ball_subset_closedBall hz')
    have hnot : z ∉ P := (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1)) hz
    have hge : clearance P x ≤ dist z x := (infDist_le_dist_of_mem hnot).trans_eq (dist_comm x z)
    exact mem_iUnion₂.mpr ⟨x,hx,hz,mem_sphere.mpr (le_antisymm hle hge)⟩
  let i : Fin m := ⟨0,by omega⟩
  have hside : segment ℝ (v i.castSucc) (v i.succ) ⊆ frontier P := by
    rw [hF]
    exact fun _ hz => mem_iUnion.mpr ⟨i,hz⟩
  have hs := hfiniteF.subset hside
  rw [segment_eq_image_lineMap] at hs
  exact ((Icc_infinite (zero_lt_one : (0:ℝ) < 1)).image
    (AffineMap.lineMap_injective (k := ℝ) (hne i)).injOn) hs

/-- One may start the construction at a point where the maximal disk
has exactly two contacts. This keeps the root's thickened hull a bigon. -/
theorem JordanPolygon.exists_two_contact_root {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ) :
    ∃ r ∈ medialAxis P, ∃ a b : Plane, a ≠ b ∧ medialContacts P r = {a,b} := by
  classical
  by_contra! hn
  apply hp.infinite_medialAxis
  exact (hp.finite_multiple_contact_centers hproper).subset fun r hr =>
    ⟨hr,fun ⟨a,b,hab,hpair⟩ => hn r hr a b hab hpair⟩

end Mo510489
