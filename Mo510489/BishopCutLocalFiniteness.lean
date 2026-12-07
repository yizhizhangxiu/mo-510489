import Mo510489.MedialAxisClosed
import Mo510489.BishopStopCuts
import Mathlib.Topology.Compactness.LocallyFinite

/-! # Local finiteness of cuts supported on locally finite medial centers -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

noncomputable section

/-- Points in a clearance disk have clearance at most twice the center clearance,
including on its boundary. -/
theorem clearance_le_twice_of_mem_closedBall {P : Set Plane} {c z : Plane}
    (hz : z ∈ closedBall c (clearance P c)) : clearance P z ≤ 2 * clearance P c := by
  have h : clearance P z ≤ clearance P c + dist z c := infDist_le_infDist_add_dist
  linarith only [h, mem_closedBall.mp hz]

/-- A positive clearance floor cuts out a compact subset of a bounded center locus
that is closed relative to the domain. -/
theorem compact_center_clearance_floor {A P : Set Plane} (hA : Bornology.IsBounded A)
    (hrel : closure A ∩ P ⊆ A) {d : ℝ} (hd : 0 < d) :
    IsCompact {a : A | d ≤ clearance P a.val} := by
  have hclosed : IsClosed {z : Plane | d ≤ clearance P z} :=
    isClosed_le continuous_const (continuous_infDist_pt Pᶜ)
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : (Subtype.val : A → Plane) '' {a : A | d ≤ clearance P a.val} =
      closure A ∩ {z : Plane | d ≤ clearance P z} := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨subset_closure a.property, ha⟩
    · rintro ⟨hc, hz⟩
      have hzP : z ∈ P := by
        by_contra h
        have hzero : clearance P z = 0 := infDist_zero_of_mem h
        exact (hd.trans_le hz).ne' hzero
      exact ⟨⟨z, hrel ⟨hc, hzP⟩⟩, hz, rfl⟩
  rw [he]
  exact hA.isCompact_closure.inter_right hclosed

/-- For any fixed positive floor there are only finitely many stopping indices
whose centers meet that floor. Multiplicities are counted by the indexing type. -/
theorem finite_centers_above_clearance {ι : Type*} {A P : Set Plane}
    (hA : Bornology.IsBounded A) (hrel : closure A ∩ P ⊆ A)
    (c : ι → A) (hloc : LocallyFinite (fun i => ({c i} : Set A))) {d : ℝ} (hd : 0 < d) :
    {i | d ≤ clearance P (c i).val}.Finite := by
  have h := hloc.finite_nonempty_inter_compact (compact_center_clearance_floor hA hrel hd)
  exact h.subset fun i hi => ⟨c i, rfl, hi⟩

/-- In a bounded relatively closed center locus, local finiteness of center singletons
implies local finiteness in the domain of their full closed clearance disks. -/
theorem locallyFinite_clearance_disks {ι : Type*} {A P : Set Plane}
    (ho : IsOpen P) (hproper : P ≠ univ) (hA : Bornology.IsBounded A)
    (hrel : closure A ∩ P ⊆ A) (c : ι → A)
    (hloc : LocallyFinite (fun i => ({c i} : Set A))) :
    LocallyFinite (fun i => (Subtype.val : P → Plane) ⁻¹' closedBall (c i).val (clearance P (c i).val)) := by
  intro x
  let R := clearance P x.val
  have hR : 0 < R := clearance_pos ho hproper x.property
  refine ⟨(Subtype.val : P → Plane) ⁻¹' ball x.val (R / 2),
    continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hR)), ?_⟩
  apply (finite_centers_above_clearance (P := P) hA hrel c hloc (show 0 < R / 4 by positivity)).subset
  rintro i ⟨z, hz, hzx⟩
  have hnear : dist x.val z.val < R / 2 := (dist_comm _ _).trans_lt (mem_ball.mp hzx)
  have hdiff : R ≤ clearance P z.val + dist x.val z.val := infDist_le_infDist_add_dist
  have hlarge := clearance_le_twice_of_mem_closedBall hz
  change R / 4 ≤ clearance P (c i).val
  linarith only [hnear, hdiff, hlarge]

/-- Attach finitely many indexed cuts to each of a locally finite family of supports. -/
theorem locallyFinite_finite_fiber_cuts {ι : Type*} {J : ι → Type*} [∀ i, Finite (J i)]
    {P : Set Plane} {D : ι → Set P} (hloc : LocallyFinite D) (γ : (i : ι) → J i → Curve)
    (hsupport : ∀ i j, (Subtype.val : P → Plane) ⁻¹' cutInterior (γ i j) ⊆ D i) :
    LocallyFinite (fun k : Σ i, J i => (Subtype.val : P → Plane) ⁻¹' cutInterior (γ k.1 k.2)) := by
  intro x
  obtain ⟨V, hV, hfin⟩ := hloc x
  refine ⟨V, hV, ?_⟩
  have H := hfin.biUnion (fun i _ => finite_range (Sigma.mk i : J i → Σ i, J i))
  apply H.subset
  rintro ⟨i,j⟩ ⟨z, hz, hzV⟩
  exact mem_iUnion₂.mpr ⟨i, ⟨z, hsupport i j hz, hzV⟩, j, rfl⟩

/-- For a Jordan polygon, local finiteness of centers in the medial axis suffices
to make the entire dependent family of supported cuts locally finite in the polygon. -/
theorem JordanPolygon.locallyFinite_supported_medial_cuts {ι : Type*} {J : ι → Type*}
    [∀ i, Finite (J i)] {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ)
    (c : ι → medialAxis P) (hloc : LocallyFinite (fun i => ({c i} : Set (medialAxis P))))
    (γ : (i : ι) → J i → Curve)
    (hsupport : ∀ i j, cutInterior (γ i j) ⊆ closedBall (c i).val (clearance P (c i).val)) :
    LocallyFinite (fun k : Σ i, J i => (Subtype.val : P → Plane) ⁻¹' cutInterior (γ k.1 k.2)) := by
  obtain ⟨m, v, _, _, hF, hne, _⟩ := hp.exists_indexed_frontier
  have hrel : closure (medialAxis P) ∩ P ⊆ medialAxis P :=
    fun _ hx => medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne hx.2 hx.1
  have hbound := hp.2.1.subset (show medialAxis P ⊆ P from fun _ hx => hx.1)
  exact locallyFinite_finite_fiber_cuts (locallyFinite_clearance_disks hp.1 hproper hbound hrel c hloc)
    γ (fun i j => preimage_mono (hsupport i j))

/-- The same conclusion indexed by the set of distinct curves, as used for polygon
decompositions and component openness. -/
theorem locallyFinite_range_cuts {ι : Type*} {P : Set Plane} (γ : ι → Curve)
    (hloc : LocallyFinite fun i => (Subtype.val : P → Plane) ⁻¹' cutInterior (γ i)) :
    LocallyFinite fun σ : range γ => (Subtype.val : P → Plane) ⁻¹' cutInterior σ.val :=
  LocallyFinite.of_comp_surjective (g := Set.rangeFactorization γ) Set.rangeFactorization_surjective hloc

/-- Choose the actual nonroot stop cuts simultaneously for an indexed, locally finite
family of centers. Each cut retains its contact endpoints and its side of the
contact geodesic. Local finiteness holds after taking the union over all centers. -/
theorem JordanPolygon.exists_locallyFinite_nonroot_stopCuts {ι : Type*} {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ) (c : ι → medialAxis P) (root : Plane)
    (hr : ∀ i, root ∈ medialAxis P \ {(c i).val})
    (hloc : LocallyFinite (fun i => ({c i} : Set (medialAxis P))))
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    ∃ q : ι → Plane, (∀ i, q i ∈ medialNearArc hp (c i).property (hr i) hproper) ∧
      let G i := boundedContactGaps (diskPoleCoordinate (c i).val (q i) '' medialContacts P (c i).val)
      (∀ i, (G i).Finite ∧ (G i).Nonempty) ∧ ∃ γ : (i : ι) → G i → Curve,
        (∀ i j, IsCrosscut P (γ i j) ∧
          Nonempty (NormalizedCut P (γ i j) (Real.pi ^ 2 / (2 * α)) (Real.sin α)) ∧
          (∃ a ∈ medialContacts P (c i).val, ∃ b ∈ medialContacts P (c i).val,
            diskPoleCoordinate (c i).val (q i) a = j.val.1 ∧ diskPoleCoordinate (c i).val (q i) b = j.val.2 ∧
            ({γ i j 0, γ i j 1} : Set Plane) = {a, b}) ∧
          cutInterior (γ i j) ⊆ ball (c i).val (clearance P (c i).val) ∧
          cutInterior (γ i j) ⊆ stopGapCap (c i).val (q i) j.val) ∧
        (∀ i, Pairwise fun j k => Disjoint (cutInterior (γ i j)) (cutInterior (γ i k))) ∧
        LocallyFinite (fun k : Σ i, G i => (Subtype.val : P → Plane) ⁻¹' cutInterior (γ k.1 k.2)) := by
  classical
  choose q hq hfin hne γ hc hdis using fun i =>
    exists_nonroot_stopGap_cuts hp (c i).property (hr i) hproper hα hαπ
  let G i := boundedContactGaps (diskPoleCoordinate (c i).val (q i) '' medialContacts P (c i).val)
  let (i : ι) : Finite (G i) := (hfin i).to_subtype
  refine ⟨q, hq, fun i => ⟨hfin i, hne i⟩, γ, hc, hdis, ?_⟩
  exact hp.locallyFinite_supported_medial_cuts hproper c hloc γ fun i j =>
    (hc i j).2.2.2.1.trans ball_subset_closedBall

end

end Mo510489
