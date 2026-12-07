import Mo510489.BishopContactStopDistance
import Mo510489.BishopCutLocalFiniteness

/-! # Local finiteness from branchwise stopping sequences -/

namespace Mo510489

open Set Metric Filter SimpleGraph
open scoped Topology
open OMA.S_mo_510489 (Plane)

noncomputable section

/-- A convergent medial branch leaving the polygon has only finitely many
centers above any fixed positive clearance. This also counts repeated centers
as separate visits when passing to the finite initial index segment. -/
theorem finite_high_clearance_of_branch_exit {P : Set Plane} (s : ℕ → medialAxis P)
    {z : Plane} (hout : z ∉ P) (hlim : Tendsto (fun n => (s n).val) atTop (𝓝 z))
    {d : ℝ} (hd : 0 < d) :
    (range s ∩ {x : medialAxis P | d ≤ clearance P x.val}).Finite := by
  have hzero : clearance P z = 0 := infDist_zero_of_mem hout
  have hcl : Tendsto (fun n => clearance P (s n).val) atTop (𝓝 (clearance P z)) :=
    ((continuous_infDist_pt Pᶜ).tendsto z).comp hlim
  rw [hzero] at hcl
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hcl.eventually_lt_const hd)
  apply ((finite_Iio N).image s).subset
  rintro _ ⟨⟨n,rfl⟩,hn⟩
  exact ⟨n,lt_of_not_ge (fun h => (hN n h).not_ge hn),rfl⟩

/-- Actual consecutive angular stops on a convergent branch cannot supply
infinitely many centers at a positive clearance. -/
theorem finite_high_clearance_of_bishop_stops {P : Set Plane} (hp : JordanPolygon P)
    (s : ℕ → medialAxis P) {κ C : ℝ} (hκ : 0 < κ)
    (hstep : ∀ n, ContactChordStep P κ C (s n).val (s (n+1)).val)
    {z : Plane} (hlim : Tendsto (fun n => (s n).val) atTop (𝓝 z))
    {d : ℝ} (hd : 0 < d) :
    (range s ∩ {x : medialAxis P | d ≤ clearance P x.val}).Finite :=
  finite_high_clearance_of_branch_exit s (notMem_of_tendsto_contact_chord_steps hp hκ hstep hlim) hlim hd

/-- A set of distinct centers covered by finitely many branches is locally
finite in the medial axis if each branch has finitely many centers above each
positive clearance floor. The cover may overlap on common prefixes. -/
theorem locallyFinite_centers_of_finite_branch_cover {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {C : Set (medialAxis P)} {ι : Type*} [Finite ι]
    (B : ι → Set (medialAxis P)) (hcover : C ⊆ ⋃ i, B i)
    (hfin : ∀ i (d : ℝ), 0 < d → (B i ∩ {x : medialAxis P | d ≤ clearance P x.val}).Finite) :
    LocallyFinite (fun c : C => ({c.val} : Set (medialAxis P))) := by
  intro z
  let d := clearance P z.val / 2
  have hpos := clearance_pos ho hproper z.property.1
  have hd : 0 < d := half_pos hpos
  let V := {x : medialAxis P | d < clearance P x.val}
  have hV : V ∈ 𝓝 z := ((continuous_infDist_pt Pᶜ).comp continuous_subtype_val).continuousAt
    (Ioi_mem_nhds (show d < clearance P z.val from half_lt_self hpos))
  refine ⟨V,hV,?_⟩
  have H := finite_iUnion (fun i => hfin i d hd)
  apply (H.preimage (Subtype.val_injective.injOn (s := (Subtype.val : C → medialAxis P) ⁻¹' _))).subset
  rintro c ⟨w,hw,hwV⟩
  have he : w = c.val := hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover c.property)
  exact mem_iUnion.mpr ⟨i,hi,(show d < clearance P c.val.val from he ▸ hwV).le⟩

/-- Finite chains and convergent infinite chains of actual stops may be
combined across all branches of a finite cover, with shared centers counted
only once. -/
theorem JordanPolygon.locallyFinite_centers_of_stopping_branches {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ) {C : Set (medialAxis P)}
    {ι : Type*} [Finite ι] (B : ι → Set (medialAxis P)) (hcover : C ⊆ ⋃ i, B i)
    {κ K : ℝ} (hκ : 0 < κ)
    (hbranch : ∀ i, (B i).Finite ∨ ∃ (s : ℕ → medialAxis P) (z : Plane),
      B i ⊆ range s ∧ Tendsto (fun n => (s n).val) atTop (𝓝 z) ∧
      ∀ n, ContactChordStep P κ K (s n).val (s (n+1)).val) :
    LocallyFinite (fun c : C => ({c.val} : Set (medialAxis P))) := by
  apply locallyFinite_centers_of_finite_branch_cover hp.1 hproper B hcover
  intro i d hd
  rcases hbranch i with hf | ⟨s,z,hB,hl,hs⟩
  · exact hf.subset inter_subset_left
  · exact (finite_high_clearance_of_bishop_stops hp s hκ hs hl hd).subset
      (inter_subset_inter_left _ hB)

/-- Root-to-vertex walks cover every geometric edge of an embedded tree.
Deleting an edge makes one endpoint unreachable, so the walk to that
endpoint traverses the edge. -/
theorem EmbeddedArcGraph.cover_by_root_walks {K : Set Plane} (E : EmbeddedArcGraph K)
    (hE : E.graph.IsTree) (r : E.Vertex) (w : ∀ v : E.Vertex, E.graph.Walk r v) :
    K ⊆ ⋃ v, E.walkImage (w v) := by
  intro z hz
  rw [E.cover] at hz
  rcases hz with hv | he
  · exact mem_iUnion.mpr ⟨⟨z,hv⟩,E.vertex_mem_walkImage (w ⟨z,hv⟩).end_mem_support⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp he
  have hside := tree_edge_root_side hE (E.adj_endpoints j) r
  by_cases h : (E.graph.deleteEdges {s(E.source j,E.target j)}).Reachable r (E.source j)
  · have hm := (w (E.target j)).mem_edges_of_not_reachable_deleteEdges (hside.mp h)
    exact mem_iUnion.mpr ⟨E.target j,Or.inr (mem_iUnion.mpr ⟨⟨j,hm⟩,hj⟩)⟩
  · have hm := (w (E.source j)).mem_edges_of_not_reachable_deleteEdges h
    exact mem_iUnion.mpr ⟨E.source j,Or.inr (mem_iUnion.mpr ⟨⟨j,hm⟩,hj⟩)⟩

/-- On the actual finite medial tree it suffices to control the stops on
each root-to-vertex path. Different paths can share any number of stops. -/
theorem JordanPolygon.locallyFinite_centers_on_tree_paths {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ) {C : Set (medialAxis P)}
    {E : EmbeddedArcGraph (closure (medialAxis P))} (hE : E.graph.IsTree)
    (r : E.Vertex) (w : ∀ v : E.Vertex, E.graph.Walk r v) {κ K : ℝ} (hκ : 0 < κ)
    (hbranch : ∀ v, let B := {x ∈ C | x.val ∈ E.walkImage (w v)}
      B.Finite ∨ ∃ (s : ℕ → medialAxis P) (z : Plane), B ⊆ range s ∧
        Tendsto (fun n => (s n).val) atTop (𝓝 z) ∧
        ∀ n, ContactChordStep P κ K (s n).val (s (n+1)).val) :
    LocallyFinite (fun c : C => ({c.val} : Set (medialAxis P))) := by
  apply hp.locallyFinite_centers_of_stopping_branches hproper
    (fun v => {x ∈ C | x.val ∈ E.walkImage (w v)}) _ hκ hbranch
  intro x hx
  obtain ⟨v,hv⟩ := mem_iUnion.mp (E.cover_by_root_walks hE r w (subset_closure x.property))
  exact mem_iUnion.mpr ⟨v,hx,hv⟩

end

end Mo510489
