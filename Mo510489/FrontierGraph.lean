import Mo510489.GridBoundary
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# The finite graph drawn by elementary frontier segments

The ordered geometric edges determine a simple graph on their endpoints.
After the local degree-two check, Mathlib supplies the cycle of each
nontrivial connected component.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

def frontierVertices (edges : Finset (Plane × Plane)) : Finset Plane := by
  classical
  exact edges.biUnion fun e => {e.1, e.2}

def frontierGraph (edges : Finset (Plane × Plane)) : SimpleGraph (frontierVertices edges) where
  Adj a b := a ≠ b ∧ ((a.val, b.val) ∈ edges ∨ (b.val, a.val) ∈ edges)
  symm := by
    constructor
    intro _ _ h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro _ h
    exact h.1 rfl

/-- Each nondegenerate segment from the frontier list gives a graph edge. -/
theorem frontierGraph_edge {edges : Finset (Plane × Plane)} {a b : Plane}
    (h : (a, b) ∈ edges) (hne : a ≠ b) :
    ∃ x y : frontierVertices edges, x.val = a ∧ y.val = b ∧ (frontierGraph edges).Adj x y := by
  classical
  let x : frontierVertices edges := ⟨a, Finset.mem_biUnion.mpr ⟨(a, b), h, by simp⟩⟩
  let y : frontierVertices edges := ⟨b, Finset.mem_biUnion.mpr ⟨(a, b), h, by simp⟩⟩
  exact ⟨x, y, rfl, rfl, ⟨fun he => hne (congrArg Subtype.val he), Or.inl h⟩⟩

/-- The segment of an adjacency lies in the given frontier. -/
theorem frontierGraph_adj_segment_subset {F : Set Plane} {edges : Finset (Plane × Plane)}
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {a b : frontierVertices edges} (h : (frontierGraph edges).Adj a b) :
    segment ℝ a.val b.val ⊆ F := by
  rw [hF]
  rcases h.2 with he | he
  · exact fun _ hx => mem_iUnion.mpr ⟨(a.val, b.val), mem_iUnion.mpr ⟨he, hx⟩⟩
  · rw [segment_symm ℝ a.val b.val]
    exact fun _ hx => mem_iUnion.mpr ⟨(b.val, a.val), mem_iUnion.mpr ⟨he, hx⟩⟩

/-- A point on the frontier just off a grid vertex belongs to a unique
elementary edge, with the vertex as one of its endpoints. -/
theorem existsUnique_frontier_edge_of_nearby_point {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p q : Plane} {i : Fin 2} (hp : p ∈ gridVertices L) (hq : q ∈ F)
    (hqi : q i ∉ L i) (hsame : ∀ j, j ≠ i → q j = p j)
    (hnear : ∀ u ∈ L i, u ∈ uIcc (p i) (q i) → u = p i) :
    ∃! e : Plane × Plane, e ∈ edges ∧ IsGridEdge L e.1 e.2 ∧
      q ∈ openSegment ℝ e.1 e.2 ∧ (p = e.1 ∨ p = e.2) := by
  rw [hF] at hq
  obtain ⟨e, hqe⟩ := mem_iUnion.mp hq
  obtain ⟨he, hqe⟩ := mem_iUnion.mp hqe
  have hgrid : IsGridEdge L e.1 e.2 := by
    rcases hedges e he with ⟨heq, hg⟩ | hg
    · rw [← heq, segment_same] at hqe
      exact (hqi ((mem_singleton_iff.mp hqe).symm ▸ hg i)).elim
    · exact hg
  have hopen : q ∈ openSegment ℝ e.1 e.2 := by
    have h := hqe
    rw [← insert_endpoints_openSegment] at h
    rcases mem_insert_iff.mp h with h | h
    · exact (hqi (h.symm ▸ hgrid.1 i)).elim
    · rcases mem_insert_iff.mp h with h | h
      · exact (hqi (h.symm ▸ hgrid.2.1 i)).elim
      · exact h
  refine ⟨e, ⟨he, hgrid, hopen, hgrid.endpoint_of_nearby_point hp hqe hqi hsame hnear⟩, ?_⟩
  intro f hf
  by_contra hne
  exact disjoint_left.mp (hf.2.1.disjoint_openSegment hgrid hne) hf.2.2.1 hqe

/-- When the frontier graph is locally of degree two, a component with
an edge has a cycle covering its vertices. -/
theorem frontierGraph_exists_component_cycle {edges : Finset (Plane × Plane)}
    (hdegree : (frontierGraph edges).IsCycles) {a b : frontierVertices edges}
    (hab : (frontierGraph edges).Adj a b) :
    ∃ w : (frontierGraph edges).Walk a a, w.IsCycle ∧
      w.toSubgraph.verts = ((frontierGraph edges).connectedComponentMk a).supp := by
  exact hdegree.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp rfl ⟨b, hab⟩

end

end Mo510489
