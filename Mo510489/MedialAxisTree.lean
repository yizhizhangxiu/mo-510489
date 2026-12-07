import Mo510489.EmbeddedArcGraph
import Mo510489.MedialAxisNoLoops

/-! # The finite tree of the polygonal medial axis -/

namespace Mo510489

open Set Metric SimpleGraph
open OMA.S_mo_510489

noncomputable section

/-- The actual embedded arcs of the medial-axis closure give a finite tree.
The domain omits just the boundary leaves from the underlying set. -/
theorem JordanPolygon.exists_medialAxis_tree_with_quadratic {P : Set Plane} (hp : JordanPolygon P)
    (selected : Finset Plane := ∅) :
    ∃ E : EmbeddedArcGraph (closure (medialAxis P)),
      E.graph.IsTree ∧
      medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j ∧
      (∀ x ∈ selected, x ∈ medialAxis P → x ∈ E.vertices) ∧
      (∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w) ∧
      ∀ j, HasQuadraticParam (E.curve j) := by
  obtain ⟨J, f, a, b, vs, hfin, hf, hdisV, hdis, hmed, hcover, hsel, hleaf, hquad⟩ :=
    hp.exists_medialAxis_embedded_graph_with_boundary_leaves_with_quadratic selected
  let E : EmbeddedArcGraph (closure (medialAxis P)) := {
    vertices := vs
    Edge := J
    finite_edge := hfin
    curve := f
    left := a
    right := b
    continuous_curve := fun j => (hf j).1
    injective_curve := fun j => (hf j).2.1
    left_lt_right := fun j => (hf j).2.2.1
    left_mem := fun j => (hf j).2.2.2.1
    right_mem := fun j => (hf j).2.2.2.2
    interior_disjoint_vertices := hdisV
    interior_pairwise_disjoint := hdis
    cover := hcover }
  refine ⟨E, E.graph_isTree hp.isPathConnected_closure_medialAxis.isConnected
    (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h), hmed, hsel, ?_, hquad⟩
  intro v hvP
  obtain ⟨j, hj, hu⟩ := hleaf v.val v.property hvP
  have hor : E.source j = v ∨ E.target j = v := hj.imp Subtype.ext Subtype.ext
  have hedge {w : E.Vertex} (hw : E.graph.Adj v w) :
      (E.source j = v ∧ E.target j = w) ∨ (E.source j = w ∧ E.target j = v) := by
    obtain ⟨i, hi⟩ := hw
    have hie : f i (a i) = v.val ∨ f i (b i) = v.val := hi.elim
      (fun h => Or.inl (congrArg Subtype.val h.1)) (fun h => Or.inr (congrArg Subtype.val h.2))
    exact hu i hie ▸ hi
  rcases hor with he | he
  · refine ⟨E.target j, ⟨j, Or.inl ⟨he, rfl⟩⟩, ?_⟩
    intro w hw
    exact (hedge hw).elim (fun h => h.2.symm)
      (fun h => (E.source_ne_target j (he.trans h.2.symm)).elim)
  · refine ⟨E.source j, ⟨j, Or.inr ⟨rfl, he⟩⟩, ?_⟩
    intro w hw
    exact (hedge hw).elim (fun h => (E.source_ne_target j (h.1.trans he.symm)).elim)
      (fun h => h.1.symm)

theorem JordanPolygon.exists_medialAxis_tree {P : Set Plane} (hp : JordanPolygon P)
    (selected : Finset Plane := ∅) :
    ∃ E : EmbeddedArcGraph (closure (medialAxis P)),
      E.graph.IsTree ∧
      medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j ∧
      (∀ x ∈ selected, x ∈ medialAxis P → x ∈ E.vertices) ∧
      ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w := by
  obtain ⟨E, htree, hmed, hs, hleaf, _⟩ := hp.exists_medialAxis_tree_with_quadratic selected
  exact ⟨E, htree, hmed, hs, hleaf⟩

/-- Deleting a tree edge puts every chosen root on exactly one side.
This orients the edge toward the root. -/
theorem tree_edge_root_side {V : Type} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} (h : G.Adj u v) (r : V) :
    (G.deleteEdges {s(u, v)}).Reachable r u ↔ ¬ (G.deleteEdges {s(u, v)}).Reachable r v := by
  let H := G.deleteEdges {s(u, v)}
  have huv : ¬ H.Reachable u v :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic) h)
  have hside {x y : V} (p : G.Walk x y) :
      H.Reachable y u ∨ H.Reachable y v → H.Reachable x u ∨ H.Reachable x v := by
    induction p with
    | nil => exact id
    | @cons x y _ hadj _ ih =>
      intro hnext
      by_cases he : s(x, y) = s(u, v)
      · rcases Sym2.eq_iff.mp he with hu | hv
        · exact Or.inl (hu.1.symm ▸ Reachable.refl u)
        · exact Or.inr (hv.1.symm ▸ Reachable.refl v)
      · have hy : H.Reachable x y := (deleteEdges_adj.mpr ⟨hadj, he⟩).reachable
        exact (ih hnext).imp (hy.trans ·) (hy.trans ·)
  constructor
  · exact fun hu hv => huv (hu.symm.trans hv)
  · intro hv
    obtain ⟨p⟩ := hG.connected r u
    exact (hside p (Or.inl (Reachable.refl u))).resolve_right hv

/-- A non-root vertex has one adjacent vertex on the root side of their
edge. It is the second vertex of the unique simple path to the root. -/
theorem tree_existsUnique_neighbor_toward_root {V : Type} {G : SimpleGraph V}
    (hG : G.IsTree) {u r : V} (hur : u ≠ r) :
    ∃! v, G.Adj u v ∧ (G.deleteEdges {s(u, v)}).Reachable r v := by
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath u r
  have hn := Walk.not_nil_of_ne hur (p := p)
  have hadj := p.adj_snd hn
  have htail : s(u, p.snd) ∉ p.tail.edges := by
    have ht := hp.isTrail
    rw [← Walk.cons_tail_eq p hn, Walk.isTrail_cons] at ht
    exact ht.2
  have hreach : (G.deleteEdges {s(u, p.snd)}).Reachable p.snd r :=
    reachable_deleteEdges_iff_exists_walk.mpr ⟨p.tail, htail⟩
  refine ⟨p.snd, ⟨hadj, hreach.symm⟩, ?_⟩
  intro v hv
  have hnot : ¬ (G.deleteEdges {s(u, v)}).Reachable u r :=
    fun h => ((tree_edge_root_side hG hv.1 r).mp h.symm) hv.2
  exact hp.eq_snd_of_mem_edges (p.mem_edges_of_not_reachable_deleteEdges hnot)

/-- The simple tree path between two interior vertices never visits an
omitted boundary leaf. -/
theorem medialAxisTree_path_vertices_mem {P : Set Plane}
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {u v : E.Vertex} (hu : u.val ∈ P) (hv : v.val ∈ P)
    {p : E.graph.Walk u v} (hp : p.IsPath) {w : E.Vertex} (hw : w ∈ p.support) : w.val ∈ P := by
  by_contra hn
  have hwu : w ≠ u := fun he => hn (he.symm ▸ hu)
  have hwv : w ≠ v := fun he => hn (he.symm ▸ hv)
  have hs : (E.graph.neighborSet w).Subsingleton :=
    fun _ ha _ hb => (hleaf w hn).unique ha hb
  exact hp.isTrail.not_mem_support_of_subsingleton_neighborSet hwu hwv hs hw

/-- The geometric image of the tree path between interior vertices lies
entirely in the medial axis, including all its closed arcs. -/
theorem medialAxisTree_path_image_subset {P : Set Plane}
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {u v : E.Vertex} (hu : u.val ∈ P) (hv : v.val ∈ P)
    {p : E.graph.Walk u v} (hp : p.IsPath) : E.walkImage p ⊆ medialAxis P := by
  have hvertex {w : E.Vertex} (hw : w ∈ p.support) : w.val ∈ medialAxis P :=
    Eq.mpr (congrArg (fun s : Set Plane => w.val ∈ s) hmed)
      (Or.inl ⟨w.property, medialAxisTree_path_vertices_mem hleaf hu hv hp hw⟩)
  rintro x (⟨w, hw, rfl⟩ | hx)
  · exact hvertex hw
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  rcases (E.mem_closedArc_iff j.val x).mp hj with h | h | h
  · exact h.symm ▸ hvertex (p.fst_mem_support_of_mem_edges j.property)
  · exact h.symm ▸ hvertex (p.snd_mem_support_of_mem_edges j.property)
  · exact hmed.symm ▸ Or.inr (mem_iUnion.mpr ⟨j.val, h⟩)

end

end Mo510489

