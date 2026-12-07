import Mo510489.BishopCoherentStops
import Mo510489.BishopWalkParameter

/-! # Deleting an interior point of an embedded medial-tree edge -/

namespace Mo510489

open Set Metric SimpleGraph
open scoped Topology
open OMA.S_mo_510489 (Plane)

noncomputable section

namespace EmbeddedArcGraph

variable {K : Set Plane} (E : EmbeddedArcGraph K)

/-- The union of the full vertices and edges on one side after an edge is removed. -/
private def sideWithout (j : E.Edge) (B : Set E.Vertex) : Set Plane :=
  Subtype.val '' B ∪ ⋃ k : {k : E.Edge // k ≠ j ∧ E.source k ∈ B}, E.closedArc k.val

private theorem closed_sideWithout (j : E.Edge) (B : Set E.Vertex) : IsClosed (E.sideWithout j B) := by
  have := E.finite_edge
  exact ((toFinite B).image Subtype.val).isClosed.union
    (isClosed_iUnion_of_finite fun k => (isCompact_Icc.image (E.continuous_curve k.val)).isClosed)

private theorem vertex_mem_sideWithout (j : E.Edge) (B : Set E.Vertex)
    (hB : ∀ k ≠ j, E.source k ∈ B ↔ E.target k ∈ B) (v : E.Vertex) :
    v.val ∈ E.sideWithout j B ↔ v ∈ B := by
  constructor
  · rintro (⟨w, hw, he⟩ | h)
    · exact Subtype.ext he ▸ hw
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    rcases (E.mem_closedArc_iff k.val v.val).mp hk with he | he | he
    · exact (Subtype.ext he : v = E.source k.val).symm ▸ k.property.2
    · exact (Subtype.ext he : v = E.target k.val).symm ▸ (hB k.val k.property.1).mp k.property.2
    · exact (disjoint_left.mp (E.interior_disjoint_vertices k.val) he v.property).elim
  · intro hv
    exact Or.inl ⟨v,hv,rfl⟩

private theorem disjoint_sideWithout (j : E.Edge) (B : Set E.Vertex)
    (hB : ∀ k ≠ j, E.source k ∈ B ↔ E.target k ∈ B) :
    Disjoint (E.sideWithout j B) (E.sideWithout j Bᶜ) := by
  have hc (k) (hk : k ≠ j) : E.source k ∈ Bᶜ ↔ E.target k ∈ Bᶜ := not_congr (hB k hk)
  apply Set.disjoint_left.mpr
  intro z hL hR
  by_cases hz : z ∈ E.vertices
  · let v : E.Vertex := ⟨z,hz⟩
    exact (E.vertex_mem_sideWithout j Bᶜ hc v).mp hR ((E.vertex_mem_sideWithout j B hB v).mp hL)
  have arc (D : Set E.Vertex) (h : z ∈ E.sideWithout j D) :
      ∃ k : {k : E.Edge // k ≠ j ∧ E.source k ∈ D}, z ∈ E.openArc k.val := by
    rcases h with ⟨v, _, rfl⟩ | h
    · exact (hz v.property).elim
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    rcases (E.mem_closedArc_iff k.val z).mp hk with he | he | he
    · exact (hz (he.symm ▸ E.left_mem k.val)).elim
    · exact (hz (he.symm ▸ E.right_mem k.val)).elim
    · exact ⟨k,he⟩
  obtain ⟨k,hk⟩ := arc B hL
  obtain ⟨l,hl⟩ := arc Bᶜ hR
  have hne : k.val ≠ l.val := fun h => l.property.2 (h ▸ k.property.2)
  exact disjoint_left.mp (E.interior_pairwise_disjoint hne) hk hl

private theorem openArc_disjoint_sideWithout (j : E.Edge) (B : Set E.Vertex) :
    Disjoint (E.openArc j) (E.sideWithout j B) := by
  apply Set.disjoint_left.mpr
  rintro z hz (⟨v,_,rfl⟩ | h)
  · exact disjoint_left.mp (E.interior_disjoint_vertices j) hz v.property
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  exact disjoint_left.mp (E.openArc_disjoint_closedArc k.property.1.symm) hz hk

/-- Closed sides of a cut at parameter `s`. The sides overlap only at the
deleted point. Their vertex membership follows the combinatorial bridge. -/
theorem exists_closed_sides_at_edge_point (htree : E.graph.IsTree)
    (hno : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C)) (j : E.Edge) {s : ℝ}
    (hs : s ∈ Icc (E.left j) (E.right j)) :
    let H := E.graph.deleteEdges {s(E.source j, E.target j)}
    ∃ L R : Set Plane, IsClosed L ∧ IsClosed R ∧ K ⊆ L ∪ R ∧ L ∩ R ⊆ {E.curve j s} ∧
      (∀ v : E.Vertex, (H.Reachable (E.source j) v → v.val ∈ L) ∧
        (¬ H.Reachable (E.source j) v → v.val ∈ R)) ∧
      E.curve j '' Icc (E.left j) s ⊆ L ∧ E.curve j '' Icc s (E.right j) ⊆ R := by
  classical
  intro H
  let B : Set E.Vertex := {v | H.Reachable (E.source j) v}
  have hB (k : E.Edge) (hk : k ≠ j) : E.source k ∈ B ↔ E.target k ∈ B := by
    have hn : s(E.source k,E.target k) ≠ s(E.source j,E.target j) :=
      fun h => hk (E.edge_eq_of_same_endpoints hno (Sym2.eq_iff.mp h))
    have ha : H.Adj (E.source k) (E.target k) := deleteEdges_adj.mpr ⟨E.adj_endpoints k, hn⟩
    exact ⟨fun h => h.trans ha.reachable, fun h => h.trans ha.symm.reachable⟩
  have hsrc : E.source j ∈ B := Reachable.refl _
  have htgt : E.target j ∉ B := isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic)
    (E.adj_endpoints j))
  let L := E.sideWithout j B ∪ E.curve j '' Icc (E.left j) s
  let R := E.sideWithout j Bᶜ ∪ E.curve j '' Icc s (E.right j)
  refine ⟨L, R, (E.closed_sideWithout j B).union ((isCompact_Icc.image (E.continuous_curve j)).isClosed),
    (E.closed_sideWithout j Bᶜ).union ((isCompact_Icc.image (E.continuous_curve j)).isClosed), ?_, ?_,
    fun v => ⟨fun h => Or.inl (Or.inl ⟨v,h,rfl⟩), fun h => Or.inl (Or.inl ⟨v,h,rfl⟩)⟩,
    subset_union_right, subset_union_right⟩
  · intro z hz
    rw [E.cover] at hz
    rcases hz with hv | he
    · let v : E.Vertex := ⟨z,hv⟩
      by_cases h : v ∈ B
      · exact Or.inl (Or.inl (Or.inl ⟨v,h,rfl⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨v,h,rfl⟩))
    obtain ⟨k,hk⟩ := mem_iUnion.mp he
    by_cases heq : k = j
    · subst k
      obtain ⟨t,ht,rfl⟩ := hk
      rcases le_total t s with h | h
      · exact Or.inl (Or.inr ⟨t,⟨ht.1,h⟩,rfl⟩)
      · exact Or.inr (Or.inr ⟨t,⟨h,ht.2⟩,rfl⟩)
    by_cases h : E.source k ∈ B
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨k,heq,h⟩,hk⟩)))
    · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨k,heq,h⟩,hk⟩)))
  · rintro z ⟨hL, hR⟩
    by_cases hz : z = E.curve j s
    · exact hz
    rcases hL with hl | ⟨t,ht,rfl⟩
    · rcases hR with hr | ⟨t,ht,rfl⟩
      · exact (disjoint_left.mp (E.disjoint_sideWithout j B hB) hl hr).elim
      rcases lt_or_eq_of_le ht.2 with h | rfl
      · exact (disjoint_left.mp (E.openArc_disjoint_sideWithout j B)
          ⟨t,⟨hs.1.trans_lt (lt_of_le_of_ne ht.1 (fun he => hz (congrArg _ he.symm))),h⟩,rfl⟩ hl).elim
      · exact (htgt ((E.vertex_mem_sideWithout j B hB (E.target j)).mp hl)).elim
    · rcases hR with hr | ⟨u,hu,he⟩
      · rcases eq_or_lt_of_le ht.1 with h | h
        · subst t
          exact (((E.vertex_mem_sideWithout j Bᶜ (fun k hk => not_congr (hB k hk)) (E.source j)).mp hr) hsrc).elim
        · exact (disjoint_left.mp (E.openArc_disjoint_sideWithout j Bᶜ)
            ⟨t,⟨h,(lt_of_le_of_ne ht.2 (fun he => hz (congrArg _ he))).trans_le hs.2⟩,rfl⟩ hr).elim
      · have hut := E.injective_curve j he
        exact congrArg (E.curve j) (ht.2.antisymm (hut ▸ hu.1))

private theorem notMem_component_across_sides {A L R : Set Plane} {r z c : Plane}
    (hL : IsClosed L) (hR : IsClosed R) (hc : A ⊆ L ∪ R) (hover : L ∩ R ⊆ {c})
    (hr : r ∈ A \ {c}) (hrL : r ∈ L) (hzR : z ∈ R) :
    z ∉ connectedComponentIn (A \ {c}) r := by
  intro hz
  let T := connectedComponentIn (A \ {c}) r
  have hT : T ⊆ A \ {c} := connectedComponentIn_subset _ _
  have hconn : IsPreconnected T := isPreconnected_connectedComponentIn
  have hsplit := isPreconnected_closed_iff.mp hconn
    L R hL hR (fun w hw => hc (hT hw).1) ⟨r,mem_connectedComponentIn hr,hrL⟩ ⟨z,hz,hzR⟩
  obtain ⟨w, hw, hi⟩ := hsplit
  exact (hT hw).2 (hover hi)

/-- For a vertex root and two interior points in parameter order, the same edge
orientation determines which of those points separates the other from the root. -/
theorem oriented_edge_point_separates {A : Set Plane} (hA : A ⊆ K)
    (htree : E.graph.IsTree) (hno : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C))
    (r : E.Vertex) (hr : r.val ∈ A) (j : E.Edge) {s t : ℝ}
    (hs : s ∈ Ioo (E.left j) (E.right j)) (ht : t ∈ Ioo (E.left j) (E.right j)) (hst : s < t) :
    let H := E.graph.deleteEdges {s(E.source j,E.target j)}
    (H.Reachable (E.source j) r → E.curve j t ∉ connectedComponentIn (A \ {E.curve j s}) r.val) ∧
    (¬ H.Reachable (E.source j) r → E.curve j s ∉ connectedComponentIn (A \ {E.curve j t}) r.val) := by
  have hne {u : ℝ} (hu : u ∈ Ioo (E.left j) (E.right j)) : r.val ≠ E.curve j u := by
    intro h
    exact disjoint_left.mp (E.interior_disjoint_vertices j) ⟨u,hu,h.symm⟩ r.property
  constructor
  · intro h
    obtain ⟨L,R,hL,hR,hcov,hover,hroots,_,hupper⟩ := E.exists_closed_sides_at_edge_point htree hno j (mem_Icc_of_Ioo hs)
    exact notMem_component_across_sides hL hR (hA.trans hcov) hover ⟨hr,hne hs⟩ ((hroots r).1 h)
      (hupper ⟨t,⟨hst.le,ht.2.le⟩,rfl⟩)
  · intro h
    obtain ⟨L,R,hL,hR,hcov,hover,hroots,hlower,_⟩ := E.exists_closed_sides_at_edge_point htree hno j (mem_Icc_of_Ioo ht)
    exact notMem_component_across_sides hR hL (hA.trans (union_comm L R ▸ hcov))
      (inter_comm L R ▸ hover) ⟨hr,hne ht⟩ ((hroots r).2 h) (hlower ⟨s,⟨hs.1.le,hst.le⟩,rfl⟩)

/-- Every point of a traversed closed edge separates the two endpoints of a
simple walk in the geometric tree. This includes branching vertices. -/
theorem traversed_edge_separates {A : Set Plane} (hA : A ⊆ K)
    (htree : E.graph.IsTree) (hno : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C))
    {r z : E.Vertex} (hr : r.val ∈ A) {p : E.graph.Walk r z} (hp : p.IsPath)
    (j : E.Edge) (hj : s(E.source j,E.target j) ∈ p.edges) {w : Plane}
    (hw : w ∈ E.closedArc j) (hne : r.val ≠ w) :
    z.val ∉ connectedComponentIn (A \ {w}) r.val := by
  classical
  obtain ⟨t,ht,rfl⟩ := hw
  let H := E.graph.deleteEdges {s(E.source j,E.target j)}
  have hnot : ¬ H.Reachable r z := by
    intro hh
    obtain ⟨d,hd⟩ := hh.exists_isPath
    have hle : H ≤ E.graph := E.graph.deleteEdges_le _
    have heq : p = d.mapLe hle := congrArg Subtype.val
      ((htree.isAcyclic.subsingleton_path r z).elim (⟨p,hp⟩ : E.graph.Path r z) ⟨d.mapLe hle,hd.mapLe hle⟩)
    rw [heq, Walk.edges_mapLe_eq_edges] at hj
    exact (deleteEdges_adj.mp (d.adj_of_mem_edges hj)).2 rfl
  obtain ⟨L,R,hL,hR,hcov,hover,hroots,_,_⟩ := E.exists_closed_sides_at_edge_point htree hno j ht
  by_cases hb : H.Reachable (E.source j) r
  · have hnz : ¬ H.Reachable (E.source j) z := fun h => hnot (hb.symm.trans h)
    exact notMem_component_across_sides hL hR (hA.trans hcov) hover ⟨hr,hne⟩
      ((hroots r).1 hb) ((hroots z).2 hnz)
  · have htgt (v : E.Vertex) (hn : ¬ H.Reachable (E.source j) v) : H.Reachable v (E.target j) := by
      by_contra h
      exact hn (((tree_edge_root_side htree (E.adj_endpoints j) v).mpr h).symm)
    have hzB : H.Reachable (E.source j) z := by
      by_contra h
      exact hnot ((htgt r hb).trans (htgt z h).symm)
    exact notMem_component_across_sides hR hL (hA.trans (union_comm L R ▸ hcov))
      (inter_comm L R ▸ hover) ⟨hr,hne⟩ ((hroots r).2 hb) ((hroots z).1 hzB)

/-- Any geometric predecessor on a simple walk separates its terminal vertex
from its root. A predecessor may be a shared vertex or an edge-interior point. -/
theorem walkImage_point_separates {A : Set Plane} (hA : A ⊆ K)
    (htree : E.graph.IsTree) (hno : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C))
    {r z : E.Vertex} (hr : r.val ∈ A) {p : E.graph.Walk r z} (hp : p.IsPath)
    {w : Plane} (hw : w ∈ E.walkImage p) (hne : r.val ≠ w) :
    z.val ∉ connectedComponentIn (A \ {w}) r.val := by
  rcases hw with ⟨v,hv,rfl⟩ | hw
  · rcases Walk.mem_support_iff_exists_mem_edges.mp hv with h | ⟨e,he,hv⟩
    · exact fun hz => (connectedComponentIn_subset _ _ hz).2 (congrArg Subtype.val h.symm)
    obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp hv
    obtain ⟨j,hor⟩ := p.adj_of_mem_edges he
    have heq : s(E.source j,E.target j) = s(v,u) := Sym2.eq_iff.mpr hor
    have hvj : v.val ∈ E.closedArc j := (E.mem_closedArc_iff j v.val).mpr
      (hor.elim (fun h => Or.inl (congrArg Subtype.val h.1.symm))
        (fun h => Or.inr (Or.inl (congrArg Subtype.val h.2.symm))))
    exact E.traversed_edge_separates hA htree hno hr hp j (heq.symm ▸ he) hvj hne
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    exact E.traversed_edge_separates hA htree hno hr hp j.val j.property hj hne

/-- On an actual simple tree traversal, every positive earlier parameter separates
the root from every later parameter, even when the terminal vertex is a boundary leaf.
The conclusion holds also in any subset of the geometric tree. -/
theorem walkParameter_earlier_separates_later {A : Set Plane} (hA : A ⊆ K)
    (htree : E.graph.IsTree) (hno : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C))
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {r z : E.Vertex} {p : E.graph.Walk r z} (hp : p.IsPath) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ (p.length : ℝ)) :
    walkParameter H p t ∉ connectedComponentIn (A \ {walkParameter H p s}) r.val := by
  let g := walkParameter H p
  let S := K \ {g s}
  have hinj := walkParameter_injective H hp
  have h0 : (0 : ℝ) ∈ Icc 0 (p.length : ℝ) := ⟨le_rfl, by positivity⟩
  have hsp : s ∈ Icc 0 (p.length : ℝ) := ⟨hs.le,hst.le.trans ht⟩
  have hn : r.val ≠ g s := by
    intro h
    exact hs.ne (hinj h0 hsp ((walkParameter_zero H p).trans h))
  have hsep := E.walkImage_point_separates (A := K) (Subset.rfl) htree hno
    (E.vertices_subset r.property) hp (walkParameter_mem_walkImage H p hsp) hn
  have hW : E.walkImage p ⊆ K := by
    rintro _ (⟨v,_,rfl⟩ | h)
    · exact E.vertices_subset v.property
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact E.closedArc_subset i.val hi
  have hsub : Icc t (p.length : ℝ) ⊆ Icc 0 (p.length : ℝ) :=
    Icc_subset_Icc_left (hs.le.trans hst.le)
  obtain ⟨_,hLip⟩ := walkParameter_lipschitz H p
  have hconn : IsPreconnected (g '' Icc t (p.length : ℝ)) :=
    isPreconnected_Icc.image g (hLip.continuousOn.mono hsub)
  have htail : g '' Icc t (p.length : ℝ) ⊆ S := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨hW (walkParameter_mem_walkImage H p (hsub hu)),
      fun he => (hst.trans_le hu.1).ne' (hinj (hsub hu) hsp he)⟩
  intro h
  have hmem : g t ∈ connectedComponentIn S r.val :=
    connectedComponentIn_mono r.val (sdiff_subset_sdiff_left hA) h
  apply hsep
  rw [connectedComponentIn_eq hmem]
  exact hconn.subset_connectedComponentIn ⟨t,⟨le_rfl,ht⟩,rfl⟩ htail
    ⟨p.length,⟨ht,le_rfl⟩,walkParameter_end H p⟩

end EmbeddedArcGraph

/-- The intrinsic test is exactly the first angular hit on the rooted simple
path through the designated terminal center, including all strict predecessors. -/
theorem JordanPolygon.firstAngleOnTrace_iff_mem_centers {P : Set Plane} (hp : JordanPolygon P)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (htree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {r z : E.Vertex} (hr : r.val ∈ medialAxis P) (hz : z.val ∈ medialAxis P \ {r.val})
    (hproper : P ≠ univ) (q : ℂ) (κ : ℝ) {p : E.graph.Walk r z} (hpath : p.IsPath) :
    FirstAngleOnMedialTrace hp hr hproper q κ (E.walkImage p) ⟨z.val,hz⟩ ↔
      (⟨z.val,hz⟩ : ↥(medialAxis P \ {r.val})) ∈ medialFirstAngleCenters hp hr hproper q κ r.val := by
  constructor
  · intro h
    exact h.mem_centers (E.vertex_mem_walkImage p.start_mem_support)
      (E.isPathConnected_walkImage p).isConnected.isPreconnected
      (medialAxisTree_path_image_subset hmed hleaf hr.1 hz.1.1 hpath)
  · intro h
    exact ⟨E.vertex_mem_walkImage p.end_mem_support, h.1, fun w hw hne =>
      h.2 w hne (E.walkImage_point_separates subset_closure htree
        (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) hr hpath hw
        (Ne.symm w.property.2))⟩

/-- Graph-independent realization of an intrinsic candidate. Rebuild the finite
tree with the root and the candidate marked as vertices, then use its unique arc. -/
theorem JordanPolygon.mem_firstAngleCenters_iff_exists_rooted_trace {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (q : ℂ) (κ : ℝ) (z : ↥(medialAxis P \ {x})) :
    z ∈ medialFirstAngleCenters hp hx hproper q κ x ↔
      ∃ H : Set Plane, x ∈ H ∧ H ⊆ medialAxis P ∧ IsPathConnected H ∧
        FirstAngleOnMedialTrace hp hx hproper q κ H z := by
  classical
  constructor
  · intro hc
    obtain ⟨E,htree,hmed,hverts,hleaf⟩ := hp.exists_medialAxis_tree {x,z.val}
    let r : E.Vertex := ⟨x,hverts _ (by simp) hx⟩
    let v : E.Vertex := ⟨z.val,hverts _ (by simp) z.property.1⟩
    obtain ⟨p,hp'⟩ := htree.connected.exists_isPath r v
    refine ⟨E.walkImage p, E.vertex_mem_walkImage p.start_mem_support,
      medialAxisTree_path_image_subset hmed hleaf hx.1 z.property.1.1 hp',
      E.isPathConnected_walkImage p, ?_⟩
    exact (hp.firstAngleOnTrace_iff_mem_centers htree hmed hleaf hx z.property hproper q κ hp').mpr hc
  · rintro ⟨H,hr,hsub,hconn,hfirst⟩
    exact hfirst.mem_centers hr hconn.isConnected.isPreconnected hsub

/-- The first-stop antichain has at most one point in each open edge of a
polygon's medial tree whenever the stopping base is a tree vertex. -/
theorem JordanPolygon.subsingleton_firstAngleCenters_on_openArc {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    (E : EmbeddedArcGraph (closure (medialAxis P))) (htree : E.graph.IsTree)
    (r : E.Vertex) (hr : r.val ∈ medialAxis P) (j : E.Edge) :
    let C := medialFirstAngleCenters hp hx hproper q κ r.val
    ((Subtype.val '' C) ∩ E.openArc j).Subsingleton := by
  intro C
  have H {u v : ↥(medialAxis P \ {x})} (hu : u ∈ C) (hv : v ∈ C)
      {s t : ℝ} (hs : s ∈ Ioo (E.left j) (E.right j)) (ht : t ∈ Ioo (E.left j) (E.right j))
      (he : E.curve j s = u.val) (he' : E.curve j t = v.val) (hst : s < t) : False := by
    have hne : u ≠ v := fun huv => hst.ne
      (E.injective_curve j (he.trans ((congrArg Subtype.val huv).trans he'.symm)))
    obtain ⟨hvu,huv⟩ := distinct_firstAngleCenters_on_base_side hu hv hne
    obtain ⟨hL,hR⟩ := E.oriented_edge_point_separates subset_closure htree
      (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) r hr j hs ht hst
    rw [he,he'] at hL hR
    by_cases h : (E.graph.deleteEdges {s(E.source j,E.target j)}).Reachable (E.source j) r
    · exact hL h huv
    · exact hR h hvu
  rintro _ ⟨⟨u,hu,rfl⟩,⟨s,hs,he⟩⟩ _ ⟨⟨v,hv,rfl⟩,⟨t,ht,he'⟩⟩
  rcases lt_trichotomy s t with h | h | h
  · exact (H hu hv hs ht he he' h).elim
  · exact he.symm.trans ((congrArg (E.curve j) h).trans he')
  · exact (H hv hu ht hs he' he h).elim

/-- For one fixed root, pole, and angular threshold there are only finitely
many intrinsic first-stop centers in the whole polygonal medial axis. -/
theorem JordanPolygon.finite_medialFirstAngleCenters {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    {start : Plane} (hs : start ∈ medialAxis P) :
    (medialFirstAngleCenters hp hx hproper q κ start).Finite := by
  classical
  obtain ⟨E, htree, hmed, hselected, _⟩ := hp.exists_medialAxis_tree {start}
  let r : E.Vertex := ⟨start,hselected start (by simp) hs⟩
  let C := medialFirstAngleCenters hp hx hproper q κ start
  let A := (Subtype.val : ↥(medialAxis P \ {x}) → Plane) '' C
  have := E.finite_edge
  have hfin : (⋃ j, A ∩ E.openArc j).Finite := finite_iUnion fun j =>
    (hp.subsingleton_firstAngleCenters_on_openArc hx hproper q κ E htree r hs j).finite
  have hA : A.Finite := (E.vertices.finite_toSet.union hfin).subset (by
    rintro z hz
    obtain ⟨w,hw,he⟩ := hz
    have hzm : z ∈ medialAxis P := he ▸ w.property.1
    rw [hmed] at hzm
    rcases hzm with h | h
    · exact Or.inl h.1
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨j,⟨⟨w,hw,he⟩,hj⟩⟩))
  exact hA.of_finite_image Subtype.val_injective.injOn

end

end Mo510489
