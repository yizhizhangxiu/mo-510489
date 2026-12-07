import Mo510489.PolygonDisk
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Finite graphs embedded by continuous arcs -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

noncomputable section

/-- A finite collection of embedded arcs whose intersections are common
endpoints. The vertex set may include isolated vertices. -/
structure EmbeddedArcGraph (K : Set Plane) where
  vertices : Finset Plane
  Edge : Type
  finite_edge : Finite Edge
  curve : Edge → Curve
  left : Edge → ℝ
  right : Edge → ℝ
  continuous_curve : ∀ j, Continuous (curve j)
  injective_curve : ∀ j, Function.Injective (curve j)
  left_lt_right : ∀ j, left j < right j
  left_mem : ∀ j, curve j (left j) ∈ vertices
  right_mem : ∀ j, curve j (right j) ∈ vertices
  interior_disjoint_vertices : ∀ j, Disjoint (curve j '' Ioo (left j) (right j)) (vertices : Set Plane)
  interior_pairwise_disjoint : Pairwise (fun i j =>
    Disjoint (curve i '' Ioo (left i) (right i)) (curve j '' Ioo (left j) (right j)))
  cover : K = (vertices : Set Plane) ∪ ⋃ j : Edge, curve j '' Icc (left j) (right j)

namespace EmbeddedArcGraph

variable {K : Set Plane} (E : EmbeddedArcGraph K)

abbrev Vertex := ↥E.vertices

def source (j : E.Edge) : E.Vertex := ⟨E.curve j (E.left j), E.left_mem j⟩

def target (j : E.Edge) : E.Vertex := ⟨E.curve j (E.right j), E.right_mem j⟩

def closedArc (j : E.Edge) : Set Plane := E.curve j '' Icc (E.left j) (E.right j)

def openArc (j : E.Edge) : Set Plane := E.curve j '' Ioo (E.left j) (E.right j)

theorem source_ne_target (j : E.Edge) : E.source j ≠ E.target j := by
  intro h
  exact (E.left_lt_right j).ne (E.injective_curve j (congrArg Subtype.val h))

theorem closedArc_subset (j : E.Edge) : E.closedArc j ⊆ K := by
  intro x hx
  exact E.cover.symm ▸ Or.inr (mem_iUnion.mpr ⟨j, hx⟩)

theorem vertices_subset : (E.vertices : Set Plane) ⊆ K := by
  intro x hx
  exact E.cover.symm ▸ Or.inl hx

theorem mem_closedArc_iff (j : E.Edge) (x : Plane) :
    x ∈ E.closedArc j ↔ x = (E.source j).val ∨ x = (E.target j).val ∨ x ∈ E.openArc j := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inl (congrArg (E.curve j) h.symm)
    rcases lt_or_eq_of_le ht.2 with h' | h'
    · exact Or.inr (Or.inr ⟨t, ⟨h, h'⟩, rfl⟩)
    · exact Or.inr (Or.inl (congrArg (E.curve j) h'))
  · rintro (rfl | rfl | h)
    · exact mem_image_of_mem _ ⟨le_rfl, (E.left_lt_right j).le⟩
    · exact mem_image_of_mem _ ⟨(E.left_lt_right j).le, le_rfl⟩
    · exact image_mono Ioo_subset_Icc_self h

theorem openArc_disjoint_closedArc {i j : E.Edge} (hij : i ≠ j) :
    Disjoint (E.openArc i) (E.closedArc j) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases (E.mem_closedArc_iff j x).mp hy with h | h | h
  · exact disjoint_left.mp (E.interior_disjoint_vertices i) hx (h.symm ▸ E.left_mem j)
  · exact disjoint_left.mp (E.interior_disjoint_vertices i) hx (h.symm ▸ E.right_mem j)
  · exact disjoint_left.mp (E.interior_pairwise_disjoint hij) hx h

/-- Adjacency is witnessed by a parametrized arc with the indicated endpoints. -/
def graph : SimpleGraph E.Vertex where
  Adj u v := ∃ j, (E.source j = u ∧ E.target j = v) ∨ (E.source j = v ∧ E.target j = u)
  symm := ⟨fun _ _ ⟨j, h⟩ => ⟨j, h.symm⟩⟩
  loopless := ⟨fun _ ⟨j, h⟩ => E.source_ne_target j (h.elim
    (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm))⟩

theorem adj_endpoints (j : E.Edge) : E.graph.Adj (E.source j) (E.target j) :=
  ⟨j, Or.inl ⟨rfl, rfl⟩⟩

/-- Orient an embedded arc and rescale its interval to `[0,1]`. -/
theorem exists_affinely_oriented_curve (j : E.Edge) {u v : E.Vertex}
    (h : (E.source j = u ∧ E.target j = v) ∨ (E.source j = v ∧ E.target j = u)) :
    ∃ f : Curve, Continuous f ∧ Function.Injective f ∧ f 0 = u.val ∧ f 1 = v.val ∧
      f '' Ioo 0 1 = E.openArc j ∧ f '' interval = E.closedArc j ∧
      ∃ s k : ℝ, ∀ t, f t = E.curve j (s + k * t) := by
  let a := E.left j
  let b := E.right j
  have hab : 0 < b - a := sub_pos.mpr (E.left_lt_right j)
  let g (t : ℝ) := a + (b - a) * t
  have hg : StrictMono g := fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h hab) a
  have hgc : Continuous g := by unfold g; fun_prop
  have hga : g 0 = a := by simp [g]
  have hgb : g 1 = b := by dsimp [g]; ring
  have hs : Function.Surjective g := fun z => ⟨(z - a) / (b - a), by
    dsimp [g]; field_simp [hab.ne']; ring⟩
  let e := hg.orderIsoOfSurjective g hs
  have hIcc : g '' interval = Icc a b := by
    change e '' Icc 0 1 = Icc a b
    rw [e.image_Icc]
    exact congrArg₂ Icc hga hgb
  have hIoo : g '' Ioo 0 1 = Ioo a b := by
    change e '' Ioo 0 1 = Ioo a b
    rw [e.image_Ioo]
    exact congrArg₂ Ioo hga hgb
  let f := E.curve j ∘ g
  have hfc : Continuous f := (E.continuous_curve j).comp hgc
  have hfi : Function.Injective f := (E.injective_curve j).comp hg.injective
  have hf₀ : f 0 = (E.source j).val := congrArg (E.curve j) hga
  have hf₁ : f 1 = (E.target j).val := congrArg (E.curve j) hgb
  have hfo : f '' Ioo 0 1 = E.openArc j := by
    unfold f
    rw [image_comp, hIoo]
    rfl
  have hfk : f '' interval = E.closedArc j := by
    unfold f
    rw [image_comp, hIcc]
    rfl
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact ⟨f, hfc, hfi, h₀ ▸ hf₀, h₁ ▸ hf₁, hfo, hfk, a, b-a, fun _ => rfl⟩
  · let r (t : ℝ) := 1 - t
    have hc : Continuous r := continuous_const.sub continuous_id
    have hi : Function.Injective r := fun _ _ he => by dsimp [r] at he; linarith
    have hoop : r '' Ioo 0 1 = Ioo 0 1 := by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨by dsimp [r]; linarith [hs.2], by dsimp [r]; linarith [hs.1]⟩
      · intro ht
        exact ⟨r t, ⟨by dsimp [r]; linarith [ht.2], by dsimp [r]; linarith [ht.1]⟩, by simp [r]⟩
    have hcl : r '' interval = interval := by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨by dsimp [r]; linarith [hs.2], by dsimp [r]; linarith [hs.1]⟩
      · intro ht
        exact ⟨r t, ⟨by dsimp [r]; linarith [ht.2], by dsimp [r]; linarith [ht.1]⟩, by simp [r]⟩
    refine ⟨f ∘ r, hfc.comp hc, hfi.comp hi, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [r, h₁] using hf₁
    · simpa [r, h₀] using hf₀
    · rw [image_comp, hoop, hfo]
    · rw [image_comp, hcl, hfk]
    · refine ⟨b, a-b, fun t => ?_⟩
      change E.curve j (a+(b-a)*(1-t)) = _
      congr 1
      ring

/-- Orient an embedded arc and rescale its interval to `[0,1]`. -/
theorem exists_oriented_curve (j : E.Edge) {u v : E.Vertex}
    (h : (E.source j = u ∧ E.target j = v) ∨ (E.source j = v ∧ E.target j = u)) :
    ∃ f : Curve, Continuous f ∧ Function.Injective f ∧ f 0 = u.val ∧ f 1 = v.val ∧
      f '' Ioo 0 1 = E.openArc j ∧ f '' interval = E.closedArc j := by
  obtain ⟨f,hc,hi,h₀,h₁,ho,hcl,_⟩ := E.exists_affinely_oriented_curve j h
  exact ⟨f,hc,hi,h₀,h₁,ho,hcl⟩

/-- A closed traversal of distinct arcs and distinct starting vertices
embeds a circle in the graph's underlying set. -/
theorem exists_sphereHomeomorph_of_cyclic_edges {n : ℕ} (hn : 0 < n)
    (v : Fin (n + 1) → E.Vertex) (j : Fin n → E.Edge) (hloop : v 0 = v (Fin.last n))
    (hv : Function.Injective (v ∘ Fin.castSucc)) (hj : Function.Injective j)
    (horient : ∀ i, (E.source (j i) = v i.castSucc ∧ E.target (j i) = v i.succ) ∨
      (E.source (j i) = v i.succ ∧ E.target (j i) = v i.castSucc)) :
    ∃ C ⊆ K, Nonempty ((sphere (0 : Plane) 1) ≃ₜ C) := by
  choose f hc hfi h₀ h₁ hopen hclosed using fun i => E.exists_oriented_curve (j i) (horient i)
  let vv (i : Fin (n + 1)) := (v i).val
  have hvv : Function.Injective (vv ∘ Fin.castSucc) := fun _ _ h => hv (Subtype.ext h)
  have hdis (a b : Fin n) (hab : a ≠ b) : Disjoint (f a '' Ioo 0 1) (f b '' interval) := by
    rw [hopen, hclosed]
    exact E.openArc_disjoint_closedArc (fun h => hab (hj h))
  obtain ⟨γ, _, _, _, _, hγ, hinj, he, _, _, himg⟩ :=
    exists_cyclicArc_parametrization hn vv f h₀ h₁ hc hfi (congrArg Subtype.val hloop) hvv hdis
  refine ⟨γ '' interval, ?_, ⟨(planeUnitSphereHomeomorph.trans
    (AddCircle.homeomorphCircle one_ne_zero).symm).trans (simpleLoopHomeomorph hγ hinj he)⟩⟩
  rw [himg]
  exact iUnion_subset fun i => hclosed i ▸ E.closedArc_subset (j i)

/-- In a set without embedded circles there are no parallel arcs. -/
theorem edge_eq_of_same_endpoints
    (hK : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C)) {i j : E.Edge}
    (h : (E.source i = E.source j ∧ E.target i = E.target j) ∨
      (E.source i = E.target j ∧ E.target i = E.source j)) : i = j := by
  by_contra hij
  let v : Fin 3 → E.Vertex := ![E.source i, E.target i, E.source i]
  let e : Fin 2 → E.Edge := ![i, j]
  have hv : Function.Injective (v ∘ Fin.castSucc) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [v, E.source_ne_target i, (E.source_ne_target i).symm]
  have he : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [e]
  have hor (a : Fin 2) : (E.source (e a) = v a.castSucc ∧ E.target (e a) = v a.succ) ∨
      (E.source (e a) = v a.succ ∧ E.target (e a) = v a.castSucc) := by
    fin_cases a
    · exact Or.inl ⟨rfl, rfl⟩
    · exact h.elim (fun h' => Or.inr ⟨h'.1.symm, h'.2.symm⟩)
        (fun h' => Or.inl ⟨h'.2.symm, h'.1.symm⟩)
  obtain ⟨C, hC, ⟨f⟩⟩ := E.exists_sphereHomeomorph_of_cyclic_edges (by decide) v e rfl hv he hor
  exact (hK C hC).false f

/-- The ordinary simple graph of the embedded arcs has no cycle whenever
its underlying set contains no embedded circle. -/
theorem graph_isAcyclic (hK : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C)) :
    E.graph.IsAcyclic := by
  intro u p hp
  let v (i : Fin (p.length + 1)) := p.getVert i.val
  have hv : Function.Injective (v ∘ Fin.castSucc) := by
    intro i j he
    apply Fin.ext
    exact hp.getVert_injOn' (by simpa using Nat.le_sub_one_of_lt i.isLt)
      (by simpa using Nat.le_sub_one_of_lt j.isLt) he
  have hadj (i : Fin p.length) := p.adj_getVert_succ i.isLt
  change ∀ i : Fin p.length, ∃ j, (E.source j = v i.castSucc ∧ E.target j = v i.succ) ∨
    (E.source j = v i.succ ∧ E.target j = v i.castSucc) at hadj
  choose j hj using hadj
  have hpair (i : Fin p.length) : s(v i.castSucc, v i.succ) = s(E.source (j i), E.target (j i)) := by
    rcases hj i with h | h
    · rw [h.1, h.2]
    · rw [h.1, h.2, Sym2.eq_swap]
  have hinj : Function.Injective j := by
    intro i l he
    apply Fin.ext
    have h := (hpair i).trans ((congrArg (fun j => s(E.source j, E.target j)) he).trans (hpair l).symm)
    have hi : i.val < p.edges.length := by simp
    have hl : l.val < p.edges.length := by simp
    have hedge : p.edges[i.val] = p.edges[l.val] := by
      rw [SimpleGraph.Walk.getElem_edges hi, SimpleGraph.Walk.getElem_edges hl]
      exact h
    have heq : (⟨i.val, hi⟩ : Fin p.edges.length) = ⟨l.val, hl⟩ :=
      (List.nodup_iff_injective_getElem.mp hp.isTrail.edges_nodup) hedge
    exact congrArg (fun t : Fin p.edges.length => t.val) heq
  have hloop : v 0 = v (Fin.last p.length) := by simp [v]
  obtain ⟨C, hC, ⟨f⟩⟩ := E.exists_sphereHomeomorph_of_cyclic_edges
    (Nat.zero_lt_of_lt hp.three_le_length) v j hloop hv hinj hj
  exact (hK C hC).false f

private def side (B : Set E.Vertex) : Set Plane :=
  Subtype.val '' B ∪ ⋃ j : {j : E.Edge // E.source j ∈ B}, E.closedArc j.val

private theorem isClosed_side (B : Set E.Vertex) : IsClosed (E.side B) := by
  have := E.finite_edge
  exact ((toFinite B).image Subtype.val).isClosed.union
    (isClosed_iUnion_of_finite fun j => (isCompact_Icc.image (E.continuous_curve j.val)).isClosed)

private theorem vertex_mem_side_iff (B : Set E.Vertex)
    (hB : ∀ j, E.source j ∈ B ↔ E.target j ∈ B) (v : E.Vertex) : v.val ∈ E.side B ↔ v ∈ B := by
  constructor
  · rintro (⟨w, hw, he⟩ | h)
    · exact Subtype.ext he ▸ hw
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    rcases (E.mem_closedArc_iff j.val v.val).mp hj with he | he | he
    · exact (Subtype.ext he : v = E.source j.val).symm ▸ j.property
    · exact (Subtype.ext he : v = E.target j.val).symm ▸ (hB j.val).mp j.property
    · exact (disjoint_left.mp (E.interior_disjoint_vertices j.val) he v.property).elim
  · exact fun h => Or.inl (mem_image_of_mem Subtype.val h)

private theorem disjoint_sides (B : Set E.Vertex)
    (hB : ∀ j, E.source j ∈ B ↔ E.target j ∈ B) : Disjoint (E.side B) (E.side Bᶜ) := by
  have hc (j : E.Edge) : E.source j ∈ Bᶜ ↔ E.target j ∈ Bᶜ := not_congr (hB j)
  apply disjoint_left.mpr
  intro x hx hx'
  by_cases hv : x ∈ E.vertices
  · let v : E.Vertex := ⟨x, hv⟩
    exact (E.vertex_mem_side_iff Bᶜ hc v).mp hx' ((E.vertex_mem_side_iff B hB v).mp hx)
  · have harc (B' : Set E.Vertex) (h : x ∈ E.side B') : ∃ j : {j : E.Edge // E.source j ∈ B'}, x ∈ E.openArc j.val := by
      rcases h with ⟨v, _, rfl⟩ | h
      · exact (hv v.property).elim
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      rcases (E.mem_closedArc_iff j.val x).mp hj with he | he | he
      · exact (hv (he.symm ▸ E.left_mem j.val)).elim
      · exact (hv (he.symm ▸ E.right_mem j.val)).elim
      · exact ⟨j, he⟩
    obtain ⟨i, hi⟩ := harc B hx
    obtain ⟨j, hj⟩ := harc Bᶜ hx'
    have hne : i.val ≠ j.val := fun he => j.property (he ▸ i.property)
    exact disjoint_left.mp (E.interior_pairwise_disjoint hne) hi hj

private theorem subset_union_sides (B : Set E.Vertex) : K ⊆ E.side B ∪ E.side Bᶜ := by
  intro x hx
  rw [E.cover] at hx
  rcases hx with hx | hx
  · let v : E.Vertex := ⟨x, hx⟩
    by_cases h : v ∈ B
    · exact Or.inl (Or.inl (mem_image_of_mem Subtype.val h))
    · exact Or.inr (Or.inl (mem_image_of_mem Subtype.val (show v ∈ Bᶜ from h)))
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases h : E.source j ∈ B
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩))

/-- Topological connectedness of the underlying finite union implies
connectedness of its vertex graph. -/
theorem graph_connected (hK : IsConnected K) : E.graph.Connected := by
  obtain ⟨x, hx⟩ := hK.nonempty
  have hv : Nonempty E.Vertex := by
    rw [E.cover] at hx
    rcases hx with hx | hx
    · exact ⟨⟨x, hx⟩⟩
    · obtain ⟨j, _⟩ := mem_iUnion.mp hx
      exact ⟨E.source j⟩
  let _ : Nonempty E.Vertex := hv
  refine SimpleGraph.Connected.mk ?_
  intro u v
  by_contra hn
  let B : Set E.Vertex := {w | E.graph.Reachable u w}
  have hB (j : E.Edge) : E.source j ∈ B ↔ E.target j ∈ B := by
    have h := (E.adj_endpoints j).reachable
    exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
  let L := E.side B
  let R := E.side Bᶜ
  have hdis := E.disjoint_sides B hB
  have hu : u.val ∈ K := E.vertices_subset u.property
  have hv' : v.val ∈ K := E.vertices_subset v.property
  have huL : u.val ∈ L := Or.inl (mem_image_of_mem _ (show u ∈ B from SimpleGraph.Reachable.refl u))
  have hvR : v.val ∈ R := Or.inl (mem_image_of_mem _ (show v ∈ Bᶜ from hn))
  have hcover : K ⊆ Lᶜ ∪ Rᶜ := by
    intro y _
    by_cases hy : y ∈ L
    · exact Or.inr (fun hr => disjoint_left.mp hdis hy hr)
    · exact Or.inl hy
  obtain ⟨y, hy, hyL, hyR⟩ := hK.isPreconnected Lᶜ Rᶜ
    (E.isClosed_side B).isOpen_compl (E.isClosed_side Bᶜ).isOpen_compl hcover
    ⟨v.val, hv', fun h => disjoint_left.mp hdis h hvR⟩
    ⟨u.val, hu, fun h => disjoint_left.mp hdis huL h⟩
  exact (E.subset_union_sides B hy).elim hyL hyR

theorem graph_isTree (hconn : IsConnected K)
    (hK : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C)) : E.graph.IsTree :=
  ⟨E.graph_connected hconn, E.graph_isAcyclic hK⟩

/-- The points of a walk consist of its vertices and the closed arcs
corresponding to its traversed edges. -/
def walkImage {u v : E.Vertex} (p : E.graph.Walk u v) : Set Plane :=
  Subtype.val '' {w | w ∈ p.support} ∪
    ⋃ j : {j : E.Edge // s(E.source j, E.target j) ∈ p.edges}, E.closedArc j.val

theorem isCompact_walkImage {u v : E.Vertex} (p : E.graph.Walk u v) : IsCompact (E.walkImage p) := by
  have := E.finite_edge
  exact ((toFinite _).image Subtype.val).isCompact.union
    (isCompact_iUnion fun j => isCompact_Icc.image (E.continuous_curve j.val))

theorem vertex_mem_walkImage {u v w : E.Vertex} {p : E.graph.Walk u v} (h : w ∈ p.support) :
    w.val ∈ E.walkImage p := Or.inl (mem_image_of_mem Subtype.val h)

private theorem closedArc_endpoints (j : E.Edge) {u v : E.Vertex}
    (h : s(E.source j, E.target j) = s(u, v)) : u.val ∈ E.closedArc j ∧ v.val ∈ E.closedArc j := by
  have hs := (E.mem_closedArc_iff j (E.source j).val).mpr (Or.inl rfl)
  have ht := (E.mem_closedArc_iff j (E.target j).val).mpr (Or.inr (Or.inl rfl))
  rcases Sym2.eq_iff.mp h with h | h
  · exact ⟨h.1 ▸ hs, h.2 ▸ ht⟩
  · exact ⟨h.2 ▸ ht, h.1 ▸ hs⟩

theorem isPathConnected_walkImage {u v : E.Vertex} (p : E.graph.Walk u v) :
    IsPathConnected (E.walkImage p) := by
  refine ⟨v.val, E.vertex_mem_walkImage p.end_mem_support, ?_⟩
  induction p with
  | nil =>
    rintro x (⟨w, hw, rfl⟩ | hx)
    · simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst w
      exact JoinedIn.refl (E.vertex_mem_walkImage (by simp))
    · obtain ⟨j, _⟩ := mem_iUnion.mp hx
      exact (List.not_mem_nil j.property).elim
  | @cons a b _ hab p ih =>
    have hsub : E.walkImage p ⊆ E.walkImage (p.cons hab) := by
      rintro x (⟨w, hw, rfl⟩ | hx)
      · exact E.vertex_mem_walkImage (List.mem_cons_of_mem _ hw)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨⟨j.val, List.mem_cons_of_mem _ j.property⟩, hj⟩)
    have hb := (ih (E.vertex_mem_walkImage p.start_mem_support)).mono hsub
    have hjoin (j : E.Edge) (hj : s(E.source j, E.target j) = s(a, b)) {x : Plane}
        (hx : x ∈ E.closedArc j) : JoinedIn (E.walkImage (p.cons hab)) b.val x := by
      have harc : IsPathConnected (E.closedArc j) :=
        ((convex_Icc _ _).isPathConnected ⟨E.left j, le_rfl, (E.left_lt_right j).le⟩).image
          (E.continuous_curve j)
      apply (harc.joinedIn b.val (E.closedArc_endpoints j hj).2 x hx).mono
      intro y hy
      exact Or.inr (mem_iUnion.mpr ⟨⟨j, by simp [hj]⟩, hy⟩)
    rintro x (⟨w, hw, rfl⟩ | hx)
    · rcases List.mem_cons.mp hw with hw' | hw
      · subst w
        obtain ⟨j, hj⟩ := hab
        have he : s(E.source j, E.target j) = s(a, b) := Sym2.eq_iff.mpr hj
        exact hb.trans (hjoin j he (E.closedArc_endpoints j he).1)
      · exact (ih (E.vertex_mem_walkImage hw)).mono hsub
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      rcases List.mem_cons.mp j.property with he | he
      · exact hb.trans (hjoin j.val he hj)
      · exact (ih (Or.inr (mem_iUnion.mpr ⟨⟨j.val, he⟩, hj⟩))).mono hsub

end EmbeddedArcGraph

end

end Mo510489
