import Mo510489.BishopBranchArrival
import Mo510489.MedialAxisTree

/-! # Closing the arrival argument on the actual finite medial tree -/

namespace Mo510489

open Set Metric Filter SimpleGraph
open scoped Topology InnerProductSpace NNReal
open OMA.S_mo_510489 (Plane)

noncomputable section

/-- The difference of two values of a quadratic curve factors by the
parameter difference, giving its endpoint tangent. -/
private theorem HasQuadraticParam.diff_from {f : ℝ → Plane}
    (hf : HasQuadraticParam f) (s : ℝ) :
    ∃ u v : Plane, ∀ t, f t - f s = (t - s) • u + (t - s) ^ 2 • v := by
  obtain ⟨z, a, b, he⟩ := hf
  refine ⟨a + (2 * s) • b, b, fun t => ?_⟩
  rw [he t, he s, smul_add, smul_smul]
  have h : (t - s) * (2 * s) + (t - s) ^ 2 = t ^ 2 - s ^ 2 := by ring
  conv_rhs => rw [add_assoc, ← add_smul, h, sub_smul, sub_smul]
  abel

/-- An injective quadratic curve has a limiting unit direction along
either side of any endpoint. The positive scalars factor the actual
displacements, also when the first-order term vanishes. -/
theorem HasQuadraticParam.exists_directed_approach {f : ℝ → Plane}
    (hf : HasQuadraticParam f) (hi : Function.Injective f)
    {s : ℝ} {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 s))
    (hside : (∀ᶠ i in atTop, s < t i) ∨ (∀ᶠ i in atTop, t i < s)) :
    ∃ v : Plane, ‖v‖ = 1 ∧ ∃ d : ℕ → Plane, ∃ k : ℕ → ℝ,
      Tendsto d atTop (𝓝 v) ∧
      ∀ᶠ i in atTop, 0 < k i ∧ f (t i) - f s = k i • d i := by
  obtain ⟨u, w, hdiff⟩ := hf.diff_from s
  have hparam : Tendsto (fun i => t i - s) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using ht.sub_const s
  by_cases hu : u = 0
  · have hw : w ≠ 0 := by
      intro h
      have hzero := hdiff (s + 1)
      rw [hu, h, smul_zero, smul_zero, zero_add] at hzero
      have hs := hi (sub_eq_zero.mp hzero)
      linarith
    have hwr := norm_pos_iff.mpr hw
    let v := ‖w‖⁻¹ • w
    refine ⟨v, ?_, fun _ => v, fun i => (t i - s) ^ 2 * ‖w‖, tendsto_const_nhds, ?_⟩
    · rw [show v = ‖w‖⁻¹ • w by rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hwr), inv_mul_cancel₀ hwr.ne']
    have hne : ∀ᶠ i in atTop, t i - s ≠ 0 := hside.elim
      (fun h => h.mono fun _ hi => (sub_pos.mpr hi).ne')
      (fun h => h.mono fun _ hi => (sub_neg.mpr hi).ne)
    filter_upwards [hne] with i hi'
    refine ⟨mul_pos (sq_pos_of_ne_zero hi') hwr, ?_⟩
    rw [hdiff, hu, smul_zero, zero_add, show v = ‖w‖⁻¹ • w by rfl, smul_smul,
      mul_assoc, mul_inv_cancel₀ hwr.ne', mul_one]
  · have hur := norm_pos_iff.mpr hu
    have hside' : ∃ σ : ℝ, |σ| = 1 ∧ σ * σ = 1 ∧
        ∀ᶠ i in atTop, 0 < σ * (t i - s) := by
      rcases hside with h | h
      · exact ⟨1, abs_one, one_mul _, h.mono fun i hi => by rw [one_mul]; exact sub_pos.mpr hi⟩
      · exact ⟨-1, by norm_num, by norm_num, h.mono fun i hi => by linarith⟩
    obtain ⟨σ, habs, hsq, hs⟩ := hside'
    let v := (σ * ‖u‖⁻¹) • u
    let d (i : ℕ) := (σ * ‖u‖⁻¹) • (u + (t i - s) • w)
    have hd : Tendsto d atTop (𝓝 v) := by
      have h := (show Tendsto (fun _ : ℕ => u) atTop (𝓝 u) from tendsto_const_nhds).add (hparam.smul
        (show Tendsto (fun _ : ℕ => w) atTop (𝓝 w) from tendsto_const_nhds))
      have h' := (show Tendsto (fun _ : ℕ => σ * ‖u‖⁻¹) atTop (𝓝 (σ * ‖u‖⁻¹))
        from tendsto_const_nhds).smul h
      simpa only [zero_smul, add_zero, d, v] using h'
    refine ⟨v, ?_, d, fun i => (σ * (t i - s)) * ‖u‖, hd, ?_⟩
    · rw [show v = (σ * ‖u‖⁻¹) • u by rfl, norm_smul, Real.norm_eq_abs,
        abs_mul, habs, one_mul, abs_of_pos (inv_pos.mpr hur), inv_mul_cancel₀ hur.ne']
    filter_upwards [hs] with i hi'
    refine ⟨mul_pos hi' hur, ?_⟩
    have hcancel : (σ * (t i - s) * ‖u‖) * (σ * ‖u‖⁻¹) = t i - s := by
      calc
        _ = (σ * σ) * (‖u‖ * ‖u‖⁻¹) * (t i - s) := by ring
        _ = _ := by rw [hsq, mul_inv_cancel₀ hur.ne', one_mul, one_mul]
    rw [hdiff, show d i = (σ * ‖u‖⁻¹) • (u + (t i - s) • w) from rfl,
      smul_smul, hcancel, smul_add, smul_smul, pow_two]

/-- Except at finitely many parameters, an injective quadratic medial edge
has exactly two contacts. On each cell they are projections onto two fixed
polygon edges, even when distinct edges have the same projection. -/
theorem HasQuadraticParam.exists_two_contact_edge_cells {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m+1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {g : ℝ → Plane} (hg : HasQuadraticParam g) (hinj : Function.Injective g)
    (hc : Continuous g) :
    let p (t : ℝ) (i : Fin m) := closestOnEdge (g t) (v i.castSucc) (v i.succ)
    ∃ cuts : Finset ℝ, ∀ left : Finset ℝ, ∀ s ∈ signInterval cuts left,
      g s ∈ medialAxis P → ∃ i j : Fin m, ∀ t ∈ signInterval cuts left, g t ∈ P →
        medialContacts P (g t) = {p t i, p t j} ∧ p t i ≠ p t j := by
  intro p
  obtain ⟨cuts, hh⟩ := hg.exists_contact_partition ho hproper hF
  refine ⟨cuts, fun left s hs hM => ?_⟩
  have hlabel {t : ℝ} {z : Plane} (hz : z ∈ medialContacts P (g t)) : ∃ i, z = p t i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hz.1)
    refine ⟨i, medialContact_eq_closestOnEdge ho hz ?_ hi⟩
    rw [hF]
    exact fun w hw => mem_iUnion.mpr ⟨i, hw⟩
  obtain ⟨u, _, hu, hul⟩ := exists_seq_strictAnti_tendsto s
  obtain ⟨d, hd, D, K, hD, hdir⟩ := hg.exists_directed_approach hinj hul
    (Or.inl (Filter.Eventually.of_forall hu))
  have hmem := hul ((isOpen_signInterval cuts left).mem_nhds hs)
  have hP := ((hc.tendsto s).comp hul) (ho.mem_nhds hM.1)
  have hmax {i} (hi : p s i ∈ medialContacts P (g s)) :
      ∀ w ∈ medialContacts P (g s), ⟪d,w-g s⟫_ℝ ≤ ⟪d,p s i-g s⟫_ℝ := by
    apply (medialContact_limit_maximizes_direction ho ((hc.tendsto s).comp hul)
      (((continuous_closestOnEdge _ _).tendsto (g s)).comp ((hc.tendsto s).comp hul)) hD
      (a := fun n => p (u n) i) _ hdir).2
    filter_upwards [hmem,hP] with n hn hpn
    exact ((hh left s hs _ hn hM.1 hpn).1 i).mp hi
  obtain ⟨a, ha, b, hb, hab⟩ := hM.2
  obtain ⟨i, rfl⟩ := hlabel ha
  obtain ⟨j, rfl⟩ := hlabel hb
  have hpair {k} (hk : p s k ∈ medialContacts P (g s)) : p s k = p s i ∨ p s k = p s j :=
    eq_or_eq_of_common_circle_projection (norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero))
      ha.2 hb.2 hk.2 hab (le_antisymm (hmax ha _ hb) (hmax hb _ ha))
      (le_antisymm (hmax ha _ hk) (hmax hk _ ha))
  refine ⟨i, j, fun t ht htp => ?_⟩
  obtain ⟨hactive, heq⟩ := hh left s hs t ht hM.1 htp
  refine ⟨?_, fun he => hab ((heq i j).mpr he)⟩
  ext w
  constructor
  · intro hw
    obtain ⟨k, rfl⟩ := hlabel hw
    exact (hpair ((hactive k).mpr hw)).imp ((heq k i).mp) ((heq k j).mp)
  · rintro (rfl | he)
    · exact (hactive i).mp ha
    · exact he ▸ (hactive j).mp hb

/-- On a quadratic parametrization the medial centers have a uniform local
scale variation bound on each of finitely many contact cells. -/
theorem local_scale_variation_on_quadratic_cells {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {root : Plane} (hr : root ∈ medialAxis P)
    {f : ℝ → Plane} (hquad : HasQuadraticParam f)
    (hinj : Function.Injective f) (hcont : Continuous f) (lo hi : ℝ) :
    ∃ cuts : Finset ℝ, ∀ left : Finset ℝ,
      let I := signInterval cuts left ∩ Ioo lo hi
      let T : Set ↥(medialAxis P \ {root}) := {x | x.val ∈ f '' I}
      ∀ t₀ : T, ∃ U ∈ 𝓝 t₀, ∀ s ∈ U, ∀ t ∈ U, ∀ q : Plane,
        |rootFarArcScale hp hr hproper q s.val - rootFarArcScale hp hr hproper q t.val| ≤
          (3 + 2 * Real.pi) * dist s t := by
  obtain ⟨m, v, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  obtain ⟨cuts, H⟩ := hquad.exists_two_contact_edge_cells hp.1 hproper hF
    hinj hcont
  refine ⟨cuts, ?_⟩
  intro left I T t₀
  obtain ⟨u, hu, he⟩ := t₀.property
  obtain ⟨i, k, hpair⟩ := H left u hu.1 (he ▸ t₀.val.property.1)
  let c (t : T) := t.val.val
  let p (l : Fin m) (t : T) := closestOnEdge (c t) (v l.castSucc) (v l.succ)
  have hc : LipschitzWith 1 c := lipschitzWith_iff_dist_le_mul.mpr (fun s t => by change dist s t ≤ (1:ℝ) * dist s t; simp)
  have hL (l : Fin m) : LipschitzWith 1 (p l) := by
    simpa only [one_mul, p, Function.comp_def] using (lipschitzWith_closestOnEdge (v l.castSucc) (v l.succ)).comp hc
  have H' (t : T) : medialContacts P (c t) = {p i t, p k t} ∧ p i t ≠ p k t := by
    obtain ⟨z, hz, he⟩ := t.property
    simpa only [p, c, he] using hpair z hz.1 (he ▸ t.val.property.1.1)
  obtain ⟨U, hU, hgap⟩ := local_farArc_infDist_variation hp hr hproper T t₀
    (hL i) (hL k) (fun t => (H' t).1) (fun t => (H' t).2.symm)
  refine ⟨U, hU, fun s hs t ht q => ?_⟩
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hg := hgap s hs t ht (e q)
  change |infDist (e q) (e '' rootMedialFarArc hp hr hproper s.val) - infDist (e q) (e '' rootMedialFarArc hp hr hproper t.val)| ≤ _ at hg
  rw [infDist_image e.isometry, infDist_image e.isometry] at hg
  let D := (3 + 2 * Real.pi) * dist s t
  have hd : dist s t ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg Real.pi_pos.le (dist_nonneg (x := s) (y := t)), dist_nonneg (x := s) (y := t)]
  have hrad (a b : T) : clearance P (c a) ≤ clearance P (c b) + dist a b := infDist_le_infDist_add_dist
  have h₁ := hrad s t
  have h₂ := hrad t s
  rw [dist_comm t s] at h₂
  have h₃ := abs_le.mp hg
  change |min (clearance P (c s)) _ - min (clearance P (c t)) _| ≤ D
  rw [abs_le]
  constructor <;> rcases le_total (clearance P (c s)) (infDist q (rootMedialFarArc hp hr hproper s.val)) with h | h <;>
    rcases le_total (clearance P (c t)) (infDist q (rootMedialFarArc hp hr hproper t.val)) with h' | h' <;>
    simp only [min_eq_left, min_eq_right, h, h'] <;> linarith [h₃.1, h₃.2]

-- Keep the graph incidence hypothesis in the existing public interface.
set_option linter.unusedVariables false in
/-- The true graph edge admits a finite subdivision with a universal
local scale slope, measured in Euclidean center displacement. The contact
labels and their Lipschitz bounds are obtained from the polygon. -/
theorem local_scale_variation_on_medial_edge_cells {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {root : Plane} (hr : root ∈ medialAxis P)
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j)) :
    ∃ cuts : Finset ℝ, ∀ left : Finset ℝ,
      let I := signInterval cuts left ∩ Ioo (E.left j) (E.right j)
      let T : Set ↥(medialAxis P \ {root}) := {x | x.val ∈ E.curve j '' I}
      ∀ t₀ : T, ∃ U ∈ 𝓝 t₀, ∀ s ∈ U, ∀ t ∈ U, ∀ q : Plane,
        |rootFarArcScale hp hr hproper q s.val - rootFarArcScale hp hr hproper q t.val| ≤
          (3 + 2 * Real.pi) * dist s t :=
  local_scale_variation_on_quadratic_cells hp hproper hr hquad
    (E.injective_curve j) (E.continuous_curve j) (E.left j) (E.right j)

theorem vertex_notMem_walkImage_of_notMem_support {K : Set Plane}
    {E : EmbeddedArcGraph K} {u v w : E.Vertex} {p : E.graph.Walk u v}
    (h : w ∉ p.support) : w.val ∉ E.walkImage p := by
  rintro (⟨z, hz, he⟩ | hArc)
  · exact h ((Subtype.ext he) ▸ hz)
  obtain ⟨j, hj⟩ := mem_iUnion.mp hArc
  rcases (E.mem_closedArc_iff j.val w.val).mp hj with he | he | hi
  · exact h ((Subtype.ext he).symm ▸ p.fst_mem_support_of_mem_edges j.property)
  · exact h ((Subtype.ext he).symm ▸ p.snd_mem_support_of_mem_edges j.property)
  · exact disjoint_left.mp (E.interior_disjoint_vertices j.val) hi w.property

/-- The open arc of the root-facing edge is in the component of the
root after removal of its far endpoint. This uses the tail of the
unique simple path and excludes boundary leaves. -/
theorem root_facing_openArc_subset_medialComponent {P : Set Plane}
    {E : EmbeddedArcGraph (closure (medialAxis P))} (hTree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {x z root : E.Vertex} (hx : x.val ∈ P) (hr : root.val ∈ P) (hxr : x ≠ root)
    (j : E.Edge)
    (hor : (E.source j = x ∧ E.target j = z) ∨ (E.source j = z ∧ E.target j = x))
    (hrootSide : (E.graph.deleteEdges {s(x, z)}).Reachable root z) :
    E.openArc j ⊆ connectedComponentIn (medialAxis P \ {x.val}) root.val := by
  obtain ⟨p, hp⟩ := hTree.connected.exists_isPath x root
  have hpn := Walk.not_nil_of_ne hxr (p := p)
  have hnot : ¬ (E.graph.deleteEdges {s(x, z)}).Reachable x root := by
    intro h
    exact ((tree_edge_root_side hTree (show E.graph.Adj x z from ⟨j, hor⟩) root).mp
      h.symm) hrootSide
  have hz : z = p.snd := hp.eq_snd_of_mem_edges (p.mem_edges_of_not_reachable_deleteEdges hnot)
  have hzP : z.val ∈ P := hz.symm ▸ medialAxisTree_path_vertices_mem hleaf hx hr hp
    (by rw [← p.cons_support_tail hpn]; exact List.mem_cons_of_mem _ p.tail.start_mem_support)
  have hxout : x ∉ p.tail.support := by
    have hnd := hp.support_nodup
    rw [← p.cons_support_tail hpn, List.nodup_cons] at hnd
    exact hnd.1
  let K := E.walkImage p.tail
  let S := medialAxis P \ {x.val}
  have hKS : K ⊆ S := fun w hw =>
    ⟨medialAxisTree_path_image_subset hmed hleaf (hz ▸ hzP) hr hp.tail hw,
      fun he => vertex_notMem_walkImage_of_notMem_support hxout (he ▸ hw)⟩
  have hk : IsPreconnected K := (E.isPathConnected_walkImage p.tail).isConnected.isPreconnected
  have hrootK : root.val ∈ K := E.vertex_mem_walkImage p.tail.end_mem_support
  have hzK : z.val ∈ K := hz.symm ▸ E.vertex_mem_walkImage p.tail.start_mem_support
  obtain ⟨f, hf, hfi, h₀, h₁, hArc, _⟩ := E.exists_oriented_curve j hor
  let B := f '' Ioc (0 : ℝ) 1
  have hB : IsPreconnected B := isPreconnected_Ioc.image f hf.continuousOn
  have hzB : z.val ∈ B := ⟨1, ⟨zero_lt_one, le_rfl⟩, h₁⟩
  have hBS : B ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, fun he => ht.1.ne (hfi (h₀.trans he.symm))⟩
    rcases lt_or_eq_of_le ht.2 with h | rfl
    · rw [hmed]
      exact Or.inr (mem_iUnion.mpr ⟨j, hArc ▸ mem_image_of_mem f ⟨ht.1, h⟩⟩)
    · rw [h₁]
      exact (hKS hzK).1
  intro w hw
  apply (hk.union z.val hzK hzB hB).subset_connectedComponentIn (Or.inl hrootK)
    (union_subset hKS hBS)
  exact Or.inr (image_mono Ioo_subset_Ioc_self (hArc.symm ▸ hw))


private theorem openArc_in_endpoint_component_away_from_vertex {P : Set Plane}
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    {x z root : E.Vertex} (hx : x.val ∈ P) (hxr : x ≠ root) (j : E.Edge)
    (hor : (E.source j = x ∧ E.target j = z) ∨ (E.source j = z ∧ E.target j = x)) :
    E.openArc j ⊆ connectedComponentIn (medialAxis P \ {root.val}) x.val := by
  obtain ⟨f, hf, _, h₀, _, he, _⟩ := E.exists_oriented_curve j hor
  let B := f '' Ico (0 : ℝ) 1
  have hB : IsPreconnected B := isPreconnected_Ico.image f hf.continuousOn
  have hxB : x.val ∈ B := ⟨0, ⟨le_rfl, zero_lt_one⟩, h₀⟩
  have hBS : B ⊆ medialAxis P \ {root.val} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, h₀]
      refine ⟨?_, fun he => hxr (Subtype.ext he)⟩
      exact Eq.mpr (congrArg (fun S : Set Plane => x.val ∈ S) hmed)
        (Or.inl ⟨x.property, hx⟩)
    · have hw : f t ∈ E.openArc j := he ▸ mem_image_of_mem f ⟨h, ht.2⟩
      refine ⟨?_, fun hh => ?_⟩
      · rw [hmed]
        exact Or.inr (mem_iUnion.mpr ⟨j, hw⟩)
      · exact disjoint_left.mp (E.interior_disjoint_vertices j) hw (hh.symm ▸ root.property)
  intro w hw
  exact hB.subset_connectedComponentIn hxB hBS (image_mono Ioo_subset_Ico_self (he.symm ▸ hw))

set_option maxHeartbeats 500000 in
/-- On a genuine quadratic edge of the medial tree, approaching the
endpoint from the root side gives the angle maximum at that endpoint.
The root, arrival endpoint, and pole are all specified in the polygon. -/
theorem tendsto_angle_and_scale_on_root_facing_tree_edge {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (hTree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {x z root : E.Vertex} (hx : x.val ∈ P) (hr : root.val ∈ P) (hxr : x ≠ root)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j)) {s : ℝ}
    (hor : (E.source j = x ∧ E.target j = z ∧ s = E.left j) ∨
      (E.source j = z ∧ E.target j = x ∧ s = E.right j))
    (hrootSide : (E.graph.deleteEdges {Sym2.mk x z}).Reachable root z)
    {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Ioo (E.left j) (E.right j))
    (htend : Tendsto t atTop (𝓝 s)) :
    ∃ (hroot : root.val ∈ medialAxis P) (xx : ↥(medialAxis P \ {root.val}))
      (_ : xx.val = x.val) (xs : ℕ → ↥(medialAxis P \ {root.val})),
      (∀ i, (xs i).val = E.curve j (t i)) ∧
      (∀ q : Plane, Tendsto (fun i => rootFarArcScale hp hroot hproper q (xs i)) atTop
        (𝓝 (rootFarArcScale hp hroot hproper q xx))) ∧
      ∀ (q : Plane), q ∈ sphere root.val (clearance P root.val) → q ∈ P →
        q ∉ medialNearArc hp hroot xx.property hproper →
        Tendsto (fun i => rootFarArcSineMax hp hroot hproper
          (Complex.orthonormalBasisOneI.repr.symm q) (xs i)) atTop
          (𝓝 (rootFarArcSineMax hp hroot hproper (Complex.orthonormalBasisOneI.repr.symm q) xx)) := by
  have hxM : x.val ∈ medialAxis P := Eq.mpr (congrArg (fun S : Set Plane => x.val ∈ S) hmed)
    (Or.inl ⟨x.property, hx⟩)
  have hrM : root.val ∈ medialAxis P := Eq.mpr (congrArg (fun S : Set Plane => root.val ∈ S) hmed)
    (Or.inl ⟨root.property, hr⟩)
  have hs : E.curve j s = x.val := by
    rcases hor with ⟨h, _, rfl⟩ | ⟨_, h, rfl⟩
    · exact congrArg Subtype.val h
    · exact congrArg Subtype.val h
  have hor' : (E.source j = x ∧ E.target j = z) ∨ 
      (E.source j = z ∧ E.target j = x) := hor.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  have hside : (∀ᶠ i in atTop, s < t i) ∨ (∀ᶠ i in atTop, t i < s) := by
    rcases hor with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Or.inl (Filter.Eventually.of_forall fun i => (ht i).1)
    · exact Or.inr (Filter.Eventually.of_forall fun i => (ht i).2)
  obtain ⟨v, hv, d, k, hd, hdir⟩ :=
    hquad.exists_directed_approach (E.injective_curve j) htend hside
  have hin := root_facing_openArc_subset_medialComponent hTree hmed hleaf hx hr hxr j hor' hrootSide
  have hbase := openArc_in_endpoint_component_away_from_vertex hmed hx hxr j hor'
  let X := ↥(medialAxis P \ {root.val})
  let T : Set X := {w | w.val ∈ connectedComponentIn (medialAxis P \ {root.val}) x.val}
  let xx : X := ⟨x.val, hxM, fun he => hxr (Subtype.ext he)⟩
  let xxT : T := ⟨xx, mem_connectedComponentIn xx.property⟩
  let xs (i : ℕ) : X := ⟨E.curve j (t i),
    connectedComponentIn_subset _ _ (hbase (mem_image_of_mem _ (ht i)))⟩
  let xsT (i : ℕ) : T := ⟨xs i, hbase (mem_image_of_mem _ (ht i))⟩
  have htlim : Tendsto xsT atTop (𝓝 xxT) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_subtype_rng.mpr
    change Tendsto (E.curve j ∘ t) atTop (𝓝 x.val)
    rw [← hs]
    exact ((E.continuous_curve j).tendsto s).comp htend
  have hdir' : ∀ᶠ i in atTop, 0 < k i ∧ (xsT i).val.val - xxT.val.val = k i • d i := by
    change ∀ᶠ i in atTop, 0 < k i ∧ E.curve j (t i) - x.val = k i • d i
    rwa [← hs]
  have hbranch := Filter.Eventually.of_forall (f := atTop) (fun i => hin (mem_image_of_mem _ (ht i)))
  refine ⟨hrM, xx, rfl, xs, fun _ => rfl, fun q =>
    tendsto_rootFarArcScale_of_directed_sequence hp hrM hproper T hv htlim hd hdir' hbranch q,
    fun q hqS hqP hqN => ?_⟩
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hqne : e q ≠ e root.val := by
    intro he
    have h := mem_sphere.mp hqS
    rw [e.injective he, _root_.dist_self] at h
    exact (clearance_pos hp.1 hproper hr).ne' h.symm
  have hqavoid (p : T) : e q ∉ e '' rootMedialFarArc hp hrM hproper p.val := by
    rintro ⟨w, hw, he⟩
    have hdisk := hp.pole_avoids_closedDisks_in_medialComponent hrM xx.property hproper
      hqS hqP hqN p.property
    exact hdisk (e.injective he ▸ sphere_subset_closedBall hw.1)
  exact tendsto_rootFarArcSineMax_of_directed_sequence hp hrM hproper T hv htlim hd hdir'
    hbranch hqne hqavoid


theorem tendsto_rootFarArcSineMax_on_root_facing_tree_edge {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (hTree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {x z root : E.Vertex} (hx : x.val ∈ P) (hr : root.val ∈ P) (hxr : x ≠ root)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j)) {s : ℝ}
    (hor : (E.source j = x ∧ E.target j = z ∧ s = E.left j) ∨
      (E.source j = z ∧ E.target j = x ∧ s = E.right j))
    (hrootSide : (E.graph.deleteEdges {Sym2.mk x z}).Reachable root z)
    {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Ioo (E.left j) (E.right j))
    (htend : Tendsto t atTop (𝓝 s)) :
    ∃ (hroot : root.val ∈ medialAxis P) (xx : ↥(medialAxis P \ {root.val}))
      (_ : xx.val = x.val) (xs : ℕ → ↥(medialAxis P \ {root.val})),
      (∀ i, (xs i).val = E.curve j (t i)) ∧
      ∀ (q : Plane), q ∈ sphere root.val (clearance P root.val) → q ∈ P →
        q ∉ medialNearArc hp hroot xx.property hproper →
        Tendsto (fun i => rootFarArcSineMax hp hroot hproper
          (Complex.orthonormalBasisOneI.repr.symm q) (xs i)) atTop
          (𝓝 (rootFarArcSineMax hp hroot hproper (Complex.orthonormalBasisOneI.repr.symm q) xx)) := by
  obtain ⟨hrM, xx, hxx, xs, hxs, _, hang⟩ := tendsto_angle_and_scale_on_root_facing_tree_edge
    hp hproper hTree hmed hleaf hx hr hxr j hquad hor hrootSide ht htend
  exact ⟨hrM, xx, hxx, xs, hxs, hang⟩

/-- The far-arc angle along a plane parameterization, with value zero
at parameter values outside the punctured medial axis. -/
def parametrizedRootFarArcSineMax {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hroot : root ∈ medialAxis P) (hproper : P ≠ univ)
    (q : ℂ) (f : ℝ → Plane) (t : ℝ) : ℝ := by
  classical
  exact if h : f t ∈ medialAxis P \ {root} then rootFarArcSineMax hp hroot hproper q ⟨f t, h⟩
    else 0

/-- The actual angle function on a root-facing parameter edge is
continuous at its arrival endpoint when approached from that edge. -/
theorem tendsto_parametrizedRootFarArcSineMax_on_root_facing_tree_edge {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (hTree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {x z root : E.Vertex} (hx : x.val ∈ P) (hr : root.val ∈ P) (hxr : x ≠ root)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j)) {s : ℝ}
    (hor : (E.source j = x ∧ E.target j = z ∧ s = E.left j) ∨
      (E.source j = z ∧ E.target j = x ∧ s = E.right j))
    (hrootSide : (E.graph.deleteEdges {Sym2.mk x z}).Reachable root z)
    {q : Plane} (hqS : q ∈ sphere root.val (clearance P root.val)) (hqP : q ∈ P)
    (hroot : root.val ∈ medialAxis P) (hxM : x.val ∈ medialAxis P \ {root.val})
    (hqN : q ∉ medialNearArc hp hroot hxM hproper) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let A := parametrizedRootFarArcSineMax hp hroot hproper (e q) (E.curve j)
    Tendsto A (𝓝[Ioo (E.left j) (E.right j)] s) (𝓝 (A s)) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let A := parametrizedRootFarArcSineMax hp hroot hproper (e q) (E.curve j)
  let I := Ioo (E.left j) (E.right j)
  change Tendsto A (𝓝[I] s) (𝓝 (A s))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hn
  have hbad : ∃ᶠ t in 𝓝[I] s, t ∈ I ∧ ε ≤ dist (A t) (A s) := by
    have hbad' : ∃ᶠ t in 𝓝[I] s, ε ≤ dist (A t) (A s) :=
      (not_eventually.mp hn).mono fun _ h => not_lt.mp h
    exact (hbad'.and_eventually self_mem_nhdsWithin).mono fun _ h => ⟨h.2, h.1⟩
  obtain ⟨t, ht, hbad⟩ := exists_seq_forall_of_frequently hbad
  have htl : Tendsto t atTop (𝓝 s) := ht.mono_right nhdsWithin_le_nhds
  obtain ⟨hroot', xx, hxx, xs, hxs, hlim⟩ := tendsto_rootFarArcSineMax_on_root_facing_tree_edge
    hp hproper hTree hmed hleaf hx hr hxr j hquad hor hrootSide (t := t) (fun i => (hbad i).1) htl
  have hqN' : q ∉ medialNearArc hp hroot' xx.property hproper := by
    have hxx' : xx = (⟨x.val, hxM⟩ : ↥(medialAxis P \ {root.val})) := Subtype.ext hxx
    rw [hxx']
    exact hqN
  have hs : E.curve j s = x.val := by
    rcases hor with ⟨h, _, rfl⟩ | ⟨_, h, rfl⟩
    · exact congrArg Subtype.val h
    · exact congrArg Subtype.val h
  have hA₀ : A s = rootFarArcSineMax hp hroot' hproper (e q) xx := by
    have h : E.curve j s ∈ medialAxis P \ {root.val} := hs.symm ▸ hxM
    have hv : (⟨E.curve j s, h⟩ : ↥(medialAxis P \ {root.val})) = xx :=
      Subtype.ext (hs.trans hxx.symm)
    unfold A parametrizedRootFarArcSineMax
    rw [dif_pos h, hv]
  have hA (i : ℕ) : A (t i) = rootFarArcSineMax hp hroot' hproper (e q) (xs i) := by
    have h : E.curve j (t i) ∈ medialAxis P \ {root.val} := hxs i ▸ (xs i).property
    have hv : (⟨E.curve j (t i), h⟩ : ↥(medialAxis P \ {root.val})) = xs i :=
      Subtype.ext (hxs i).symm
    unfold A parametrizedRootFarArcSineMax
    rw [dif_pos h, hv]
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp (hlim q hqS hqP hqN') ε hε).exists
  rw [← hA i, ← hA₀] at hi
  exact (hbad i).2.not_gt hi


/-- An incoming traversal inherits the angle limit from its final edge.
The edge parameter may run in either direction. -/
theorem tendsto_parametrizedRootFarArcSineMax_of_eventually_on_root_facing_tree_edge
    {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (hTree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {x z root : E.Vertex} (hx : x.val ∈ P) (hr : root.val ∈ P) (hxr : x ≠ root)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j)) {s : ℝ}
    (hor : (E.source j = x ∧ E.target j = z ∧ s = E.left j) ∨
      (E.source j = z ∧ E.target j = x ∧ s = E.right j))
    (hrootSide : (E.graph.deleteEdges {Sym2.mk x z}).Reachable root z)
    {q : Plane} (hqS : q ∈ sphere root.val (clearance P root.val)) (hqP : q ∈ P)
    (hroot : root.val ∈ medialAxis P) (hxM : x.val ∈ medialAxis P \ {root.val})
    (hqN : q ∉ medialNearArc hp hroot hxM hproper)
    {ι : Type*} {L : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u L (𝓝 s))
    (huI : ∀ᶠ i in L, u i ∈ Ioo (E.left j) (E.right j))
    {p : ι → ↥(medialAxis P \ {root.val})}
    (hpEdge : ∀ᶠ i in L, (p i).val = E.curve j (u i)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    Tendsto (fun i => rootFarArcSineMax hp hroot hproper (e q) (p i)) L
      (𝓝 (rootFarArcSineMax hp hroot hproper (e q) ⟨x.val, hxM⟩)) := by
  intro e
  let A := parametrizedRootFarArcSineMax hp hroot hproper (e q) (E.curve j)
  have hs : E.curve j s = x.val := by
    rcases hor with ⟨h, _, rfl⟩ | ⟨_, h, rfl⟩
    · exact congrArg Subtype.val h
    · exact congrArg Subtype.val h
  have hA : Tendsto A (𝓝[Ioo (E.left j) (E.right j)] s) (𝓝 (A s)) :=
    tendsto_parametrizedRootFarArcSineMax_on_root_facing_tree_edge hp hproper hTree
      hmed hleaf hx hr hxr j hquad hor hrootSide hqS hqP hroot hxM hqN
  have hsA : A s = rootFarArcSineMax hp hroot hproper (e q) ⟨x.val, hxM⟩ := by
    unfold A parametrizedRootFarArcSineMax
    split
    · congr 1
      exact Subtype.ext hs
    · exact False.elim (by rename_i h; exact h (hs.symm ▸ hxM))
  rw [← hsA]
  refine (hA.comp (tendsto_nhdsWithin_iff.mpr ⟨hu, huI⟩)).congr' ?_
  filter_upwards [hpEdge] with i hi
  change A (u i) = _
  unfold A parametrizedRootFarArcSineMax
  split
  · congr 1
    exact Subtype.ext hi.symm
  · exact False.elim (by rename_i h; exact h (hi ▸ (p i).property))

/-- Closed superlevel sets supply a first crossing. Continuity from the
incoming direction suffices for equality at that crossing, even when the
angle can jump downward after it. -/
theorem exists_first_angle_threshold_of_left_tendsto {g : ℝ → ℝ} {a b κ : ℝ}
    (hab : a ≤ b) (ha : g a < κ) (hb : κ ≤ g b)
    (hclosed : IsClosed (Icc a b ∩ {t | κ ≤ g t}))
    (hleft : ∀ t ∈ Ioc a b, Tendsto g (𝓝[Ioo a t] t) (𝓝 (g t))) :
    ∃ t ∈ Ioc a b, g t = κ ∧ (∀ s ∈ Ico a t, g s < κ) ∧
      IsGreatest (g '' Icc a t) κ := by
  let F := Icc a b ∩ {t | κ ≤ g t}
  have hF : IsCompact F := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨t, ht, hmin⟩ := hF.exists_isMinOn ⟨b, ⟨hab, le_rfl⟩, hb⟩ continuous_id.continuousOn
  have hat : a < t := lt_of_le_of_ne ht.1.1 (fun h => ha.not_ge (h.symm ▸ ht.2))
  have hbefore (s : ℝ) (hs : s ∈ Ico a t) : g s < κ := by
    by_contra! h
    exact hs.2.not_ge (hmin ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, h⟩)
  have : (𝓝[Ioo a t] t).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo hat.ne]
    exact ⟨hat.le, le_rfl⟩
  have hmem : ∀ᶠ s in 𝓝[Ioo a t] t, s ∈ Ioo a t := self_mem_nhdsWithin
  have hle : g t ≤ κ := isClosed_Iic.mem_of_tendsto (hleft t ⟨hat, ht.1.2⟩)
    (hmem.mono fun s hs => (hbefore s ⟨hs.1.le, hs.2⟩).le)
  have he : g t = κ := le_antisymm hle ht.2
  refine ⟨t, ⟨hat, ht.1.2⟩, he, hbefore, ⟨⟨t, ⟨hat.le, le_rfl⟩, he⟩, ?_⟩⟩
  rintro _ ⟨s, hs, rfl⟩
  rcases lt_or_eq_of_le hs.2 with hst | rfl
  · exact (hbefore s ⟨hs.1, hst⟩).le
  · exact hle

/-- On an active medial branch the actual angle has closed superlevel sets.
A continuous traversal with incoming angle limits therefore admits a first
threshold, even if the angle on the traversal is only left continuous. -/
theorem JordanPolygon.exists_first_bishopAngle_threshold_on_medialComponent
    {P : Set Plane} (hp : JordanPolygon P) {root x q : Plane}
    (hroot : root ∈ medialAxis P) (hx : x ∈ medialAxis P \ {root}) (hproper : P ≠ univ)
    (hqS : q ∈ sphere root (clearance P root)) (hqP : q ∈ P)
    (hqN : q ∉ medialNearArc hp hroot hx hproper)
    {p : ℝ → {v : ↥(medialAxis P \ {root}) |
      v.val ∈ connectedComponentIn (medialAxis P \ {root}) x}}
    {a b κ : ℝ} (hab : a ≤ b) (hpcont : ContinuousOn p (Icc a b)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let g (t : ℝ) := rootFarArcSineMax hp hroot hproper (e q) (p t).val
    g a < κ → κ ≤ g b →
    (∀ t ∈ Ioc a b, Tendsto g (𝓝[Ioo a t] t) (𝓝 (g t))) →
    ∃ t ∈ Ioc a b, (∀ s ∈ Ico a t, g s < κ) ∧ IsGreatest (g '' Icc a t) κ ∧
      ∃ w ∈ rootMedialFarArc hp hroot hproper (p t).val,
        bishopTangentSine (e root) (e q) (e w) (Complex.I * (e w - e (p t).val.val)) = κ := by
  intro e g ha hb hleft
  have hclosed := hpcont.preimage_isClosed_of_isClosed isClosed_Icc
    (hp.isClosed_superlevel_bishopAngle_on_medialComponent hroot hx hproper hqS hqP hqN κ)
  obtain ⟨t, ht, htκ, hbefore, hmax⟩ :=
    exists_first_angle_threshold_of_left_tendsto hab ha hb hclosed hleft
  let c := (p t).val
  have hqne : e q ≠ e root := by
    intro he
    have h := mem_sphere.mp hqS
    rw [e.injective he, _root_.dist_self] at h
    exact (clearance_pos hp.1 hproper hroot.1).ne' h.symm
  have hroot' : root ∈ medialAxis P \ {c.val} :=
    ⟨hroot, fun he => c.property.2 he.symm⟩
  have havoid : e q ∉ e '' rootMedialFarArc hp hroot hproper c := by
    rintro ⟨w, hw, he⟩
    exact hp.pole_avoids_closedDisks_in_medialComponent hroot hx hproper hqS hqP hqN
      (p t).property (e.injective he ▸ sphere_subset_closedBall hw.1)
  let angle (w : Plane) := bishopTangentSine (e root) (e q) (e w)
    (Complex.I * (e w - e c.val))
  obtain ⟨w, hw, hwmax⟩ :=
    exists_isMaxOn_bishopFarArcSine hp c.property.1 hroot' hproper hqne havoid
  have hgreat : IsGreatest (angle '' rootMedialFarArc hp hroot hproper c) (angle w) := by
    refine ⟨mem_image_of_mem _ hw, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hwmax hz
  exact ⟨t, ht, hbefore, hmax, w, hw, hgreat.csSup_eq.symm.trans htκ⟩

/-- One-sided angle growth from each entry vertex controls the distance to
the first threshold on a finite concatenation. Downward jumps on departure
from vertices are allowed. -/
theorem exists_first_angle_threshold_on_finite_traversal {g : ℝ → ℝ}
    (v : ℕ → ℝ) (n : ℕ) (hv : Monotone v) {κ L : ℝ}
    (ha : g (v 0) < κ) (hb : κ ≤ g (v n))
    (hclosed : ∀ i < n, IsClosed (Icc (v i) (v (i+1)) ∩ {t | κ ≤ g t}))
    (hleft : ∀ i < n, ∀ t ∈ Ioc (v i) (v (i+1)), Tendsto g (𝓝[Ioo (v i) t] t) (𝓝 (g t)))
    (hstep : ∀ i < n, ∀ u ∈ Icc (v i) (v (i+1)), g u - g (v i) ≤ L * (u - v i)) :
    ∃ t ∈ Ioc (v 0) (v n), g t = κ ∧ (∀ s ∈ Ico (v 0) t, g s < κ) ∧
      IsGreatest (g '' Icc (v 0) t) κ ∧ κ - g (v 0) ≤ L * (t - v 0) := by
  have hglue (k : ℕ) (hk : k ≤ n) :
      IsClosed (Icc (v 0) (v k) ∩ {t | κ ≤ g t}) ∧
      ∀ t ∈ Ioc (v 0) (v k), Tendsto g (𝓝[Ioo (v 0) t] t) (𝓝 (g t)) := by
    induction k with
    | zero =>
      have hempty : Icc (v 0) (v 0) ∩ {t | κ ≤ g t} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t h
        have he := le_antisymm h.1.2 h.1.1
        exact ha.not_ge (he ▸ h.2)
      rw [hempty]
      simp
    | succ k ih =>
      obtain ⟨hc, hl⟩ := ih (Nat.le_of_succ_le hk)
      have hkn := Nat.lt_of_succ_le hk
      constructor
      · rw [← Icc_union_Icc_eq_Icc (hv (Nat.zero_le k)) (hv (Nat.le_succ k)), union_inter_distrib_right]
        exact hc.union (hclosed k hkn)
      · intro t ht
        by_cases h : t ≤ v k
        · exact hl t ⟨ht.1, h⟩
        · have hkt := lt_of_not_ge h
          apply (hleft k hkn t ⟨hkt, ht.2⟩).mono_left
          rw [nhdsWithin_restrict' (Ioo (v 0) t) (Ioi_mem_nhds hkt)]
          exact nhdsWithin_mono _ fun u hu => ⟨hu.2, hu.1.2⟩
  obtain ⟨hc, hl⟩ := hglue n le_rfl
  obtain ⟨t, ht, he, hbefore, hmax⟩ := exists_first_angle_threshold_of_left_tendsto
    (hv (Nat.zero_le n)) ha hb hc hl
  have H (k : ℕ) (hk : k ≤ n) :
      g (min t (v k)) - g (v 0) ≤ L * (min t (v k) - v 0) := by
    induction k with
    | zero => simp [min_eq_right ht.1.le]
    | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      by_cases h : t ≤ v k
      · simpa [min_eq_left h, min_eq_left (h.trans (hv (Nat.le_succ k)))] using hprev
      · have hkt := le_of_not_ge h
        rw [min_eq_right hkt] at hprev
        have hnext := hstep k (Nat.lt_of_succ_le hk) (min t (v (k+1)))
          ⟨le_min hkt (hv (Nat.le_succ k)), min_le_right _ _⟩
        linarith only [hprev, hnext]
  have hdist := H n le_rfl
  rw [min_eq_left ht.2] at hdist
  exact ⟨t, ht, he, hbefore, hmax, he ▸ hdist⟩

/-- Extend a one-sided slope bound across a single edge when departure
is lower semicontinuous and arrival is continuous from inside the edge. -/
theorem drop_le_on_edge_of_arrival {g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hdepart : LowerSemicontinuousWithinAt g (Ioo a b) a)
    (harrive : Tendsto g (𝓝[Ioo a b] b) (𝓝 (g b)))
    (hstep : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo s b, g s - g t ≤ L * (t-s)) :
    g a - g b ≤ L * (b-a) := by
  have hn (x : ℝ) (hx : x ∈ Icc a b) : (𝓝[Ioo a b] x).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rwa [closure_Ioo hab.ne]
  have := hn b (right_mem_Icc.mpr hab.le)
  have hb (s : ℝ) (hs : s ∈ Ioo a b) : g s - g b ≤ L * (b-s) := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub harrive)
      (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.sub tendsto_const_nhds))
    have ht : ∀ᶠ t in 𝓝[Ioo a b] b, s < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.2)
    filter_upwards [ht, self_mem_nhdsWithin] with t hst ht'
    exact hstep s hs t ⟨hst, ht'.2⟩
  have := hn a (left_mem_Icc.mpr hab.le)
  by_contra! hfail
  obtain ⟨k, hbelow, hk⟩ := exists_between hfail
  apply hbelow.not_ge
  have hka : k + g b < g a := by linarith
  have hlim : Tendsto (fun s : ℝ => L * (b-s)) (𝓝[Ioo a b] a) (𝓝 (L*(b-a))) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [hdepart (k + g b) hka, self_mem_nhdsWithin] with s hs hs'
  linarith only [hs, hb s hs']

/-- The endpoint loss over finitely many edges carries the same slope
constant even if the function jumps upward on leaving a vertex. -/
theorem drop_le_on_finite_edges_of_arrival {g : ℝ → ℝ} (v : ℕ → ℝ) (n : ℕ) {L : ℝ}
    (hv : ∀ i < n, v i < v (i+1))
    (hdepart : ∀ i < n, LowerSemicontinuousWithinAt g (Ioo (v i) (v (i+1))) (v i))
    (harrive : ∀ i < n, Tendsto g (𝓝[Ioo (v i) (v (i+1))] (v (i+1))) (𝓝 (g (v (i+1)))))
    (hstep : ∀ i < n, ∀ s ∈ Ioo (v i) (v (i+1)), ∀ t ∈ Ioo s (v (i+1)),
      g s - g t ≤ L * (t-s)) :
    g (v 0) - g (v n) ≤ L * (v n - v 0) := by
  have h (k : ℕ) (hk : k ≤ n) : g (v 0) - g (v k) ≤ L * (v k - v 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkn := Nat.lt_of_succ_le hk
      have hlast := drop_le_on_edge_of_arrival (hv k hkn) (hdepart k hkn) (harrive k hkn) (hstep k hkn)
      linarith only [ih hkn.le, hlast]
  exact h n le_rfl

/-- Split at the actual finite set of exceptional parameters. Only
partition endpoints need an endpoint estimate. -/
private theorem drop_le_across_finite_cuts (cuts : Finset ℝ) {g : ℝ → ℝ} {L : ℝ}
    {a b : ℝ} (hab : a < b)
    (hcell : ∀ u v, a ≤ u → v ≤ b → u < v → (v = b ∨ v ∈ cuts) →
      (∀ x ∈ Ioo u v, x ∉ cuts) → g u - g v ≤ L * (v-u)) :
    g a - g b ≤ L * (b-a) := by
  classical
  induction cuts using Finset.induction_on generalizing a b with
  | empty => exact hcell a b le_rfl le_rfl hab (Or.inl rfl) (by simp)
  | @insert k S hk ih =>
    by_cases hin : k ∈ Ioo a b
    · have hleft := ih (a := a) (b := k) hin.1 (fun u v hu hv huv he hfree =>
        hcell u v hu (hv.trans hin.2.le) huv
          (he.elim (fun h => Or.inr (h.symm ▸ Finset.mem_insert_self _ _))
            (fun h => Or.inr (Finset.mem_insert_of_mem h)))
          (fun x hx (hm : x ∈ insert k S) => (Finset.mem_insert.mp hm).elim (hx.2.trans_le hv).ne (hfree x hx)))
      have hright := ih (a := k) (b := b) hin.2 (fun u v hu hv huv he hfree =>
        hcell u v (hin.1.le.trans hu) hv huv (he.imp_right Finset.mem_insert_of_mem)
          (fun x hx (hm : x ∈ insert k S) => (Finset.mem_insert.mp hm).elim (hu.trans_lt hx.1).ne' (hfree x hx)))
      linarith only [hleft, hright]
    · apply ih hab
      intro u v hu hv huv he hfree
      apply hcell u v hu hv huv (he.imp_right Finset.mem_insert_of_mem)
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hs
      · exact hin ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩
      · exact hfree x hx hs

/-- Along an increasing quadratic parameter the scale has its incoming
value wherever the preceding part lies in the component of the root. -/
theorem tendsto_scale_from_left_on_quadratic_edge {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (p : ℝ → ↥(medialAxis P \ {root})) {f : ℝ → Plane} (hf : HasQuadraticParam f)
    (hi : Function.Injective f) {a t : ℝ} (hc : ContinuousWithinAt p (Ioo a t) t)
    (he : (p t).val = f t) (hparam : ∀ s ∈ Ioo a t, (p s).val = f s)
    (hroot : ∀ᶠ s in 𝓝[Ioo a t] t,
      (p s).val ∈ connectedComponentIn (medialAxis P \ {(p t).val}) root)
    (q : Plane) :
    Tendsto (fun s => rootFarArcScale hp hr hproper q (p s)) (𝓝[Ioo a t] t)
      (𝓝 (rootFarArcScale hp hr hproper q (p t))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra h
  have hb := (not_eventually.mp h).and_eventually (show ∀ᶠ s in 𝓝[Ioo a t] t, s ∈ Ioo a t from self_mem_nhdsWithin)
  obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently hb
  have hsl := hs.mono_right nhdsWithin_le_nhds
  obtain ⟨v, hv, D, k, hD, hdir⟩ := hf.exists_directed_approach hi hsl
    (Or.inr (Eventually.of_forall fun i => (hbad i).2.2))
  let T : Set ↥(medialAxis P \ {root}) := univ
  let z (u : ℝ) : T := ⟨p u, trivial⟩
  have hz : Tendsto (z ∘ s) atTop (𝓝 (z t)) := tendsto_subtype_rng.mpr (hc.tendsto.comp hs)
  have hd : ∀ᶠ i in atTop, 0 < k i ∧ (z (s i)).val.val - (z t).val.val = k i • D i := by
    filter_upwards [hdir] with i hi'
    change 0 < k i ∧ (p (s i)).val - (p t).val = _
    rwa [he, hparam _ (hbad i).2]
  have hlim := tendsto_rootFarArcScale_of_directed_sequence hp hr hproper T hv hz hD hd (hs hroot) q
  obtain ⟨i, hclose⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  exact (hbad i).1 hclose

/-- The arrival-side scale drop estimate for an injective quadratic piece,
including exceptional contact parameters. -/
theorem scale_drop_along_quadratic {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {root : Plane} (hr : root ∈ medialAxis P)
    {f : ℝ → Plane} (hquad : HasQuadraticParam f)
    (hinj : Function.Injective f) (hcont : Continuous f) (lo hi : ℝ) :
    ∃ cuts : Finset ℝ, ∀ a b : ℝ, a < b → ∀ (p : ℝ → ↥(medialAxis P \ {root}))
      (K : ℝ≥0), LipschitzOnWith K p (Icc a b) →
      (∀ t ∈ Ioo a b, (p t).val = f t ∧ t ∈ Ioo lo hi) →
      ∀ q : Plane, let G (t : ℝ) := rootFarArcScale hp hr hproper q (p t)
      (∀ t ∈ Ioc a b, t = b ∨ t ∈ cuts → (p t).val = f t ∧
        ∀ᶠ s in 𝓝[Ioo a t] t, (p s).val ∈ connectedComponentIn (medialAxis P \ {(p t).val}) root) →
      G a - G b ≤ (3 + 2 * Real.pi) * K * (b-a) := by
  obtain ⟨cuts, H⟩ := local_scale_variation_on_quadratic_cells hp hproper hr hquad hinj hcont lo hi
  refine ⟨cuts, ?_⟩
  intro a b hab p K hK hpedge q G harr
  apply drop_le_across_finite_cuts cuts hab
  intro u v hu hv huv he hfree
  apply drop_le_on_edge_of_arrival huv
  · intro c hc
    have hlim := hK.continuousOn u (show u ∈ Icc a b from ⟨hu, huv.le.trans hv⟩)
    exact (hlim.mono_left
      (nhdsWithin_mono u (show Ioo u v ⊆ Icc a b from fun x hx => ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩))) ((lowerSemicontinuous_rootFarArcScale hp hr hproper q) (p u) c hc)
  · obtain ⟨hend, hside⟩ := harr v ⟨hu.trans_lt huv, hv⟩ he
    have hsub : Ioo u v ⊆ Icc a b := fun x hx => ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩
    exact tendsto_scale_from_left_on_quadratic_edge hp hr hproper p hquad hinj
      ((hK.continuousOn v ⟨hu.trans huv.le, hv⟩).mono hsub) hend
      (fun r h => (hpedge r ⟨hu.trans_lt h.1, h.2.trans_le hv⟩).1)
      (nhdsWithin_mono v (Ioo_subset_Ioo hu le_rfl) hside) q
  · intro s hs t ht
    let left := cuts.filter (fun r => r ≤ u)
    have hI {z : ℝ} (hz : z ∈ Ioo u v) : z ∈ signInterval cuts left := by
      classical
      apply mem_iInter.mpr
      intro r
      by_cases h : r.val ≤ u
      · simp only [left, Finset.mem_filter, r.property, h, and_self, if_true, mem_Ioi]
        exact h.trans_lt hz.1
      · have hvr : v ≤ r.val := le_of_not_gt (fun hr' => hfree r.val ⟨lt_of_not_ge h, hr'⟩ r.property)
        simp only [left, Finset.mem_filter, r.property, h, and_false, if_false, mem_Iio]
        exact hz.2.trans_le hvr
    let T : Set ↥(medialAxis P \ {root}) := {x | x.val ∈ f '' (signInterval cuts left ∩ Ioo lo hi)}
    have hin (z : Icc s t) : z.val ∈ Ioo u v := ⟨hs.1.trans_le z.property.1, z.property.2.trans_lt ht.2⟩
    let γ (z : Icc s t) : T := ⟨p z.val, by
      obtain ⟨hz, hzI⟩ := hpedge z.val ⟨hu.trans_lt (hin z).1, (hin z).2.trans_le hv⟩
      exact ⟨z.val, ⟨hI (hin z), hzI⟩, hz.symm⟩⟩
    have hγ : LipschitzWith K γ := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      exact hK.dist_le_mul _ ⟨hu.trans (hin x).1.le, (hin x).2.le.trans hv⟩
        _ ⟨hu.trans (hin y).1.le, (hin y).2.le.trans hv⟩
    apply (le_abs_self _).trans
    apply abs_sub_le_on_traversal ht.1.le (fun z => G z.val) _ (⟨t, ht.1.le, le_rfl⟩ : Icc s t)
    intro z
    obtain ⟨U, hU, hbound⟩ := H left (γ z)
    refine ⟨γ ⁻¹' U, hγ.continuous.continuousAt hU, fun x hx y hy => ?_⟩
    apply (hbound _ hx _ hy q).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hγ.dist_le_mul x y) (by positivity)

-- Keep the graph incidence hypothesis in the existing public interface.
set_option linter.unusedVariables false in
/-- Along a Lipschitz parameter traversal of an actual edge, the scale
loss is bounded across all polynomial cuts. Only arrival limits at the
cuts and final endpoint enter, and departure follows from the closed graph. -/
theorem scale_drop_along_medial_edge {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {root : Plane} (hr : root ∈ medialAxis P)
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j)) :
    ∃ cuts : Finset ℝ, ∀ a b : ℝ, a < b → ∀ (p : ℝ → ↥(medialAxis P \ {root}))
      (K : ℝ≥0), LipschitzOnWith K p (Icc a b) →
      (∀ t ∈ Ioo a b, (p t).val = E.curve j t ∧ t ∈ Ioo (E.left j) (E.right j)) →
      ∀ q : Plane, let G (t : ℝ) := rootFarArcScale hp hr hproper q (p t)
      (∀ t ∈ Ioc a b, t = b ∨ t ∈ cuts → (p t).val = E.curve j t ∧
        ∀ᶠ s in 𝓝[Ioo a t] t, (p s).val ∈ connectedComponentIn (medialAxis P \ {(p t).val}) root) →
      G a - G b ≤ (3 + 2 * Real.pi) * K * (b-a) :=
  scale_drop_along_quadratic hp hproper hr hquad (E.injective_curve j)
    (E.continuous_curve j) (E.left j) (E.right j)

/-- A connected prefix from the root to the source orients every cut of
the edge at once. The resulting bound includes the arrival endpoint. -/
theorem scale_drop_on_edge_after_connected_prefix {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {root : Plane} (hr : root ∈ medialAxis P)
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j))
    {B : Set Plane} (hB : IsPreconnected B) (hBM : B ⊆ medialAxis P)
    (hroot : root ∈ B) (hsrc : (E.source j).val ∈ B)
    {a b : ℝ} (hab : a < b) (ha : E.left j ≤ a) (hb : b ≤ E.right j)
    (havoid : ∀ t ∈ Ioc a b, E.curve j t ∉ B)
    (p : ℝ → ↥(medialAxis P \ {root})) {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc a b))
    (hparam : ∀ t ∈ Icc a b, (p t).val = E.curve j t) (q : Plane) :
    rootFarArcScale hp hr hproper q (p a) - rootFarArcScale hp hr hproper q (p b) ≤
      (3 + 2 * Real.pi) * K * (b-a) := by
  obtain ⟨cuts, H⟩ := scale_drop_along_medial_edge hp hproper hr hmed j hquad
  apply H a b hab p K hK (fun t ht => ⟨hparam t ⟨ht.1.le, ht.2.le⟩,
    ha.trans_lt ht.1, ht.2.trans_le hb⟩) q
  intro t ht _
  have he := hparam t ⟨ht.1.le, ht.2⟩
  refine ⟨he, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  let A := E.curve j '' Ico (E.left j) t
  have hsrcA : (E.source j).val ∈ A := ⟨_, ⟨le_rfl, ha.trans_lt ht.1⟩, rfl⟩
  have hconn : IsPreconnected A := isPreconnected_Ico.image _ (E.continuous_curve j).continuousOn
  have hsub : B ∪ A ⊆ medialAxis P \ {(p t).val} := by
    apply union_subset
    · intro w hw
      exact ⟨hBM hw, fun heq => havoid t ht (he ▸ (heq ▸ hw))⟩
    · rintro _ ⟨r, hrt, rfl⟩
      refine ⟨?_, fun h => hrt.2.ne (E.injective_curve j (h.trans he))⟩
      rcases eq_or_lt_of_le hrt.1 with hh | hh
      · rw [← hh]
        exact hBM hsrc
      · have hmem : E.curve j r ∈ E.openArc j := mem_image_of_mem _ ⟨hh, hrt.2.trans_le (ht.2.trans hb)⟩
        exact Eq.mpr (congrArg (fun S : Set Plane => E.curve j r ∈ S) hmed) (Or.inr (mem_iUnion.mpr ⟨j,hmem⟩))
  apply (hB.union _ hsrc hsrcA hconn).subset_connectedComponentIn (Or.inl hroot) hsub
  exact Or.inr ⟨s, ⟨ha.trans hs.1.le, hs.2⟩, (hparam s ⟨hs.1.le, hs.2.le.trans ht.2⟩).symm⟩

/-- On a forward-oriented edge of a rooted simple walk the earlier
walk itself supplies the prefix needed at every exceptional parameter. -/
theorem scale_drop_on_rooted_walk_edge {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j))
    {root : E.Vertex} (hr : root.val ∈ medialAxis P) (hs : (E.source j).val ∈ P)
    (prefixWalk : E.graph.Walk root (E.source j)) (hpw : prefixWalk.IsPath)
    (hnew : E.target j ∉ prefixWalk.support) {a b : ℝ} (hab : a < b)
    (ha : E.left j ≤ a) (hb : b ≤ E.right j)
    (p : ℝ → ↥(medialAxis P \ {root.val})) {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc a b))
    (hparam : ∀ t ∈ Icc a b, (p t).val = E.curve j t) (q : Plane) :
    rootFarArcScale hp hr hproper q (p a) - rootFarArcScale hp hr hproper q (p b) ≤
      (3 + 2 * Real.pi) * K * (b-a) := by
  apply scale_drop_on_edge_after_connected_prefix hp hproper hr hmed j hquad
    (E.isPathConnected_walkImage prefixWalk).isConnected.isPreconnected
    (medialAxisTree_path_image_subset hmed hleaf hr.1 hs hpw)
    (E.vertex_mem_walkImage prefixWalk.start_mem_support)
    (E.vertex_mem_walkImage prefixWalk.end_mem_support) hab ha hb _ p hK hparam q
  intro t ht
  rcases lt_or_eq_of_le (ht.2.trans hb) with h | rfl
  · have hi : E.curve j t ∈ E.openArc j := mem_image_of_mem _ ⟨ha.trans_lt ht.1, h⟩
    rintro (⟨z, _, hz⟩ | hArc)
    · exact disjoint_left.mp (E.interior_disjoint_vertices j) hi (hz ▸ z.property)
    obtain ⟨k, hk⟩ := mem_iUnion.mp hArc
    have hne : j ≠ k.val := by
      intro he
      have hmem := k.property
      rw [← he] at hmem
      exact hnew (prefixWalk.snd_mem_support_of_mem_edges hmem)
    exact disjoint_left.mp (E.openArc_disjoint_closedArc hne) hi hk
  · exact vertex_notMem_walkImage_of_notMem_support hnew

private theorem reverse_open_image (f : ℝ → Plane) (a b : ℝ) :
    (fun t => f (-t)) '' Ioo (-b) (-a) = f '' Ioo a b := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩, by simp⟩

private theorem reverse_closed_image (f : ℝ → Plane) (a b : ℝ) :
    (fun t => f (-t)) '' Icc (-b) (-a) = f '' Icc a b := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩, by simp⟩

private def reversedParameters {S : Set Plane} (E : EmbeddedArcGraph S) : EmbeddedArcGraph S where
  vertices := E.vertices
  Edge := E.Edge
  finite_edge := E.finite_edge
  curve := fun j t => E.curve j (-t)
  left := fun j => -E.right j
  right := fun j => -E.left j
  continuous_curve := fun j => (E.continuous_curve j).comp continuous_neg
  injective_curve := fun j => (E.injective_curve j).comp neg_injective
  left_lt_right := fun j => neg_lt_neg (E.left_lt_right j)
  left_mem := fun j => by simpa using E.right_mem j
  right_mem := fun j => by simpa using E.left_mem j
  interior_disjoint_vertices := fun j => by rw [reverse_open_image]; exact E.interior_disjoint_vertices j
  interior_pairwise_disjoint := fun i j hij => by
    dsimp only
    rw [reverse_open_image, reverse_open_image]
    exact E.interior_pairwise_disjoint hij
  cover := by simpa only [reverse_closed_image] using E.cover

/-- The scale estimate in decreasing edge parameter, starting at the
target side of the embedded edge. -/
theorem scale_drop_on_reversed_rooted_walk_edge {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j))
    {root : E.Vertex} (hr : root.val ∈ medialAxis P) (hs : (E.target j).val ∈ P)
    (prefixWalk : E.graph.Walk root (E.target j)) (hpw : prefixWalk.IsPath)
    (hnew : E.source j ∉ prefixWalk.support) {a b : ℝ} (hab : a < b)
    (ha : E.left j ≤ a) (hb : b ≤ E.right j)
    (p : ℝ → ↥(medialAxis P \ {root.val})) {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc a b))
    (hparam : ∀ t ∈ Icc a b, (p t).val = E.curve j t) (q : Plane) :
    rootFarArcScale hp hr hproper q (p b) - rootFarArcScale hp hr hproper q (p a) ≤
      (3 + 2 * Real.pi) * K * (b-a) := by
  let F := reversedParameters E
  have hm : medialAxis P = ((F.vertices : Set Plane) ∩ P) ∪ ⋃ i, F.openArc i := by
    simpa only [F, EmbeddedArcGraph.openArc, reversedParameters, reverse_open_image] using hmed
  have hquad' : HasQuadraticParam (F.curve j) := by
    obtain ⟨c, u, v, h⟩ := hquad
    exact ⟨c, -u, v, fun t => by simpa [F, reversedParameters, neg_smul, smul_neg] using h (-t)⟩
  have hmap : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) :=
    fun t ht => ⟨by change a ≤ -t; linarith [ht.2], by change -t ≤ b; linarith [ht.1]⟩
  have hK' : LipschitzOnWith K (fun t => p (-t)) (Icc (-b) (-a)) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa only [dist_neg_neg] using hK.dist_le_mul _ (hmap hx) _ (hmap hy)
  have hbound := scale_drop_on_edge_after_connected_prefix hp hproper hr hm j hquad'
    (E.isPathConnected_walkImage prefixWalk).isConnected.isPreconnected
    (medialAxisTree_path_image_subset hmed hleaf hr.1 hs hpw)
    (E.vertex_mem_walkImage prefixWalk.start_mem_support)
  have hsrc : (F.source j).val ∈ E.walkImage prefixWalk := by
    simpa [F, reversedParameters, EmbeddedArcGraph.source, EmbeddedArcGraph.target] using
      E.vertex_mem_walkImage prefixWalk.end_mem_support
  have h := hbound hsrc (neg_lt_neg hab) (neg_le_neg hb) (neg_le_neg ha)
  have havoid : ∀ t ∈ Ioc (-b) (-a), F.curve j t ∉ E.walkImage prefixWalk := by
    intro t ht
    have hlo : E.left j ≤ -t := by linarith [ht.2]
    have hhi : -t < E.right j := by linarith [ht.1]
    change E.curve j (-t) ∉ _
    rcases eq_or_lt_of_le hlo with he | he
    · rw [← he]
      exact vertex_notMem_walkImage_of_notMem_support hnew
    · have ho : E.curve j (-t) ∈ E.openArc j := mem_image_of_mem _ ⟨he,hhi⟩
      rintro (⟨z, _, hz⟩ | hArc)
      · exact disjoint_left.mp (E.interior_disjoint_vertices j) ho (hz ▸ z.property)
      obtain ⟨k, hk⟩ := mem_iUnion.mp hArc
      have hne : j ≠ k.val := by
        intro heq
        have hmem := k.property
        rw [← heq] at hmem
        exact hnew (prefixWalk.fst_mem_support_of_mem_edges hmem)
      exact disjoint_left.mp (E.openArc_disjoint_closedArc hne) ho hk
  simpa only [neg_neg, neg_sub_neg] using h havoid _ hK' (fun t ht => hparam _ (hmap ht)) q

/-- Every bounded quadratic parameter interval has a speed bound from
its two vector coefficients. -/
theorem HasQuadraticParam.exists_lipschitzOnWith_Icc {f : ℝ → Plane}
    (hf : HasQuadraticParam f) (a b : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b) := by
  obtain ⟨c, u, v, h⟩ := hf
  let M := max |a| |b|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  let K : ℝ≥0 := ⟨‖u‖ + 2*M*‖v‖, by positivity⟩
  refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx y hy
  have habs {t : ℝ} (ht : t ∈ Icc a b) : |t| ≤ M := abs_le.mpr
    ⟨by linarith [ht.1, neg_le_abs a, (le_max_left |a| |b| : |a| ≤ M)],
      ht.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  have hsum : |x+y| ≤ 2*M := (abs_add_le ..).trans (by linarith [habs hx, habs hy])
  have hfac : f x - f y = (x-y) • (u + (x+y) • v) := by
    rw [h x, h y, smul_add, smul_smul, show (x-y)*(x+y) = x^2-y^2 by ring, sub_smul, sub_smul]
    abel
  rw [dist_eq_norm, hfac, norm_smul, Real.norm_eq_abs, Real.dist_eq, mul_comm (K:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_add_le ..).trans
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum (norm_nonneg v))

/-- For a traversed edge segment disjoint from the root, construct its
lift to the punctured axis and a speed bound in either orientation. -/
theorem exists_scale_bound_on_oriented_walk_edge {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (j : E.Edge) (hquad : HasQuadraticParam (E.curve j))
    {root u v : E.Vertex} (hr : root.val ∈ medialAxis P) (hu : u.val ∈ P)
    (pfx : E.graph.Walk root u) (hw : pfx.IsPath) (hnew : v ∉ pfx.support)
    {a b : ℝ} (hab : a < b) (ha : E.left j ≤ a) (hb : b ≤ E.right j)
    {start stop : ℝ}
    (hor : (E.source j = u ∧ E.target j = v ∧ start = a ∧ stop = b) ∨
      (E.target j = u ∧ E.source j = v ∧ start = b ∧ stop = a))
    (haxis : ∀ t ∈ Icc a b, E.curve j t ∈ medialAxis P \ {root.val}) :
    ∃ (K : ℝ≥0) (p : ℝ → ↥(medialAxis P \ {root.val})),
      LipschitzOnWith K p (Icc a b) ∧ (∀ t ∈ Icc a b, (p t).val = E.curve j t) ∧
      ∀ q : Plane, rootFarArcScale hp hr hproper q (p start) -
        rootFarArcScale hp hr hproper q (p stop) ≤ (3 + 2 * Real.pi) * K * (b-a) := by
  classical
  let p (t : ℝ) : ↥(medialAxis P \ {root.val}) :=
    if h : t ∈ Icc a b then ⟨_, haxis t h⟩ else ⟨_, haxis a ⟨le_rfl, hab.le⟩⟩
  have he (t : ℝ) (ht : t ∈ Icc a b) : (p t).val = E.curve j t := by simp only [p, dif_pos ht]
  obtain ⟨K, hK⟩ := hquad.exists_lipschitzOnWith_Icc a b
  have hK' : LipschitzOnWith K p (Icc a b) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    change dist (p x).val (p y).val ≤ _
    rw [he x hx, he y hy]
    exact hK.dist_le_mul _ hx _ hy
  refine ⟨K, p, hK', he, fun q => ?_⟩
  rcases hor with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact scale_drop_on_rooted_walk_edge hp hproper hmed hleaf j hquad hr hu pfx hw hnew hab ha hb p hK' he q
  · exact scale_drop_on_reversed_rooted_walk_edge hp hproper hmed hleaf j hquad hr hu pfx hw hnew hab ha hb p hK' he q

/-- The edge bounds telescope on matching pieces of a rooted traversal.
Each piece can use its native parameter in either direction. -/
theorem scale_drop_on_mixed_edge_traversal {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {root : E.Vertex} (hr : root.val ∈ medialAxis P) (n : ℕ)
    (x : ℕ → ↥(medialAxis P \ {root.val})) (a b : ℕ → ℝ) (K : ℕ → ℝ≥0)
    (hpieces : ∀ i < n, ∃ (j : E.Edge) (u v : E.Vertex) (w : E.graph.Walk root u)
      (p : ℝ → ↥(medialAxis P \ {root.val})), HasQuadraticParam (E.curve j) ∧
      u.val ∈ P ∧ w.IsPath ∧ v ∉ w.support ∧ a i < b i ∧ E.left j ≤ a i ∧ b i ≤ E.right j ∧
      LipschitzOnWith (K i) p (Icc (a i) (b i)) ∧
      (∀ t ∈ Icc (a i) (b i), (p t).val = E.curve j t) ∧
      ((E.source j = u ∧ E.target j = v ∧ x i = p (a i) ∧ x (i+1) = p (b i)) ∨
       (E.target j = u ∧ E.source j = v ∧ x i = p (b i) ∧ x (i+1) = p (a i)))) (q : Plane) :
    rootFarArcScale hp hr hproper q (x 0) - rootFarArcScale hp hr hproper q (x n) ≤
      (3 + 2 * Real.pi) * ∑ i ∈ Finset.range n, (K i : ℝ) * (b i - a i) := by
  let R i := rootFarArcScale hp hr hproper q (x i)
  have step (i : ℕ) (hi : i < n) : R i - R (i+1) ≤ (3+2*Real.pi) * K i * (b i - a i) := by
    obtain ⟨j,u,v,w,p,hquad,hu,hw,hnew,hab,ha,hb,hK,hparam,hor⟩ := hpieces i hi
    unfold R
    rcases hor with ⟨rfl,rfl,hstart,hend⟩ | ⟨rfl,rfl,hstart,hend⟩
    · rw [hstart,hend]
      exact scale_drop_on_rooted_walk_edge hp hproper hmed hleaf j hquad hr hu w hw hnew hab ha hb p hK hparam q
    · rw [hstart,hend]
      exact scale_drop_on_reversed_rooted_walk_edge hp hproper hmed hleaf j hquad hr hu w hw hnew hab ha hb p hK hparam q
  have H (k : ℕ) (hk : k ≤ n) : R 0 - R k ≤
      (3 + 2 * Real.pi) * ∑ i ∈ Finset.range k, (K i : ℝ) * (b i - a i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ← mul_assoc]
      linarith only [ih (Nat.le_of_succ_le hk), step k (Nat.lt_of_succ_le hk)]
  exact H n le_rfl

/-- On a pole-avoiding part of the punctured axis a departing angle can
only jump downward. -/
theorem lowerSemicontinuous_neg_farArcAngle {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {root})) {q : ℂ}
    (hq : q ≠ Complex.orthonormalBasisOneI.repr.symm root)
    (hsafe : ∀ t : T, q ∉ Complex.orthonormalBasisOneI.repr.symm '' rootMedialFarArc hp hr hproper t.val) :
    LowerSemicontinuous (fun t : T => -rootFarArcSineMax hp hr hproper q t.val) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  convert isClosed_superlevel_rootFarArcSineMax hp hr hproper hq T hsafe (-c) using 1
  ext t
  change -rootFarArcSineMax hp hr hproper q t.val ≤ c ↔ -c ≤ rootFarArcSineMax hp hr hproper q t.val
  constructor <;> intro h <;> linarith

/-- The one-sided angular limit holds at a cut in a quadratic traversal
when the incoming points remain on the root side. -/
theorem tendsto_angle_from_left_on_quadratic_edge {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) {f : ℝ → Plane} (hf : HasQuadraticParam f)
    (hi : Function.Injective f) {a t : ℝ} (hc : ContinuousWithinAt p (Ioo a t) t)
    (he : (p t).val.val = f t) (hparam : ∀ s ∈ Ioo a t, (p s).val.val = f s)
    (hroot : ∀ᶠ s in 𝓝[Ioo a t] t,
      (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    {q : ℂ} (hq : q ≠ Complex.orthonormalBasisOneI.repr.symm root)
    (hsafe : ∀ t : T, q ∉ Complex.orthonormalBasisOneI.repr.symm '' rootMedialFarArc hp hr hproper t.val) :
    Tendsto (fun s => rootFarArcSineMax hp hr hproper q (p s).val) (𝓝[Ioo a t] t)
      (𝓝 (rootFarArcSineMax hp hr hproper q (p t).val)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra h
  have hb := (not_eventually.mp h).and_eventually (show ∀ᶠ s in 𝓝[Ioo a t] t, s ∈ Ioo a t from self_mem_nhdsWithin)
  obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently hb
  obtain ⟨v, hv, D, k, hD, hdir⟩ := hf.exists_directed_approach hi (hs.mono_right nhdsWithin_le_nhds)
    (Or.inr (Eventually.of_forall fun i => (hbad i).2.2))
  have hd : ∀ᶠ i in atTop, 0 < k i ∧ (p (s i)).val.val - (p t).val.val = k i • D i := by
    filter_upwards [hdir] with i hi'
    rwa [he, hparam _ (hbad i).2]
  have hlim := tendsto_rootFarArcSineMax_of_directed_sequence hp hr hproper T hv
    (hc.tendsto.comp hs) hD hd (hs hroot) hq hsafe
  obtain ⟨i, hclose⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  exact (hbad i).1 hclose

/-- The actual angle rise across a quadratic medial edge is bounded even
at exceptional contact parameters. A fixed positive scale floor is needed
only in the open interval. -/
theorem angle_rise_across_quadratic_edge {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    {f : ℝ → Plane} (hf : HasQuadraticParam f) (hi : Function.Injective f) (hc : Continuous f)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) {a b : ℝ} (hab : a < b)
    {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc a b))
    (hparam : ∀ t ∈ Icc a b, (p t).val.val = f t)
    (hroot : ∀ t ∈ Ioc a b, ∀ᶠ s in 𝓝[Ioo a t] t,
      (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    (q : Plane) (hq : q ≠ root)
    (hsafe : ∀ x : T, q ∉ rootMedialFarArc hp hr hproper x.val)
    {δ : ℝ} (hδ : 0 < δ) (hscale : ∀ t ∈ Ioo a b, δ ≤ rootFarArcScale hp hr hproper q (p t).val) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M t := rootFarArcSineMax hp hr hproper (e q) (p t).val
    M b - M a ≤ (64 * (3 + 2 * Real.pi) * K / δ) * (b-a) := by
  intro e M
  have heq := e.injective.ne hq
  have hsaf (x : T) : e q ∉ e '' rootMedialFarArc hp hr hproper x.val := by
    rintro ⟨w, hw, he⟩
    exact hsafe x (e.injective he ▸ hw)
  obtain ⟨m, v, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  obtain ⟨cuts, H⟩ := hf.exists_two_contact_edge_cells hp.1 hproper hF hi hc
  have drop : (-M a) - (-M b) ≤ (64 * (3 + 2 * Real.pi) * K / δ) * (b-a) := by
    apply drop_le_across_finite_cuts (g := fun t => -M t) cuts hab
    intro u v' hu hv huv _ hfree
    have hsub : Ioo u v' ⊆ Icc a b := fun x hx => ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩
    apply drop_le_on_edge_of_arrival huv
    · intro c h
      exact ((hK.continuousOn u ⟨hu, huv.le.trans hv⟩).mono hsub).tendsto
        ((lowerSemicontinuous_neg_farArcAngle hp hr hproper T heq hsaf) (p u) c h)
    · apply Filter.Tendsto.neg
      exact tendsto_angle_from_left_on_quadratic_edge hp hr hproper T p hf hi
        ((hK.continuousOn v' ⟨hu.trans huv.le,hv⟩).mono hsub)
        (hparam _ ⟨hu.trans huv.le,hv⟩) (fun t ht => hparam t (hsub ht))
        (nhdsWithin_mono _ (Ioo_subset_Ioo hu le_rfl) (hroot v' ⟨hu.trans_lt huv,hv⟩)) heq hsaf
    · intro s hs t ht
      classical
      let left := cuts.filter (fun r => r ≤ u)
      have hI {z : ℝ} (hz : z ∈ Ioo u v') : z ∈ signInterval cuts left := by
        apply mem_iInter.mpr
        intro r
        by_cases h : r.val ≤ u
        · simp only [left, Finset.mem_filter, r.property, h, and_self, if_true, mem_Ioi]
          exact h.trans_lt hz.1
        · have hvr : v' ≤ r.val := le_of_not_gt (fun h' => hfree r.val ⟨lt_of_not_ge h,h'⟩ r.property)
          simp only [left, Finset.mem_filter, r.property, h, and_false, if_false, mem_Iio]
          exact hz.2.trans_le hvr
      have hm {z : ℝ} (hz : z ∈ Ioo u v') : f z ∈ medialAxis P :=
        hparam z (hsub hz) ▸ (p z).val.property.1
      obtain ⟨i,j,hpair⟩ := H left s (hI hs) (hm hs)
      let S : Set ↥(medialAxis P \ {root}) := {x | ∃ z ∈ Ioo u v', (p z).val = x}
      let c (x : S) := x.val.val
      let label (l : Fin m) (x : S) := closestOnEdge (c x) (v l.castSucc) (v l.succ)
      have hC : LipschitzWith 1 c := lipschitzWith_iff_dist_le_mul.mpr
        (fun x y => by change dist x y ≤ (1:ℝ)*dist x y; simp)
      have hL (l : Fin m) : LipschitzWith 1 (label l) := by
        simpa only [label,one_mul,Function.comp_def] using (lipschitzWith_closestOnEdge (v l.castSucc) (v l.succ)).comp hC
      have hlabels (x : S) : medialContacts P (c x) = {label i x, label j x} ∧ label i x ≠ label j x := by
        obtain ⟨z,hz,hz'⟩ := x.property
        have h := (hparam z (hsub hz)).symm.trans (congrArg Subtype.val hz')
        simpa only [label,c,h] using hpair z (hI hz) (hm hz).1
      have hinside (z : Icc s t) : z.val ∈ Ioo u v' := ⟨hs.1.trans_le z.property.1,z.property.2.trans_lt ht.2⟩
      let γ (z : Icc s t) : S := ⟨(p z.val).val,z.val,hinside z,rfl⟩
      have hγ : LipschitzWith K γ := lipschitzWith_iff_dist_le_mul.mpr
        (fun x y => hK.dist_le_mul _ (hsub (hinside x)) _ (hsub (hinside y)))
      have h := traversal_angle_gap_at_start_scale hp hr hproper S (hL i) (hL j)
        (fun x => (hlabels x).1) (fun x => (hlabels x).2.symm) ht.1.le hγ (e q) heq (hsaf (p s))
      change |M s - M t| * min (clearance P (p s).val.val)
        (infDist (e q) (e '' rootMedialFarArc hp hr hproper (p s).val)) ≤ _ at h
      rw [infDist_image e.isometry] at h
      have h' := mul_le_mul_of_nonneg_left (hscale s ⟨hu.trans_lt hs.1,hs.2.trans_le hv⟩) (abs_nonneg (M s-M t))
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
      exact (mul_le_mul_of_nonneg_right (by linarith only [neg_le_abs (M s-M t)]) hδ.le).trans (h'.trans h)
  linarith only [drop]

/-- On a root-oriented quadratic traversal the first angle crossing has
a quantitative length cost. Compactness supplies a positive scale floor
for the same pole and the same traversal, simultaneously for all thresholds. -/
theorem exists_first_angle_crossing_on_quadratic_edge {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    {f : ℝ → Plane} (hf : HasQuadraticParam f) (hi : Function.Injective f) (hc : Continuous f)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) {a b : ℝ} (hab : a ≤ b)
    {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc a b))
    (hparam : ∀ t ∈ Icc a b, (p t).val.val = f t)
    (hroot : ∀ t ∈ Ioc a b, ∀ᶠ s in 𝓝[Ioo a t] t,
      (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    (q : Plane) (hq : q ≠ root)
    (hsafe : ∀ x : T, q ∉ rootMedialFarArc hp hr hproper x.val) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M t := rootFarArcSineMax hp hr hproper (e q) (p t).val
    ∃ δ > 0, (∀ s ∈ Icc a b, δ ≤ rootFarArcScale hp hr hproper q (p s).val) ∧
      ∀ κ : ℝ, M a < κ → κ ≤ M b → ∃ t ∈ Ioc a b, M t = κ ∧
        (∀ s ∈ Ico a t, M s < κ) ∧ IsGreatest (M '' Icc a t) κ ∧
        (κ - M a) * δ ≤ 64 * (3 + 2 * Real.pi) * K * (t-a) := by
  intro e M
  let c (t : ℝ) := (p t).val
  have hcomp : IsCompact (c '' Icc a b) := isCompact_Icc.image_of_continuousOn
    (continuous_subtype_val.comp_continuousOn hK.continuousOn)
  obtain ⟨δ, hδ, hfloor⟩ := exists_uniform_rootFarArcScale_on_compact hp hr hproper q hcomp
    (by rintro _ ⟨r,_,rfl⟩; exact hsafe (p r))
  have hF (t : ℝ) (ht : t ∈ Icc a b) := hfloor (c t) (mem_image_of_mem c ht)
  refine ⟨δ,hδ,hF,fun κ ha hb => ?_⟩
  have hsaf (x : T) : e q ∉ e '' rootMedialFarArc hp hr hproper x.val := by
    rintro ⟨w,hw,he⟩
    exact hsafe x (e.injective he ▸ hw)
  have hcl : IsClosed (Icc a b ∩ {t | κ ≤ M t}) := hK.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_superlevel_rootFarArcSineMax hp hr hproper (e.injective.ne hq) T hsaf κ)
  have hleft (t : ℝ) (ht : t ∈ Ioc a b) : Tendsto M (𝓝[Ioo a t] t) (𝓝 (M t)) := by
    have hsub : Ioo a t ⊆ Icc a b := fun s hs => ⟨hs.1.le,hs.2.le.trans ht.2⟩
    exact tendsto_angle_from_left_on_quadratic_edge hp hr hproper T p hf hi
      ((hK.continuousOn t ⟨ht.1.le,ht.2⟩).mono hsub) (hparam t ⟨ht.1.le,ht.2⟩)
      (fun s hs => hparam s (hsub hs)) (hroot t ht) (e.injective.ne hq) hsaf
  obtain ⟨t, ht, he, hbefore, hmax⟩ := exists_first_angle_threshold_of_left_tendsto hab ha hb hcl hleft
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have h := angle_rise_across_quadratic_edge hp hr hproper hf hi hc T p ht.1 (hK.mono hsub)
    (fun s hs => hparam s (hsub hs)) (fun s hs => hroot s ⟨hs.1,hs.2.trans ht.2⟩)
    q hq hsafe hδ (fun s hs => hF s (hsub ⟨hs.1.le,hs.2.le⟩))
  change M t - M a ≤ _ at h
  rw [he,div_mul_eq_mul_div,le_div_iff₀ hδ] at h
  exact ⟨t,ht,he,hbefore,hmax,h⟩

/-- First angular stop of a finite piecewise-quadratic traversal, with
one common pole and scale floor. Each piece is parametrized in traversal
order, so the native edge parameter can run forward or backward. -/
theorem first_angle_crossing_on_piecewise_quadratic_traversal {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ) (hv : Monotone v)
    {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc (v 0) (v n)))
    (hpieces : ∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
      Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
      ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
        (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    (q : Plane) (hq : q ≠ root) (hsafe : ∀ x : T, q ∉ rootMedialFarArc hp hr hproper x.val) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M t := rootFarArcSineMax hp hr hproper (e q) (p t).val
    ∃ δ > 0, (∀ s ∈ Icc (v 0) (v n), δ ≤ rootFarArcScale hp hr hproper q (p s).val) ∧
      ∀ κ, M (v 0) < κ → κ ≤ M (v n) →
      ∃ t ∈ Ioc (v 0) (v n), M t = κ ∧ (∀ s ∈ Ico (v 0) t, M s < κ) ∧
        IsGreatest (M '' Icc (v 0) t) κ ∧
        (κ - M (v 0)) * δ ≤ 64 * (3 + 2 * Real.pi) * K * (t - v 0) := by
  intro e M
  let c (t : ℝ) := (p t).val
  have hcomp : IsCompact (c '' Icc (v 0) (v n)) := isCompact_Icc.image_of_continuousOn
    (continuous_subtype_val.comp_continuousOn hK.continuousOn)
  obtain ⟨δ, hδ, hfloor⟩ := exists_uniform_rootFarArcScale_on_compact hp hr hproper q hcomp
    (by rintro _ ⟨r,_,rfl⟩; exact hsafe (p r))
  have hF (t : ℝ) (ht : t ∈ Icc (v 0) (v n)) := hfloor (c t) (mem_image_of_mem c ht)
  refine ⟨δ,hδ,hF,fun κ ha hb => ?_⟩
  have hsaf (x : T) : e q ∉ e '' rootMedialFarArc hp hr hproper x.val := by
    rintro ⟨w,hw,he⟩
    exact hsafe x (e.injective he ▸ hw)
  have hsub (i : ℕ) (hi : i < n) : Icc (v i) (v (i+1)) ⊆ Icc (v 0) (v n) :=
    Icc_subset_Icc (hv (Nat.zero_le i)) (hv (Nat.succ_le_of_lt hi))
  let L := 64 * (3 + 2 * Real.pi) * (K:ℝ) / δ
  have hcl (i : ℕ) (hi : i < n) : IsClosed (Icc (v i) (v (i+1)) ∩ {t | κ ≤ M t}) :=
    (hK.mono (hsub i hi)).continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_superlevel_rootFarArcSineMax hp hr hproper (e.injective.ne hq) T hsaf κ)
  have hleft (i : ℕ) (hi : i < n) (t : ℝ) (ht : t ∈ Ioc (v i) (v (i+1))) :
      Tendsto M (𝓝[Ioo (v i) t] t) (𝓝 (M t)) := by
    obtain ⟨f,hf,hinj,_,he,hdir⟩ := hpieces i hi
    have hst : Ioo (v i) t ⊆ Icc (v i) (v (i+1)) := fun x hx => ⟨hx.1.le,hx.2.le.trans ht.2⟩
    exact tendsto_angle_from_left_on_quadratic_edge hp hr hproper T p hf hinj
      (((hK.mono (hsub i hi)).continuousOn t ⟨ht.1.le,ht.2⟩).mono hst)
      (he _ ⟨ht.1.le,ht.2⟩) (fun x hx => he x (hst hx)) (hdir t ht) (e.injective.ne hq) hsaf
  have hstep (i : ℕ) (hi : i < n) (t : ℝ) (ht : t ∈ Icc (v i) (v (i+1))) :
      M t - M (v i) ≤ L * (t-v i) := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp [h]
    obtain ⟨f,hf,hinj,hc,he,hdir⟩ := hpieces i hi
    have hst : Icc (v i) t ⊆ Icc (v i) (v (i+1)) := Icc_subset_Icc le_rfl ht.2
    exact angle_rise_across_quadratic_edge hp hr hproper hf hinj hc T p h (hK.mono (hst.trans (hsub i hi)))
      (fun x hx => he x (hst hx)) (fun x hx => hdir x ⟨hx.1,hx.2.trans ht.2⟩)
      q hq hsafe hδ (fun x hx => hF x (hsub i hi (hst ⟨hx.1.le,hx.2.le⟩)))
  obtain ⟨t,ht,he,hbefore,hm,hcost⟩ :=
    exists_first_angle_threshold_on_finite_traversal v n hv ha hb hcl hleft hstep
  change _ ≤ (_ / δ) * _ at hcost
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ] at hcost
  exact ⟨t,ht,he,hbefore,hm,hcost⟩

end

end Mo510489
