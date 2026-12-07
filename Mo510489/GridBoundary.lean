import Mo510489.GridHomeomorph
import Mo510489.GridQuadrants
import Mo510489.OuterEnclosure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max

/-!
# Finite line segments in a grid frontier

An invariant closed boundary contains an entire open grid edge as soon
as it contains a point of that edge. Closedness then includes its endpoints.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 hiding IsSimplyConnected

noncomputable section

private theorem exists_grid_gap (L : Finset ℝ) {t : ℝ} (ht : t ∉ L)
    (hlo : ∃ l ∈ L, l ≤ t) (hhi : ∃ r ∈ L, t ≤ r) :
    ∃ l ∈ L, ∃ r ∈ L, t ∈ Ioo l r ∧ ∀ x ∈ L, x ∉ Ioo l r := by
  classical
  let B := L.filter (fun x => x < t)
  let A := L.filter (fun x => t < x)
  obtain ⟨x, hx, hxt⟩ := hlo
  obtain ⟨y, hy, hty⟩ := hhi
  have hB : B.Nonempty := ⟨x, Finset.mem_filter.mpr
    ⟨hx, lt_of_le_of_ne hxt (fun h => ht (h ▸ hx))⟩⟩
  have hA : A.Nonempty := ⟨y, Finset.mem_filter.mpr
    ⟨hy, lt_of_le_of_ne hty (fun h => ht (h.symm ▸ hy))⟩⟩
  let l := B.max' hB
  let r := A.min' hA
  obtain ⟨hl, hlt⟩ := Finset.mem_filter.mp (B.max'_mem hB)
  obtain ⟨hr, htr⟩ := Finset.mem_filter.mp (A.min'_mem hA)
  refine ⟨l, hl, r, hr, ⟨hlt, htr⟩, fun z hz hzr => ?_⟩
  rcases lt_trichotomy z t with h | rfl | h
  · exact (not_lt_of_ge (B.le_max' z (Finset.mem_filter.mpr ⟨hz, h⟩))) hzr.1
  · exact ht hz
  · exact (not_lt_of_ge (A.min'_le z (Finset.mem_filter.mpr ⟨hz, h⟩))) hzr.2

/-- Move a point along one coordinate axis. -/
def replaceCoordinate (p : Plane) (i : Fin 2) (t : ℝ) : Plane :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp p) i t)

@[simp] theorem replaceCoordinate_same (p : Plane) (i : Fin 2) (t : ℝ) :
    replaceCoordinate p i t i = t := by simp [replaceCoordinate]

@[simp] theorem replaceCoordinate_ne (p : Plane) (i j : Fin 2) (t : ℝ) (h : j ≠ i) :
    replaceCoordinate p i t j = p j := by simp [replaceCoordinate, h]

private theorem lineMap_coordinate (a b : Plane) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap (k := ℝ) a b t i = (1 - t) * a i + t * b i := by
  simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem mem_segment_of_coordinate_between {p : Plane} {i : Fin 2} {l r : ℝ}
    (h : l < r) (hp : p i ∈ Icc l r) :
    p ∈ segment ℝ (replaceCoordinate p i l) (replaceCoordinate p i r) := by
  rw [segment_eq_image_lineMap]
  have hr := sub_pos.mpr h
  refine ⟨(p i - l) / (r - l), ⟨div_nonneg (sub_nonneg.mpr hp.1) hr.le,
    (div_le_iff₀ hr).mpr (by simpa using sub_le_sub_right hp.2 l)⟩, ?_⟩
  ext j
  rw [lineMap_coordinate]
  by_cases hj : j = i
  · subst j
    rw [replaceCoordinate_same, replaceCoordinate_same]
    field_simp [hr.ne']
    ring
  · rw [replaceCoordinate_ne _ _ _ _ hj, replaceCoordinate_ne _ _ _ _ hj]
    ring

private theorem closed_gap_segment_subset {L : Fin 2 → Finset ℝ} {F : Set Plane}
    (hclosed : IsClosed F) (hinv : InvariantUnderGrid L F)
    {p : Plane} (hp : p ∈ F) {i : Fin 2} {l r : ℝ}
    (hpI : p i ∈ Ioo l r) (hgap : ∀ x ∈ L i, x ∉ Ioo l r) :
    segment ℝ (replaceCoordinate p i l) (replaceCoordinate p i r) ⊆ F := by
  rw [← closure_openSegment]
  apply closure_minimal _ hclosed
  rw [openSegment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  apply hinv.move_inside_gap hp i _ hpI _ hgap
  · intro j hj
    rw [lineMap_coordinate, replaceCoordinate_ne _ _ _ _ hj, replaceCoordinate_ne _ _ _ _ hj]
    ring
  · rw [lineMap_coordinate, replaceCoordinate_same, replaceCoordinate_same]
    have hlr := sub_pos.mpr (hpI.1.trans hpI.2)
    exact ⟨by nlinarith only [mul_pos ht.1 hlr],
      by nlinarith only [mul_pos (sub_pos.mpr ht.2) hlr]⟩

/-- Points whose coordinates are both grid levels. -/
def gridVertices (L : Fin 2 → Finset ℝ) : Set Plane :=
  {p | ∀ i, p i ∈ L i}

private theorem gridVertices_finite (L : Fin 2 → Finset ℝ) : (gridVertices L).Finite := by
  let f (p : gridVertices L) (i : Fin 2) : ↥(L i) := ⟨p.val i, p.property i⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg Subtype.val (congrFun h i)
  have : Finite (gridVertices L) := Finite.of_injective f hf
  exact Set.toFinite _

/-- An oriented edge between consecutive levels, with both endpoints on the grid. -/
def IsGridEdge (L : Fin 2 → Finset ℝ) (a b : Plane) : Prop :=
  a ∈ gridVertices L ∧ b ∈ gridVertices L ∧
    ∃ i : Fin 2, a i < b i ∧ (∀ j, j ≠ i → a j = b j) ∧
      ∀ x ∈ L i, x ∉ Ioo (a i) (b i)

/-- A closed invariant subset supported by finitely many grid lines is a
finite union of elementary grid edges, provided its coordinates lie
between grid levels. Grid vertices may be listed as degenerate segments. -/
theorem exists_elementary_segments_of_grid_invariance {L : Fin 2 → Finset ℝ} {F : Set Plane}
    (hclosed : IsClosed F) (hinv : InvariantUnderGrid L F)
    (hsupport : ∀ p ∈ F, ∃ i, p i ∈ L i)
    (hbounds : ∀ p ∈ F, ∀ i, ∃ a ∈ L i, ∃ b ∈ L i, p i ∈ Icc a b) :
    ∃ s : Finset (Plane × Plane),
      (∀ z ∈ s, (z.1 = z.2 ∧ z.1 ∈ gridVertices L) ∨ IsGridEdge L z.1 z.2) ∧
      F = ⋃ z ∈ s, segment ℝ z.1 z.2 := by
  classical
  let good := {z : Plane × Plane | z.1 ∈ gridVertices L ∧ z.2 ∈ gridVertices L ∧
    (z.1 = z.2 ∨ IsGridEdge L z.1 z.2) ∧ segment ℝ z.1 z.2 ⊆ F}
  have hf : good.Finite := ((gridVertices_finite L).prod (gridVertices_finite L)).subset
    (fun _ hz => ⟨hz.1, hz.2.1⟩)
  let s := hf.toFinset
  have hs (z : Plane × Plane) : z ∈ s ↔ z ∈ good := hf.mem_toFinset
  refine ⟨s, fun z hz => ?_, ?_⟩
  · have hz' := (hs z).mp hz
    exact hz'.2.2.1.imp (fun h => ⟨h, hz'.1⟩) id
  apply subset_antisymm
  · intro p hp
    have hgoal (a b : Plane) (ha : a ∈ gridVertices L) (hb : b ∈ gridVertices L)
        (haxis : a = b ∨ IsGridEdge L a b) (hF : segment ℝ a b ⊆ F)
        (hpseg : p ∈ segment ℝ a b) : p ∈ ⋃ z ∈ s, segment ℝ z.1 z.2 :=
      mem_iUnion.mpr ⟨(a, b), mem_iUnion.mpr ⟨(hs _).mpr ⟨ha, hb, haxis, hF⟩, hpseg⟩⟩
    by_cases hvertex : p ∈ gridVertices L
    · exact hgoal p p hvertex hvertex (Or.inl rfl) (by simpa [segment_same] using hp)
        (left_mem_segment ℝ _ _)
    · change ¬ ∀ i, p i ∈ L i at hvertex
      obtain ⟨i, hi⟩ := not_forall.mp hvertex
      obtain ⟨j, hj⟩ := hsupport p hp
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      obtain ⟨a, ha, b, hb, hab⟩ := hbounds p hp i
      obtain ⟨l, hl, r, hr, hpI, hgap⟩ := exists_grid_gap (L i) hi ⟨a, ha, hab.1⟩ ⟨b, hb, hab.2⟩
      have hreplace (t : ℝ) (ht : t ∈ L i) : replaceCoordinate p i t ∈ gridVertices L := by
        intro k
        by_cases hk : k = i
        · subst k
          simpa using ht
        · have he : k = j := by
            fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
          subst k
          simpa [replaceCoordinate_ne _ _ _ _ hji] using hj
      have haxis : IsGridEdge L (replaceCoordinate p i l) (replaceCoordinate p i r) := by
        refine ⟨hreplace _ hl, hreplace _ hr, i, ?_, ?_, ?_⟩
        · simpa only [replaceCoordinate_same] using hpI.1.trans hpI.2
        · intro k hk
          simp [replaceCoordinate_ne _ _ _ _ hk]
        · simpa only [replaceCoordinate_same] using hgap
      exact hgoal _ _ (hreplace _ hl) (hreplace _ hr) (Or.inr haxis)
        (closed_gap_segment_subset hclosed hinv hp hpI hgap)
        (mem_segment_of_coordinate_between (hpI.1.trans hpI.2) (mem_Icc_of_Ioo hpI))
  · intro p hp
    obtain ⟨z, hz⟩ := mem_iUnion.mp hp
    obtain ⟨hzs, hzp⟩ := mem_iUnion.mp hz
    exact ((hs z).mp hzs).2.2.2 hzp

private theorem opposite_axis_ne (i : Fin 2) : 1 - i ≠ i := by
  fin_cases i <;> decide

theorem IsGridEdge.axis_aligned {L : Fin 2 → Finset ℝ} {a b : Plane} (h : IsGridEdge L a b) :
    ∃ i, a i = b i := by
  obtain ⟨_, _, i, _, he, _⟩ := h
  exact ⟨1 - i, he _ (opposite_axis_ne i)⟩

theorem segment_coordinate {a b q : Plane} {i : Fin 2}
    (hab : a i < b i) (he : ∀ j, j ≠ i → a j = b j) (hq : q ∈ segment ℝ a b) :
    q i ∈ Icc (a i) (b i) ∧ ∀ j, j ≠ i → q j = a j := by
  rw [segment_eq_image_lineMap] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  constructor
  · rw [lineMap_coordinate]
    have hd := sub_pos.mpr hab
    exact ⟨by nlinarith only [mul_nonneg ht.1 hd.le],
      by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hd.le]⟩
  · intro j hj
    rw [lineMap_coordinate, ← he j hj]
    ring

private theorem openSegment_coordinate {a b q : Plane} {i : Fin 2} (hab : a i < b i)
    (hq : q ∈ openSegment ℝ a b) : q i ∈ Ioo (a i) (b i) := by
  rw [openSegment_eq_image_lineMap] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  rw [lineMap_coordinate]
  have hd := sub_pos.mpr hab
  exact ⟨by nlinarith only [mul_pos ht.1 hd],
    by nlinarith only [mul_pos (sub_pos.mpr ht.2) hd]⟩

/-- If a point of the edge lies between a grid vertex and the next level in
one coordinate, the edge is incident to that vertex. -/
theorem IsGridEdge.endpoint_of_nearby_point {L : Fin 2 → Finset ℝ} {a b p q : Plane}
    (hab : IsGridEdge L a b) {i : Fin 2} (hp : p ∈ gridVertices L)
    (hq : q ∈ segment ℝ a b) (hqi : q i ∉ L i)
    (hsame : ∀ j, j ≠ i → q j = p j)
    (hnear : ∀ u ∈ L i, u ∈ uIcc (p i) (q i) → u = p i) :
    p = a ∨ p = b := by
  obtain ⟨ha, hb, j, hj, hjother, hgap⟩ := hab
  have hqj := segment_coordinate hj hjother hq
  have hji : j = i := by
    by_contra h
    exact hqi (hqj.2 i (Ne.symm h) ▸ ha i)
  subst j
  have hleft : a i < q i := lt_of_le_of_ne hqj.1.1 (fun h => hqi (h ▸ ha i))
  have hright : q i < b i := lt_of_le_of_ne hqj.1.2 (fun h => hqi (h.symm ▸ hb i))
  have hcoord : p i = a i ∨ p i = b i := by
    by_cases h : p i ≤ q i
    · have hpa : p i ≤ a i := le_of_not_gt
        (fun hlt => hgap _ (hp i) ⟨hlt, h.trans_lt hright⟩)
      exact Or.inl ((hnear _ (ha i) (by rw [uIcc_of_le h]; exact ⟨hpa, hleft.le⟩)).symm)
    · have h' := (lt_of_not_ge h).le
      have hbp : b i ≤ p i := le_of_not_gt
        (fun hlt => hgap _ (hp i) ⟨hleft.trans_le h', hlt⟩)
      exact Or.inr ((hnear _ (hb i) (by rw [uIcc_of_ge h']; exact ⟨hright.le, hbp⟩)).symm)
  rcases hcoord with hap | hbp
  · left
    ext k
    by_cases hk : k = i
    · exact hk.symm ▸ hap
    · exact (hsame k hk).symm.trans (hqj.2 k hk)
  · right
    ext k
    by_cases hk : k = i
    · exact hk.symm ▸ hbp
    · exact (hsame k hk).symm.trans ((hqj.2 k hk).trans (hjother k hk))

/-- An elementary grid edge's open interior is disjoint from every other
elementary edge, including that other edge's endpoints. -/
theorem IsGridEdge.disjoint_openSegment {L : Fin 2 → Finset ℝ} {a b c d : Plane}
    (hab : IsGridEdge L a b) (hcd : IsGridEdge L c d) (hne : (a, b) ≠ (c, d)) :
    Disjoint (openSegment ℝ a b) (segment ℝ c d) := by
  apply Set.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨ha, hb, i, hi, hsame, hgap⟩ := hab
  obtain ⟨hc, hd, j, hj, hsame', hgap'⟩ := hcd
  have haqb := openSegment_coordinate hi hq
  have haq := (segment_coordinate hi hsame (openSegment_subset_segment ℝ a b hq)).2
  have hcqd := segment_coordinate hj hsame' hq'
  by_cases hij : i = j
  · subst j
    have hca : c i ≤ a i := by
      by_contra! h
      exact hgap _ (hc i) ⟨h, hcqd.1.1.trans_lt haqb.2⟩
    have hbd : b i ≤ d i := by
      by_contra! h
      exact hgap _ (hd i) ⟨haqb.1.trans_le hcqd.1.2, h⟩
    have hac : a i = c i := hca.antisymm' (le_of_not_gt (fun h =>
      hgap' _ (ha i) ⟨h, hi.trans_le hbd⟩))
    have hdb : b i = d i := hbd.antisymm (le_of_not_gt (fun h =>
      hgap' _ (hb i) ⟨hca.trans_lt hi, h⟩))
    have he₁ : a = c := by
      ext k
      by_cases hk : k = i
      · exact hk.symm ▸ hac
      · exact (haq k hk).symm.trans (hcqd.2 k hk)
    have he₂ : b = d := by
      ext k
      by_cases hk : k = i
      · exact hk.symm ▸ hdb
      · rw [← hsame k hk, ← hsame' k hk, he₁]
    exact hne (Prod.ext he₁ he₂)
  · exact hgap _ (hcqd.2 i hij ▸ hc i) haqb

/-- Distinct elementary edges intersect only at shared endpoints. -/
theorem IsGridEdge.inter_segment_subset_endpoints {L : Fin 2 → Finset ℝ} {a b c d : Plane}
    (hab : IsGridEdge L a b) (hcd : IsGridEdge L c d) (hne : (a, b) ≠ (c, d)) :
    segment ℝ a b ∩ segment ℝ c d ⊆ ({a, b} : Set Plane) ∩ {c, d} := by
  intro q hq
  have hend (x y z w : Plane) (hs : q ∈ segment ℝ x y)
      (hd : Disjoint (openSegment ℝ x y) (segment ℝ z w))
      (ht : q ∈ segment ℝ z w) : q ∈ ({x, y} : Set Plane) := by
    rw [← insert_endpoints_openSegment] at hs
    obtain h | h := mem_insert_iff.mp hs
    · exact Or.inl h
    · obtain h | h := mem_insert_iff.mp h
      · exact Or.inr h
      · exact False.elim (disjoint_left.mp hd h ht)
  exact ⟨hend a b c d hq.1 (hab.disjoint_openSegment hcd hne) hq.2,
    hend c d a b hq.2 (hcd.disjoint_openSegment hab hne.symm) hq.1⟩

private theorem closure_openSquare_coordinate_le {p c : Plane} {r : ℝ}
    (hp : p ∈ closure (openSquare c r)) (i : Fin 2) : p i ∈ Icc (c i - r) (c i + r) := by
  let S := (fun x : Plane => x i) ⁻¹' Icc (c i - r) (c i + r)
  have ho : IsClosed S := isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
  have hsub : openSquare c r ⊆ S := by
    intro z hz
    have hz' := hz i
    rw [Real.dist_eq, abs_lt] at hz'
    exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  exact closure_minimal hsub ho hp

/-- A compact subset of the original domain fits inside a bounded open
enclosure with connected exterior and a finite elementary grid frontier. -/
theorem exists_relativelyCompact_segment_frontier_enclosure
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set Plane) (L : Fin 2 → Finset ℝ) (edges : Finset (Plane × Plane)), IsOpen V ∧ K ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ U ∧ IsConnected Vᶜ ∧
      (∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2) ∧
      frontier V = (⋃ e ∈ edges, segment ℝ e.1 e.2) ∧
      ∃ squares : Finset (Plane × ℝ), (∀ c ∈ squares, 0 < c.2) ∧
        (∀ c ∈ squares, ∀ d ∈ squares, c ≠ d → ∀ i : Fin 2,
          Disjoint (squareEdgeCoordinates c.1 c.2 i) (squareEdgeCoordinates d.1 d.2 i)) ∧
        let W := ⋃ c ∈ squares, openSquare c.1 c.2
        K ⊆ W ∧ IsPathConnected W ∧ closure W ⊆ U ∧ frontier V ⊆ frontier W ∧
          ∃ a ∈ (closure W)ᶜ, V = (closure (connectedComponentIn (closure W)ᶜ a))ᶜ := by
  classical
  obtain ⟨s, hpos, hgen, hWpath, hKW, hWc, hWU⟩ :=
    exists_generalPosition_square_neighborhood hU
      (simplyConnected_of_registered hsc).isPathConnected hK hKU
  let W := ⋃ c ∈ s, openSquare c.1 c.2
  have hs : W = ⋃ c ∈ s, openSquare c.1 c.2 := rfl
  have hWo : IsOpen W := isOpen_iUnion fun c => isOpen_iUnion fun _ => isOpen_openSquare c.1 c.2
  obtain ⟨V, hVo, hVb, hWV, hfront, hconn, a, ha, heq⟩ :=
    exists_component_enclosure_with_connected_exterior hWc
  let L (i : Fin 2) := insert (a i) (s.biUnion fun q => {q.1 i - q.2, q.1 i + q.2})
  have hL (j : Plane × ℝ) (hj : j ∈ s) (i : Fin 2) :
      squareEdgeCoordinates j.1 j.2 i ⊆ L i := by
    intro t ht
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨j, hj, by simpa [squareEdgeCoordinates] using ht⟩)
  have hinvW : InvariantUnderGrid L W := by
    rw [hs]
    exact invariantUnderGrid_square_union s Prod.fst Prod.snd L hL
  have hinvE : InvariantUnderGrid L (connectedComponentIn (closure W)ᶜ a) :=
    (hinvW.closure.compl).connectedComponentIn ha (fun i => Finset.mem_insert_self _ _)
  have hinv : InvariantUnderGrid L (frontier V) := by
    rw [heq]
    exact (hinvE.closure.compl).frontier
  have hfrontW : frontier V ⊆ frontier W := by
    intro z hz
    refine ⟨hfront hz, fun hzi => ?_⟩
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hVo) hz)
      (hWV (interior_mono subset_closure hzi))
  have hsupport (p : Plane) (hp : p ∈ frontier V) : ∃ i, p i ∈ L i := by
    have hp' := hfrontW hp
    rw [hs] at hp'
    obtain ⟨j, hj, i, hpj⟩ := frontier_finite_square_union_on_supporting_lines
      s Prod.fst Prod.snd hp'
    exact ⟨i, hL j hj i hpj⟩
  have hbound (p : Plane) (hp : p ∈ frontier V) (i : Fin 2) :
      ∃ l ∈ L i, ∃ r ∈ L i, p i ∈ Icc l r := by
    have hl := hfront hp
    rw [s.closure_biUnion] at hl
    obtain ⟨j, hj⟩ := mem_iUnion.mp hl
    obtain ⟨hjs, hpj⟩ := mem_iUnion.mp hj
    exact ⟨j.1 i - j.2, hL j hjs i (Or.inl rfl), j.1 i + j.2, hL j hjs i (Or.inr rfl),
      closure_openSquare_coordinate_le hpj i⟩
  obtain ⟨edges, haxis, hf⟩ :=
    exists_elementary_segments_of_grid_invariance isClosed_frontier hinv hsupport hbound
  have hVc : IsCompact (closure V) := by
    obtain ⟨R, hR⟩ := hVb.closure.exists_norm_le
    refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset isClosed_closure ?_
    intro z hz
    simpa [mem_closedBall] using hR z hz
  exact ⟨V, L, edges, hVo, hKW.trans ((interior_maximal subset_closure hWo).trans hWV),
    hVc, closure_subset_of_bounded_region_frontier_subset hVb hU hsc (hfront.trans hWU),
    hconn, haxis, hf, s, hpos, hgen, hKW, hWpath, hWU, hfrontW, a, ha, heq⟩

end

end Mo510489
