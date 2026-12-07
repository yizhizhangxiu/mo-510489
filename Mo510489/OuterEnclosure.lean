import Mo510489.HoleFilling
import Mo510489.PolygonPosition
import Mo510489.SupportedArcCompactness

/-!
# Bounded enclosures with connected exterior

The exterior component is selected by four overlapping half-planes, so its
complement is bounded independently of any Jordan boundary construction.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 hiding IsSimplyConnected

private def outsideBox (R : ℝ) : Set ℂ :=
  (({z | R < z.re} ∪ {z | R < z.im}) ∪ {z | z.re < -R}) ∪ {z | z.im < -R}

private theorem outsideBox_pathConnected (R : ℝ) : IsPathConnected (outsideBox R) := by
  have hr : IsPathConnected {z : ℂ | R < z.re} :=
    (convex_halfSpace_re_gt R).isPathConnected ⟨⟨R + 1, 0⟩, by change R < R + 1; linarith⟩
  have hu : IsPathConnected {z : ℂ | R < z.im} :=
    (convex_halfSpace_im_gt R).isPathConnected ⟨⟨0, R + 1⟩, by change R < R + 1; linarith⟩
  have hl : IsPathConnected {z : ℂ | z.re < -R} :=
    (convex_halfSpace_re_lt (-R)).isPathConnected ⟨⟨-R - 1, 0⟩, by change -R - 1 < -R; linarith⟩
  have hd : IsPathConnected {z : ℂ | z.im < -R} :=
    (convex_halfSpace_im_lt (-R)).isPathConnected ⟨⟨0, -R - 1⟩, by change -R - 1 < -R; linarith⟩
  have h₁ : R < R + 1 := by linarith
  have h₂ : -R - 1 < -R := by linarith
  exact (((hr.union hu ⟨⟨R + 1, R + 1⟩, h₁, h₁⟩).union hl
    ⟨⟨-R - 1, R + 1⟩, Or.inr h₁, h₂⟩).union hd
    ⟨⟨R + 1, -R - 1⟩, Or.inl (Or.inl h₁), h₂⟩)

private theorem outsideBox_disjoint_closedBall (R : ℝ) :
    Disjoint (outsideBox R) (closedBall (0 : ℂ) R) := by
  apply Set.disjoint_left.mpr
  intro z hz hball
  have hn : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hball
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hn)
  have him := abs_le.mp ((Complex.abs_im_le_norm z).trans hn)
  rcases hz with ((hz | hz) | hz) | hz
  · exact (not_lt_of_ge hre.2) hz
  · exact (not_lt_of_ge him.2) hz
  · exact (not_lt_of_ge hre.1) hz
  · exact (not_lt_of_ge him.1) hz

private theorem outsideBox_compl_isBounded (R : ℝ) : Bornology.IsBounded (outsideBox R)ᶜ := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2 * R, fun z hz => ?_⟩
  have hre : |z.re| ≤ R := abs_le.mpr
    ⟨le_of_not_gt (fun h => hz (Or.inl (Or.inr h))),
      le_of_not_gt (fun h => hz (Or.inl (Or.inl (Or.inl h))))⟩
  have him : |z.im| ≤ R := abs_le.mpr
    ⟨le_of_not_gt (fun h => hz (Or.inr h)),
      le_of_not_gt (fun h => hz (Or.inl (Or.inl (Or.inr h))))⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

/-- The enclosure can be specified by the component of a point in the exterior. -/
theorem exists_component_enclosure_with_connected_exterior {K : Set Plane} (hK : IsCompact K) :
    ∃ V : Set Plane, IsOpen V ∧ Bornology.IsBounded V ∧ interior K ⊆ V ∧
      frontier V ⊆ K ∧ IsConnected Vᶜ ∧
      ∃ x ∈ Kᶜ, V = (closure (connectedComponentIn Kᶜ x))ᶜ := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let O : Set Plane := i ⁻¹' outsideBox R
  have hO : IsPathConnected O :=
    (i.toHomeomorph.isPathConnected_preimage).mpr (outsideBox_pathConnected R)
  have hOK : O ⊆ Kᶜ := by
    intro z hz hzK
    have hzB : i z ∈ closedBall (0 : ℂ) R := by simpa [mem_closedBall] using hR z hzK
    exact (Set.disjoint_left.mp (outsideBox_disjoint_closedBall R) hz) hzB
  obtain ⟨x, hx⟩ := hO.nonempty
  let E := connectedComponentIn Kᶜ x
  have hOE : O ⊆ E := hO.isConnected.isPreconnected.subset_connectedComponentIn hx hOK
  have hEK : E ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hEopen : IsOpen E := hK.isClosed.isOpen_compl.connectedComponentIn
  let V := (closure E)ᶜ
  have hVbound : Bornology.IsBounded V := by
    have hsub : V ⊆ i.symm '' (outsideBox R)ᶜ := by
      intro z hz
      exact ⟨i z, fun ho => hz (subset_closure (hOE ho)), i.symm_apply_apply z⟩
    exact (i.symm.isometry.lipschitz.isBounded_image (outsideBox_compl_isBounded R)).subset hsub
  refine ⟨V, isClosed_closure.isOpen_compl, hVbound, ?_, ?_, ?_, x, hOK hx, rfl⟩
  · rw [interior_eq_compl_closure_compl]
    exact compl_subset_compl.mpr (closure_mono hEK)
  · have hfront : frontier E ⊆ K := by
      simpa only [compl_compl] using frontier_connectedComponentIn_subset_compl hK.isClosed.isOpen_compl x
    change frontier ((closure E)ᶜ) ⊆ K
    rw [frontier_compl]
    exact frontier_closure_subset.trans hfront
  · change IsConnected ((closure E)ᶜ)ᶜ
    rw [compl_compl]
    exact (isConnected_connectedComponentIn_iff.mpr (hOK hx)).closure

/-- A compact set admits a bounded open interior enclosure, with connected
exterior and frontier contained in the compact set. -/
theorem exists_open_enclosure_with_connected_exterior {K : Set Plane} (hK : IsCompact K) :
    ∃ V : Set Plane, IsOpen V ∧ Bornology.IsBounded V ∧ interior K ⊆ V ∧
      frontier V ⊆ K ∧ IsConnected Vᶜ := by
  obtain ⟨V, hVo, hVb, hInt, hfront, hconn, _⟩ :=
    exists_component_enclosure_with_connected_exterior hK
  exact ⟨V, hVo, hVb, hInt, hfront, hconn⟩

/-- Inside a simply connected domain every compact set fits into a relatively
compact open enclosure with connected exterior. Its frontier belongs to the
frontier of a finite path-connected square union inside the original domain. -/
theorem exists_relativelyCompact_open_enclosure_with_connected_exterior
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V W : Set Plane, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      IsConnected Vᶜ ∧ frontier V ⊆ frontier W ∧ FiniteSquareUnion W ∧
      IsPathConnected W ∧ IsCompact (closure W) ∧ closure W ⊆ U := by
  obtain ⟨W, hW, hWpath, hWo, hKW, hWc, hWU⟩ :=
    exists_pathConnected_square_neighborhood hU
      (simplyConnected_of_registered hsc).isPathConnected hK hKU
  obtain ⟨V, hVo, hVb, hWV, hfront, hconn⟩ := exists_open_enclosure_with_connected_exterior hWc
  have hKV : K ⊆ V := hKW.trans ((interior_maximal subset_closure hWo).trans hWV)
  have hfrontW : frontier V ⊆ frontier W := by
    intro z hz
    refine ⟨hfront hz, fun hzi => ?_⟩
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hVo) hz)
      (hWV (interior_mono subset_closure hzi))
  have hVc : IsCompact (closure V) := by
    obtain ⟨R, hR⟩ := hVb.closure.exists_norm_le
    refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset isClosed_closure ?_
    intro z hz
    simpa [mem_closedBall] using hR z hz
  exact ⟨V, W, hVo, hKV, hVc,
    closure_subset_of_bounded_region_frontier_subset hVb hU hsc (hfront.trans hWU),
    hconn, hfrontW, hW, hWpath, hWc, hWU⟩

/-- The bounded enclosure can be chosen with its frontier supported by
finitely many horizontal and vertical lines. -/
theorem exists_relativelyCompact_grid_frontier_enclosure
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set Plane) (s : Finset (Plane × ℝ)), IsOpen V ∧ K ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ U ∧ IsConnected Vᶜ ∧
      ∀ z ∈ frontier V, ∃ q ∈ s, ∃ i : Fin 2, z i ∈ squareEdgeCoordinates q.1 q.2 i := by
  obtain ⟨V, W, hVo, hKV, hVc, hVU, hconn, hfront, ⟨s, _, hs⟩, _⟩ :=
    exists_relativelyCompact_open_enclosure_with_connected_exterior hU hsc hK hKU
  refine ⟨V, s, hVo, hKV, hVc, hVU, hconn, fun z hz => ?_⟩
  have hz' := hfront hz
  rw [hs] at hz'
  exact frontier_finite_square_union_on_supporting_lines s Prod.fst Prod.snd hz'

/-- In the Jordan enclosure input, it suffices to place the polygon's
frontier inside the domain. The interior and closure follow by grid filling. -/
theorem jordanEnclosure_of_frontier_construction {U : Set Plane} (hU : IsOpen U)
    (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (construct : ∀ W : Set Plane, FiniteSquareUnion W → IsPathConnected W →
      IsCompact (closure W) → closure W ⊆ U →
      ∃ P : Set Plane, JordanPolygon P ∧ closure W ⊆ P ∧ frontier P ⊆ U) :
    JordanEnclosure U := by
  intro W hW hconn hWc hWU
  obtain ⟨P, hP, hWP, hfront⟩ := construct W hW hconn hWc hWU
  have hbounded := hP.2.1
  have hPc : IsCompact (closure P) := by
    obtain ⟨R, hR⟩ := hbounded.closure.exists_norm_le
    refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset isClosed_closure ?_
    intro z hz
    simpa [mem_closedBall] using hR z hz
  exact ⟨P, hP, hWP, hPc, closure_subset_of_bounded_region_frontier_subset hbounded hU hsc hfront⟩

/-- The registered decomposition reduces to constructing the polygon
frontier and proving the normalized finite Bishop decomposition. -/
theorem crosscutDecomposition_of_polygon_frontiers_and_normalized_bishop
    (construct : ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      ComplementMeetsOpenHalfPlanes U →
      ∀ W : Set Plane, FiniteSquareUnion W → IsPathConnected W →
      IsCompact (closure W) → closure W ⊆ U →
      ∃ P : Set Plane, JordanPolygon P ∧ closure W ⊆ P ∧ frontier P ⊆ U)
    (bishop : NormalizedBishopPolygonInput) : CrosscutDecomposition :=
  crosscutDecomposition_of_normalized_polygon_inputs
    (fun U hU hs hhalf => jordanEnclosure_of_frontier_construction hU hs
      (construct U hU hs hhalf)) bishop

end Mo510489
