import Mo510489.GridFill
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Filling bounded planar holes

Place a fine rectangular grid with the tested point in the center of a cell.
Select exactly the closed cells meeting the bounded set. Every surviving
boundary edge is near the original frontier, so the winding obstruction
applies inside the ambient simply connected domain.
-/

namespace Mo510489

open Set Metric

noncomputable section

private def centeredGrid (p : ℂ) (r : ℝ) (hr : 0 < r) : RectangularGrid where
  x i := p.re + r * ((i : ℝ) - 1 / 2)
  y j := p.im + r * ((j : ℝ) - 1 / 2)
  mono_x := by
    intro i j h
    have h' : (i : ℝ) < j := by exact_mod_cast h
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h' _) hr) _
  mono_y := by
    intro i j h
    have h' : (i : ℝ) < j := by exact_mod_cast h
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h' _) hr) _

private theorem half_ne_int (i : ℤ) : (i : ℝ) ≠ 1 / 2 := by
  intro h
  have h' : (i * 2 : ℤ) = 1 := by exact_mod_cast (show (i : ℝ) * 2 = 1 by linarith)
  omega

private theorem center_off_lines (a r : ℝ) (hr : 0 < r) (i : ℤ) :
    a ≠ a + r * ((i : ℝ) - 1 / 2) := by
  intro he
  have he' : r * ((i : ℝ) - 1 / 2) = 0 := by linarith
  exact half_ne_int i (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hr.ne'))

private theorem bounded_indices (a r M : ℝ) (hr : 0 < r) :
    ∃ N : ℤ, ∀ i : ℤ, ∀ b : ℝ, |b| ≤ M →
      a + r * ((i : ℝ) - 1 / 2) ≤ b →
      b ≤ a + r * (((i + 1 : ℤ) : ℝ) - 1 / 2) →
      i ∈ Icc (-N) N := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((M + |a|) / r + 1)
  have h := (div_lt_iff₀ hr).mp (show (M + |a|) / r < (N : ℝ) - 1 by linarith)
  have he := abs_le.mp (le_refl |a|)
  refine ⟨N, fun i b hb hlo hhi => ?_⟩
  have hb' := abs_le.mp hb
  push_cast at hhi
  constructor
  · by_contra! hn
    have hn' : (i : ℝ) < -(N : ℝ) := by exact_mod_cast hn
    have hm := mul_lt_mul_of_pos_left hn' hr
    linarith
  · by_contra! hn
    have hn' : (N : ℝ) < (i : ℝ) := by exact_mod_cast hn
    have hm := mul_lt_mul_of_pos_left hn' hr
    linarith

private theorem finite_cells_meeting_bounded (p : ℂ) (r : ℝ) (hr : 0 < r)
    {V : Set ℂ} (hV : Bornology.IsBounded V) :
    {ij | ((centeredGrid p r hr).cellClosed ij ∩ V).Nonempty}.Finite := by
  obtain ⟨M, hM⟩ := hV.exists_norm_le
  obtain ⟨Nx, hx⟩ := bounded_indices p.re r M hr
  obtain ⟨Ny, hy⟩ := bounded_indices p.im r M hr
  apply ((finite_Icc (-Nx) Nx).prod (finite_Icc (-Ny) Ny)).subset
  rintro ij ⟨z, hcell, hz⟩
  exact ⟨hx ij.1 z.re ((Complex.abs_re_le_norm z).trans (hM z hz)) hcell.1.1 hcell.1.2,
    hy ij.2 z.im ((Complex.abs_im_le_norm z).trans (hM z hz)) hcell.2.1 hcell.2.2⟩

private theorem centeredGrid_dist_le (p : ℂ) (r : ℝ) (hr : 0 < r) {ij : ℤ × ℤ} {z w : ℂ}
    (hz : z ∈ (centeredGrid p r hr).cellClosed ij)
    (hw : w ∈ (centeredGrid p r hr).cellClosed ij) :
    dist z w ≤ 2 * r := by
  have coord {a b base : ℝ} {i : ℤ}
      (ha : a ∈ Icc (base + r * ((i : ℝ) - 1 / 2))
        (base + r * (((i + 1 : ℤ) : ℝ) - 1 / 2)))
      (hb : b ∈ Icc (base + r * ((i : ℝ) - 1 / 2))
        (base + r * (((i + 1 : ℤ) : ℝ) - 1 / 2))) : |a - b| ≤ r := by
    have ha₁ := ha.1
    have ha₂ := ha.2
    have hb₁ := hb.1
    have hb₂ := hb.2
    push_cast at ha₂ hb₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx : |z.re - w.re| ≤ r := coord (base := p.re) (i := ij.1) hz.1 hw.1
  have hy : |z.im - w.im| ≤ r := coord (base := p.im) (i := ij.2) hz.2 hw.2
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im (z - w)).trans (by
    rw [Complex.sub_re, Complex.sub_im]
    linarith)

private theorem segment_meets_frontier {V : Set ℂ} {z w : ℂ} (hz : z ∈ V) (hw : w ∉ V) :
    (segment ℝ z w ∩ frontier V).Nonempty := by
  by_contra h
  have hsubset : segment ℝ z w ⊆ interior V ∪ interior Vᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx hfront => h ⟨x, hx, hfront⟩
  have hdisj : Disjoint (interior V) (interior Vᶜ) :=
    Set.disjoint_left.mpr fun _ hx hy => (interior_subset hy) (interior_subset hx)
  rcases IsPreconnected.subset_or_subset isOpen_interior isOpen_interior hdisj hsubset
    (convex_segment (𝕜 := ℝ) z w).isPreconnected with hin | hout
  · exact hw (interior_subset (hin (right_mem_segment ℝ z w)))
  · exact (interior_subset (hout (left_mem_segment ℝ z w))) hz

/-- In a simply connected open complex domain, enclosing the frontier of a
bounded planar set forces the entire bounded set to lie in the domain. -/
theorem bounded_region_subset_of_frontier_subset {V U : Set ℂ}
    (hV : Bornology.IsBounded V) (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hfront : frontier V ⊆ U) : V ⊆ U := by
  classical
  intro p hp
  have hcompact : IsCompact (frontier V) := by
    obtain ⟨M, hM⟩ := hV.closure.exists_norm_le
    refine (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset isClosed_frontier ?_
    intro z hz
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hM z (frontier_subset_closure hz))
  obtain ⟨ε, hε, hthick⟩ := hcompact.exists_thickening_subset_open hU hfront
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let g := centeredGrid p r hr
  let eligible := {ij | (g.cellClosed ij ∩ V).Nonempty}
  have hfin : eligible.Finite := finite_cells_meeting_bounded p r hr hV
  let cells := hfin.toFinset
  have hmem (ij : ℤ × ℤ) : ij ∈ cells ↔ (g.cellClosed ij ∩ V).Nonempty :=
    hfin.mem_toFinset
  have hbdy (e : GridEdge) (he : e ∈ (gridBoundary cells).support) : g.edgeSegment e ⊆ U := by
    obtain ⟨k, hk, l, hl, heK, heL⟩ := exists_cells_of_mem_gridBoundary_support g cells e he
    intro w hw
    obtain ⟨z, hzK, hzV⟩ := (hmem k).mp hk
    have hwV : w ∉ V := fun hm => hl ((hmem l).mpr ⟨w, heL hw, hm⟩)
    obtain ⟨q, hqseg, hqfront⟩ := segment_meets_frontier hzV hwV
    have hd : dist q w ≤ 2 * r := (mem_closedBall.mp
      (segment_subset_closedBall_right z w hqseg)).trans (centeredGrid_dist_le p r hr hzK (heK hw))
    apply hthick (ball_subset_thickening hqfront ε ?_)
    exact mem_ball.mpr (by rw [dist_comm]; exact hd.trans_lt (by dsimp [r]; linarith))
  have hp0 : p ∈ g.cellInterior (0, 0) := by
    change p.re ∈ Ioo (g.x 0) (g.x (0 + 1)) ∧ p.im ∈ Ioo (g.y 0) (g.y (0 + 1))
    simp only [g, centeredGrid, mem_Ioo, Int.cast_zero, zero_add, Int.cast_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact mem_domain_of_grid_boundary g cells hU hsc hbdy
    (center_off_lines p.re r hr) (center_off_lines p.im r hr)
    ((hmem (0, 0)).mpr ⟨p, g.cellInterior_subset_cellClosed _ hp0, hp⟩) hp0

/-- The same frontier criterion on the Euclidean plane of the registered
problem; it also contains the closure of the bounded set in the domain. -/
theorem closure_subset_of_bounded_region_frontier_subset
    {U V : Set OMA.S_mo_510489.Plane} (hV : Bornology.IsBounded V)
    (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U) (hfront : frontier V ⊆ U) :
    closure V ⊆ U := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  have hfront' : frontier (i '' V) ⊆ i '' U := by
    change frontier (i.toHomeomorph '' V) ⊆ i.toHomeomorph '' U
    rw [← i.toHomeomorph.image_frontier V]
    exact image_mono hfront
  have hsub' := bounded_region_subset_of_frontier_subset
    (i.isometry.lipschitz.isBounded_image hV) (i.toHomeomorph.isOpenMap _ hU)
    ((i.toHomeomorph.isSimplyConnected_image (s := U)).mpr (simplyConnected_of_registered hsc))
    hfront'
  have hsub : V ⊆ U := fun x hx =>
    i.injective.mem_set_image.mp (hsub' (mem_image_of_mem i hx))
  rw [closure_eq_self_union_frontier]
  exact union_subset hsub hfront

/-- The frontier of a component of an open set lies outside the open set. -/
theorem frontier_connectedComponentIn_subset_compl {α : Type*} [TopologicalSpace α]
    [LocallyConnectedSpace α] {W : Set α} (hW : IsOpen W) (x : α) :
    frontier (connectedComponentIn W x) ⊆ Wᶜ := by
  intro y hy hyW
  have hyCl := frontier_subset_closure hy
  have ho : IsOpen (connectedComponentIn W y) := hW.connectedComponentIn
  obtain ⟨z, hzY, hzX⟩ := mem_closure_iff_nhds.mp hyCl _
    (ho.mem_nhds (mem_connectedComponentIn hyW))
  have he := (connectedComponentIn_eq hzY).trans (connectedComponentIn_eq hzX).symm
  have hyV : y ∈ connectedComponentIn W x := he ▸ mem_connectedComponentIn hyW
  exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hW.connectedComponentIn) hy) hyV

/-- Bounded holes of a closed set inside a registered simply connected domain
may be filled, including their closures. -/
theorem closure_bounded_complement_component_subset
    {U K : Set OMA.S_mo_510489.Plane} (hK : IsClosed K) (hKU : K ⊆ U)
    (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (x : OMA.S_mo_510489.Plane) (hx : Bornology.IsBounded (connectedComponentIn Kᶜ x)) :
    closure (connectedComponentIn Kᶜ x) ⊆ U := by
  apply closure_subset_of_bounded_region_frontier_subset hx hU hsc
  have hfront := frontier_connectedComponentIn_subset_compl hK.isOpen_compl x
  simpa only [compl_compl] using hfront.trans (show (Kᶜ)ᶜ ⊆ U by simpa using hKU)

end

end Mo510489
