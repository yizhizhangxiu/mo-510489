import Mo510489.RectangleWinding
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite grid filling in a simply connected domain

The boundary chain of a finite grid region cancels all internal edges.
The remaining oriented edges detect the interior cells by winding.
-/

namespace Mo510489

open Set
open scoped BigOperators

noncomputable section

/-- An oriented grid edge. Horizontal edges point east; vertical edges point north. -/
inductive GridEdge where
  | horizontal (i j : ℤ)
  | vertical (i j : ℤ)
  deriving DecidableEq

/-- Strictly increasing coordinates for the grid lines. -/
structure RectangularGrid where
  x : ℤ → ℝ
  y : ℤ → ℝ
  mono_x : StrictMono x
  mono_y : StrictMono y

namespace RectangularGrid

def vertex (g : RectangularGrid) (i j : ℤ) : ℂ := ⟨g.x i, g.y j⟩

def edgeStart (g : RectangularGrid) : GridEdge → ℂ
  | .horizontal i j | .vertical i j => g.vertex i j

def edgeEnd (g : RectangularGrid) : GridEdge → ℂ
  | .horizontal i j => g.vertex (i + 1) j
  | .vertical i j => g.vertex i (j + 1)

def edgeSegment (g : RectangularGrid) (e : GridEdge) : Set ℂ :=
  segment ℝ (g.edgeStart e) (g.edgeEnd e)

/-- The open cell indexed by its southwest corner. -/
def cellInterior (g : RectangularGrid) (ij : ℤ × ℤ) : Set ℂ :=
  {p | p.re ∈ Ioo (g.x ij.1) (g.x (ij.1 + 1)) ∧
      p.im ∈ Ioo (g.y ij.2) (g.y (ij.2 + 1))}

/-- The corresponding closed cell, including all four edges. -/
def cellClosed (g : RectangularGrid) (ij : ℤ × ℤ) : Set ℂ :=
  {p | p.re ∈ Icc (g.x ij.1) (g.x (ij.1 + 1)) ∧
      p.im ∈ Icc (g.y ij.2) (g.y (ij.2 + 1))}

theorem cellInterior_subset_cellClosed (g : RectangularGrid) (ij : ℤ × ℤ) :
    g.cellInterior ij ⊆ g.cellClosed ij :=
  fun _ hz => ⟨mem_Icc_of_Ioo hz.1, mem_Icc_of_Ioo hz.2⟩

theorem convex_cellClosed (g : RectangularGrid) (ij : ℤ × ℤ) : Convex ℝ (g.cellClosed ij) :=
  ((convex_Icc _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap)

private theorem cellInterior_unique (g : RectangularGrid) {p : ℂ} {a b : ℤ × ℤ}
    (ha : p ∈ g.cellInterior a) (hb : p ∈ g.cellInterior b) : a = b := by
  have same {i j : ℤ} {f : ℤ → ℝ} (hf : StrictMono f) {t : ℝ}
      (hi : t ∈ Ioo (f i) (f (i + 1))) (hj : t ∈ Ioo (f j) (f (j + 1))) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have h' : i + 1 ≤ j := by omega
      exact ((hi.2.trans_le (hf.monotone h')).not_gt hj.1).elim
    · exact h
    · have h' : j + 1 ≤ i := by omega
      exact ((hj.2.trans_le (hf.monotone h')).not_gt hi.1).elim
  exact Prod.ext (same g.mono_x ha.1 hb.1) (same g.mono_y ha.2 hb.2)

/-- A point off the grid lines is off every grid edge. -/
theorem notMem_edgeSegment (g : RectangularGrid) {p : ℂ}
    (hx : ∀ i, p.re ≠ g.x i) (hy : ∀ j, p.im ≠ g.y j) (e : GridEdge) : p ∉ g.edgeSegment e := by
  intro h
  unfold edgeSegment at h
  rw [segment_eq_image_lineMap] at h
  obtain ⟨t, _, he⟩ := h
  cases e with
  | horizontal i j =>
    apply hy j
    rw [← he, AffineMap.lineMap_apply_module']
    simp [edgeStart, edgeEnd, vertex, Complex.real_smul, Complex.mul_im]
  | vertical i j =>
    apply hx i
    rw [← he, AffineMap.lineMap_apply_module']
    simp [edgeStart, edgeEnd, vertex, Complex.real_smul, Complex.mul_re]

end RectangularGrid

/-- Counterclockwise boundary of the grid cell indexed by its southwest corner. -/
def gridCellBoundary (ij : ℤ × ℤ) : GridEdge →₀ ℂ :=
  Finsupp.single (.horizontal ij.1 ij.2) 1 +
    Finsupp.single (.vertical (ij.1 + 1) ij.2) 1 -
    Finsupp.single (.horizontal ij.1 (ij.2 + 1)) 1 -
    Finsupp.single (.vertical ij.1 ij.2) 1

/-- Boundary chain of a finite set of grid cells, with internal edges canceled. -/
def gridBoundary (cells : Finset (ℤ × ℤ)) : GridEdge →₀ ℂ :=
  ∑ ij ∈ cells, gridCellBoundary ij

theorem gridBoundary_horizontal (cells : Finset (ℤ × ℤ)) (i j : ℤ) :
    gridBoundary cells (.horizontal i j) =
      (if (i, j) ∈ cells then 1 else 0) - (if (i, j - 1) ∈ cells then 1 else 0) := by
  classical
  have h (ij : ℤ × ℤ) : gridCellBoundary ij (.horizontal i j) =
      (if ij = (i, j) then 1 else 0) - (if ij = (i, j - 1) then 1 else 0) := by
    have hshift : GridEdge.horizontal ij.1 (ij.2 + 1) = .horizontal i j ↔ ij = (i, j - 1) := by
      rw [GridEdge.horizontal.injEq, Prod.ext_iff]
      change (_ ∧ ij.2 + 1 = j) ↔ (_ ∧ ij.2 = j - 1)
      omega
    simp [gridCellBoundary, Finsupp.single_apply, hshift, GridEdge.horizontal.injEq, Prod.ext_iff]
  simp [gridBoundary, Finsupp.finsetSum_apply, h, Finset.sum_sub_distrib]

theorem gridBoundary_vertical (cells : Finset (ℤ × ℤ)) (i j : ℤ) :
    gridBoundary cells (.vertical i j) =
      (if (i - 1, j) ∈ cells then 1 else 0) - (if (i, j) ∈ cells then 1 else 0) := by
  classical
  have h (ij : ℤ × ℤ) : gridCellBoundary ij (.vertical i j) =
      (if ij = (i - 1, j) then 1 else 0) - (if ij = (i, j) then 1 else 0) := by
    have hshift : GridEdge.vertical (ij.1 + 1) ij.2 = .vertical i j ↔ ij = (i - 1, j) := by
      rw [GridEdge.vertical.injEq, Prod.ext_iff]
      change (ij.1 + 1 = i ∧ _) ↔ (ij.1 = i - 1 ∧ _)
      omega
    simp [gridCellBoundary, Finsupp.single_apply, hshift, GridEdge.vertical.injEq, Prod.ext_iff]
  simp [gridBoundary, Finsupp.finsetSum_apply, h, Finset.sum_sub_distrib]

/-- Each surviving boundary edge lies in a selected cell and in an adjacent
unselected cell. This is the precise cancellation property used to locate it
near the original frontier. -/
theorem exists_cells_of_mem_gridBoundary_support (g : RectangularGrid) (cells : Finset (ℤ × ℤ))
    (e : GridEdge) (he : e ∈ (gridBoundary cells).support) :
    ∃ k ∈ cells, ∃ l ∉ cells,
      g.edgeSegment e ⊆ g.cellClosed k ∧ g.edgeSegment e ⊆ g.cellClosed l := by
  classical
  have xle (i : ℤ) : g.x i ≤ g.x (i + 1) := g.mono_x.monotone (by omega)
  have yle (j : ℤ) : g.y j ≤ g.y (j + 1) := g.mono_y.monotone (by omega)
  have xle' (i : ℤ) : g.x (i - 1) ≤ g.x i := g.mono_x.monotone (by omega)
  have yle' (j : ℤ) : g.y (j - 1) ≤ g.y j := g.mono_y.monotone (by omega)
  cases e with
  | horizontal i j =>
    have ha : g.edgeSegment (.horizontal i j) ⊆ g.cellClosed (i, j) :=
      (g.convex_cellClosed _).segment_subset
        ⟨⟨le_rfl, xle i⟩, ⟨le_rfl, yle j⟩⟩ ⟨⟨xle i, le_rfl⟩, ⟨le_rfl, yle j⟩⟩
    have hb : g.edgeSegment (.horizontal i j) ⊆ g.cellClosed (i, j - 1) := by
      apply (g.convex_cellClosed _).segment_subset
      · exact ⟨⟨le_rfl, xle i⟩, ⟨yle' j, by simp [RectangularGrid.edgeStart, RectangularGrid.vertex]⟩⟩
      · exact ⟨⟨xle i, le_rfl⟩, ⟨yle' j, by simp [RectangularGrid.edgeEnd, RectangularGrid.vertex]⟩⟩
    rw [Finsupp.mem_support_iff, gridBoundary_horizontal] at he
    by_cases h₁ : (i, j) ∈ cells <;> by_cases h₂ : (i, j - 1) ∈ cells
    · simp [h₁, h₂] at he
    · exact ⟨_, h₁, _, h₂, ha, hb⟩
    · exact ⟨_, h₂, _, h₁, hb, ha⟩
    · simp [h₁, h₂] at he
  | vertical i j =>
    have ha : g.edgeSegment (.vertical i j) ⊆ g.cellClosed (i, j) :=
      (g.convex_cellClosed _).segment_subset
        ⟨⟨le_rfl, xle i⟩, ⟨le_rfl, yle j⟩⟩ ⟨⟨le_rfl, xle i⟩, ⟨yle j, le_rfl⟩⟩
    have hb : g.edgeSegment (.vertical i j) ⊆ g.cellClosed (i - 1, j) := by
      apply (g.convex_cellClosed _).segment_subset
      · exact ⟨⟨xle' i, by simp [RectangularGrid.edgeStart, RectangularGrid.vertex]⟩, ⟨le_rfl, yle j⟩⟩
      · exact ⟨⟨xle' i, by simp [RectangularGrid.edgeEnd, RectangularGrid.vertex]⟩, ⟨yle j, le_rfl⟩⟩
    rw [Finsupp.mem_support_iff, gridBoundary_vertical] at he
    by_cases h₁ : (i, j) ∈ cells <;> by_cases h₂ : (i - 1, j) ∈ cells
    · simp [h₁, h₂] at he
    · exact ⟨_, h₁, _, h₂, ha, hb⟩
    · exact ⟨_, h₂, _, h₁, hb, ha⟩
    · simp [h₁, h₂] at he

theorem gridBoundary_balanced (g : RectangularGrid) (cells : Finset (ℤ × ℤ)) (F : ℂ → ℂ) :
    Finsupp.linearCombination ℂ (fun e => F (g.edgeEnd e) - F (g.edgeStart e))
      (gridBoundary cells) = 0 := by
  rw [gridBoundary, map_sum]
  apply Finset.sum_eq_zero
  intro ij _
  simp only [gridCellBoundary, map_add, map_sub, Finsupp.linearCombination_single,
    one_smul, RectangularGrid.edgeStart, RectangularGrid.edgeEnd]
  ring

private theorem gridCellBoundary_log (g : RectangularGrid) (ij : ℤ × ℤ) {p : ℂ}
    (hx : ∀ i, p.re ≠ g.x i) (hy : ∀ j, p.im ≠ g.y j) :
    Finsupp.linearCombination ℂ (fun e => edgeLog p (g.edgeStart e) (g.edgeEnd e))
      (gridCellBoundary ij) = rectangleLog p (g.x ij.1) (g.x (ij.1 + 1)) (g.y ij.2) (g.y (ij.2 + 1)) := by
  have ht := edgeLog_reverse (g.notMem_edgeSegment hx hy (.horizontal ij.1 (ij.2 + 1)))
  have hl := edgeLog_reverse (g.notMem_edgeSegment hx hy (.vertical ij.1 ij.2))
  simp only [RectangularGrid.edgeStart, RectangularGrid.edgeEnd,
    RectangularGrid.vertex] at ht hl
  simp only [gridCellBoundary, map_add, map_sub, Finsupp.linearCombination_single, one_smul,
    RectangularGrid.edgeStart, RectangularGrid.edgeEnd, RectangularGrid.vertex, rectangleLog, ht, hl]
  ring

private theorem gridCellBoundary_log_zero_of_not_mem (g : RectangularGrid)
    (ij : ℤ × ℤ) {p : ℂ} (hx : ∀ i, p.re ≠ g.x i) (hy : ∀ j, p.im ≠ g.y j)
    (hp : p ∉ g.cellInterior ij) :
    Finsupp.linearCombination ℂ (fun e => edgeLog p (g.edgeStart e) (g.edgeEnd e))
      (gridCellBoundary ij) = 0 := by
  rw [gridCellBoundary_log g ij hx hy]
  apply rectangleLog_eq_zero_of_outside (g.mono_x (by omega)).le (g.mono_y (by omega)).le
  by_contra! h
  exact hp ⟨⟨lt_of_le_of_ne h.1 (hx _).symm, lt_of_le_of_ne h.2.1 (hx _)⟩,
    ⟨lt_of_le_of_ne h.2.2.1 (hy _).symm, lt_of_le_of_ne h.2.2.2 (hy _)⟩⟩

/-- Winding of the surviving boundary edges places every point off the grid
lines in a selected open cell inside the simply connected ambient domain. -/
theorem mem_domain_of_grid_boundary (g : RectangularGrid) (cells : Finset (ℤ × ℤ))
    {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hboundary : ∀ e ∈ (gridBoundary cells).support, g.edgeSegment e ⊆ U)
    {p : ℂ} (hx : ∀ i, p.re ≠ g.x i) (hy : ∀ j, p.im ≠ g.y j)
    {ij : ℤ × ℤ} (hij : ij ∈ cells) (hp : p ∈ g.cellInterior ij) : p ∈ U := by
  classical
  by_contra hnot
  let E (e : GridEdge) := edgeLog p (g.edgeStart e) (g.edgeEnd e)
  let D := gridBoundary cells
  have hzero : Finsupp.linearCombination ℂ E D = 0 := by
    change ∑ e ∈ D.support, D e * E e = 0
    apply sum_edgeLog_eq_zero D.support _ _ D hU hsc hnot hboundary
    intro F
    exact gridBoundary_balanced g cells F
  have hsum : Finsupp.linearCombination ℂ E D =
      Finsupp.linearCombination ℂ E (gridCellBoundary ij) := by
    rw [show D = ∑ k ∈ cells, gridCellBoundary k from rfl, map_sum]
    apply Finset.sum_eq_single ij
    · intro k _ hne
      exact gridCellBoundary_log_zero_of_not_mem g k hx hy
        (fun hk => hne (g.cellInterior_unique hk hp))
    · exact fun h => (h hij).elim
  rw [hsum, gridCellBoundary_log g ij hx hy,
    rectangleLog_eq_period_of_inside hp.1 hp.2] at hzero
  have hpine : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hpine) Complex.I_ne_zero) hzero

end

end Mo510489
