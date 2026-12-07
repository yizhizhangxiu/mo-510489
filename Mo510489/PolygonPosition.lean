import Mo510489.Exhaustion
import Mathlib.Data.Set.Finite.Lattice

/-!
# General position of square edges

For finitely many square centers the widths can be increased within any
prescribed open intervals so that no two parallel edges share a supporting line.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

/-- Coordinate values of the two lines supporting the edges perpendicular
to the indicated axis. -/
def squareEdgeCoordinates (c : Plane) (r : ℝ) (axis : Fin 2) : Set ℝ :=
  {c axis - r, c axis + r}

theorem openSquare_mono_width (c : Plane) {r s : ℝ} (hrs : r ≤ s) :
    openSquare c r ⊆ openSquare c s :=
  fun _ hx i => (hx i).trans_le hrs

/-- The frontier of one square lies on its supporting coordinate lines. -/
theorem frontier_openSquare_on_supporting_lines {c z : Plane} {r : ℝ}
    (hz : z ∈ frontier (openSquare c r)) : ∃ i : Fin 2, z i ∈ squareEdgeCoordinates c r i := by
  classical
  have hclosed : IsClosed {w : Plane | ∀ i : Fin 2, dist (w i) (c i) ≤ r} := by
    have heq : {w : Plane | ∀ i : Fin 2, dist (w i) (c i) ≤ r} =
        ⋂ i : Fin 2, {w : Plane | dist (w i) (c i) ≤ r} := by ext w; simp
    rw [heq]
    exact isClosed_iInter (fun i => isClosed_le
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).dist continuous_const) continuous_const)
  have hweak : openSquare c r ⊆ {w : Plane | ∀ i : Fin 2, dist (w i) (c i) ≤ r} := by
    intro w hw
    change ∀ i : Fin 2, dist (w i) (c i) ≤ r
    exact fun i => (hw i).le
  have hle : ∀ i : Fin 2, dist (z i) (c i) ≤ r :=
    closure_minimal hweak hclosed (frontier_subset_closure hz)
  have hnot : ¬ ∀ i : Fin 2, dist (z i) (c i) < r := fun h =>
    disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (isOpen_openSquare c r)) hz h
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  have he := (hle i).antisymm (le_of_not_gt hi)
  rw [Real.dist_eq] at he
  refine ⟨i, ?_⟩
  rw [squareEdgeCoordinates, mem_insert_iff, mem_singleton_iff]
  by_cases h : 0 ≤ z i - c i
  · rw [abs_of_nonneg h] at he
    exact Or.inr (by linarith)
  · rw [abs_of_neg (lt_of_not_ge h)] at he
    exact Or.inl (by linarith)

/-- A finite square union has its frontier on the grid of its supporting lines. -/
theorem frontier_finite_square_union_on_supporting_lines {ι : Type*} (s : Finset ι)
    (c : ι → Plane) (r : ι → ℝ) {z : Plane}
    (hz : z ∈ frontier (⋃ j ∈ s, openSquare (c j) (r j))) :
    ∃ j ∈ s, ∃ i : Fin 2, z i ∈ squareEdgeCoordinates (c j) (r j) i := by
  have ho : IsOpen (⋃ j ∈ s, openSquare (c j) (r j)) :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_openSquare (c j) (r j)
  have hcl := frontier_subset_closure hz
  rw [s.closure_biUnion] at hcl
  obtain ⟨j, hj⟩ := mem_iUnion.mp hcl
  obtain ⟨hjs, hjz⟩ := mem_iUnion.mp hj
  have hnot (hm : z ∈ openSquare (c j) (r j)) : False :=
    disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hz
      (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjs, hm⟩⟩)
  refine ⟨j, hjs, frontier_openSquare_on_supporting_lines ?_⟩
  rw [frontier, (isOpen_openSquare (c j) (r j)).interior_eq]
  exact ⟨hjz, hnot⟩

/-- The new widths can be chosen independently between their lower and upper
bounds, with disjoint edge-coordinate sets in each axis across all squares. -/
theorem exists_square_widths_in_general_position {ι : Type*} (s : Finset ι)
    (c : ι → Plane) (lo hi : ι → ℝ) (hlo : ∀ j ∈ s, lo j < hi j) :
    ∃ r : ι → ℝ, (∀ j ∈ s, lo j < r j ∧ r j < hi j) ∧
      ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ axis : Fin 2,
        Disjoint (squareEdgeCoordinates (c j) (r j) axis)
          (squareEdgeCoordinates (c k) (r k) axis) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, (by simp), (by simp)⟩
  | @insert a s ha ih =>
    obtain ⟨r, hr, hdisj⟩ := ih (fun j hj => hlo j (Finset.mem_insert_of_mem hj))
    let old (i : Fin 2) := ⋃ j ∈ (s : Set ι), squareEdgeCoordinates (c j) (r j) i
    have hold (i : Fin 2) : (old i).Finite :=
      s.finite_toSet.biUnion (fun j _ => by simp [squareEdgeCoordinates])
    let bad (i : Fin 2) := ((fun y : ℝ => c a i - y) '' old i) ∪
      ((fun y : ℝ => y - c a i) '' old i)
    have hbad (i : Fin 2) : (bad i).Finite :=
      ((hold i).image _).union ((hold i).image _)
    have hall : (⋃ i, bad i).Finite := finite_iUnion hbad
    obtain ⟨w, hw, hwbad⟩ := ((Set.Ioo_infinite (hlo a (Finset.mem_insert_self a s))).sdiff hall).nonempty
    have hfresh (j : ι) (hj : j ∈ s) (i : Fin 2) :
        Disjoint (squareEdgeCoordinates (c a) w i) (squareEdgeCoordinates (c j) (r j) i) := by
      apply Set.disjoint_left.mpr
      intro y hnew hjy
      have hy : y ∈ old i := mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hjy⟩⟩
      apply hwbad
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rcases mem_insert_iff.mp hnew with h | h
      · exact Or.inl ⟨y, hy, by rw [h]; ring⟩
      · exact Or.inr ⟨y, hy, by rw [mem_singleton_iff.mp h]; ring⟩
    let r' (j : ι) := if j = a then w else r j
    refine ⟨r', ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [r', if_pos rfl] using (mem_Ioo.mp hw)
      · have hne : j ≠ a := fun e => ha (e ▸ hj)
        simpa only [r', if_neg hne] using hr j hj
    · intro j hj k hk hjk i
      by_cases hja : j = a
      · subst j
        have hks := (Finset.mem_insert.mp hk).resolve_left hjk.symm
        simpa only [r', if_pos rfl, if_neg hjk.symm] using hfresh k hks i
      · have hjs := (Finset.mem_insert.mp hj).resolve_left hja
        by_cases hka : k = a
        · subst k
          simpa only [r', if_pos rfl, if_neg hja] using (hfresh j hjs i).symm
        · have hks := (Finset.mem_insert.mp hk).resolve_left hka
          simpa only [r', if_neg hja, if_neg hka] using hdisj j hjs k hks hjk i

end Mo510489
