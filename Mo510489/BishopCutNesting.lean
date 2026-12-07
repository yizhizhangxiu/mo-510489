import Mo510489.BishopInput
import Mathlib.Topology.Connected.LocallyConnected

/-! # Passing immediate separation to deeper generations using the two sides -/

namespace Mo510489

open Set
open OMA.S_mo_510489

/-- If a point of the child's cut is in the open outward side of its
parent, the child's outward component accumulates at that point, and the
parent's cut misses this component, then the two outward components are
nested. The last condition can be established by putting the parent's
cut in the root-facing component of the child's complement. -/
theorem crosscut_outward_component_nested {P : Set Plane} (ho : IsOpen P)
    {σ τ : Curve} (hσ : IsCrosscut P σ)
    {x y w : Plane} (hw : w ∈ connectedComponentIn (P \ cutInterior σ) x)
    (hacc : w ∈ closure (connectedComponentIn (P \ cutInterior τ) y))
    (havoid : Disjoint (cutInterior σ) (connectedComponentIn (P \ cutInterior τ) y)) :
    connectedComponentIn (P \ cutInterior τ) y ⊆ connectedComponentIn (P \ cutInterior σ) x := by
  let X := P \ cutInterior σ
  let Y := P \ cutInterior τ
  have hX : IsOpen X := by
    have he : X = remainder P {σ} := by
      ext z
      simp [X,remainder,cutInterior]
    rw [he]
    apply isOpen_remainder_of_locallyFinite ho
    · intro γ hγ
      simpa [mem_singleton_iff.mp hγ] using hσ
    · let := (finite_singleton σ).to_subtype
      exact locallyFinite_of_finite _
  have hxo : IsOpen (connectedComponentIn X x) := hX.connectedComponentIn
  obtain ⟨v,hvX,hvY⟩ := (mem_closure_iff_nhds.mp hacc) _ (hxo.mem_nhds hw)
  have hYX : connectedComponentIn Y y ⊆ X := by
    intro z hz
    exact ⟨(connectedComponentIn_subset Y y hz).1,fun h => disjoint_left.mp havoid h hz⟩
  have h := isPreconnected_connectedComponentIn.subset_connectedComponentIn hvY hYX
  rwa [← connectedComponentIn_eq hvX] at h

/-- Relative to two named sides of the child's cut, one frontier contact
and one root-facing condition suffice for nesting. -/
theorem crosscut_outward_component_nested_of_parent_root_side {P : Set Plane} (ho : IsOpen P)
    {σ τ : Curve} (hσ : IsCrosscut P σ) {x y r w : Plane}
    (hw : w ∈ connectedComponentIn (P \ cutInterior σ) x)
    (hacc : w ∈ closure (connectedComponentIn (P \ cutInterior τ) y))
    (hr : r ∉ connectedComponentIn (P \ cutInterior τ) y)
    (hparent : cutInterior σ ⊆ connectedComponentIn (P \ cutInterior τ) r) :
    connectedComponentIn (P \ cutInterior τ) y ⊆ connectedComponentIn (P \ cutInterior σ) x := by
  apply crosscut_outward_component_nested ho hσ hw hacc
  apply disjoint_left.mpr
  intro z hz hzy
  have hzr := hparent hz
  apply hr
  have hrc : r ∈ connectedComponentIn (P \ cutInterior τ) r :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨z,hzr⟩)
  rwa [connectedComponentIn_eq hzy,← connectedComponentIn_eq hzr]


/-- Once outward components are nested along a branch and every immediate
cut lies in the previous outward component, all cuts on that branch have
pairwise disjoint interiors. -/
theorem disjoint_crosscuts_of_nested_outward_components {P : Set Plane}
    (σ : ℕ → Curve) (tip : ℕ → Plane)
    (hnest : ∀ n, connectedComponentIn (P \ cutInterior (σ (n+1))) (tip (n+1)) ⊆
      connectedComponentIn (P \ cutInterior (σ n)) (tip n))
    (hnext : ∀ n, cutInterior (σ (n+1)) ⊆ connectedComponentIn (P \ cutInterior (σ n)) (tip n)) :
    Pairwise (fun i j => Disjoint (cutInterior (σ i)) (cutInterior (σ j))) := by
  let W n := connectedComponentIn (P \ cutInterior (σ n)) (tip n)
  have hanti : Antitone W := antitone_nat_of_succ_le hnest
  have H {i j : ℕ} (hij : i < j) : Disjoint (cutInterior (σ i)) (cutInterior (σ j)) := by
    cases j with
    | zero => exact (Nat.not_lt_zero _ hij).elim
    | succ j =>
      apply disjoint_left.mpr
      intro z hz hzz
      have hz' := hanti (Nat.le_of_lt_succ hij) (hnext j hzz)
      exact (connectedComponentIn_subset _ _ hz').2 hz
  intro i j hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact H h
  · exact (H h).symm

end Mo510489
