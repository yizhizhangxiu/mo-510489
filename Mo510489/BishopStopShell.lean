import Mo510489.BishopProtectedCrescent

/-! Shell isolation. No connectedness of a shell is assumed in the
component-containment result. Full graph recognition remains separate. -/
namespace Mo510489
open Set Metric
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1000000

variable {P : Set Plane} {σ : Curve} {ι : Type*} {τ : ι → Curve}

def OpenCutSide₂.shell₅ (A : OpenCutSide₂ P σ) (B : ∀ i, OpenCutSide₂ P (τ i)) : Set Plane :=
  A.outward \ ⋃ i, ((B i).outward ∪ cutInterior (τ i))

theorem OpenCutSide₂.shell_eq_inter₅ (A : OpenCutSide₂ P σ) (B : ∀ i, OpenCutSide₂ P (τ i)) :
    A.shell₅ B = A.outward ∩ ⋂ i, (B i).other := by
  ext w
  simp only [OpenCutSide₂.shell₅,mem_sdiff,mem_iUnion,mem_union,mem_inter_iff,mem_iInter]
  constructor
  · rintro ⟨hw,hn⟩
    have hwP : w ∈ P \ cutInterior σ := A.partition ▸ Or.inl hw
    refine ⟨hw,fun i => ?_⟩
    have hnc : w ∉ cutInterior (τ i) := fun h => hn ⟨i,Or.inr h⟩
    have hpart : w ∈ (B i).outward ∪ (B i).other := by rw [(B i).partition]; exact ⟨hwP.1,hnc⟩
    exact hpart.elim (fun h => (hn ⟨i,Or.inl h⟩).elim) id
  · rintro ⟨hw,hall⟩
    refine ⟨hw,?_⟩
    rintro ⟨i,hi⟩
    have hv := hall i
    have hp : w ∈ P \ cutInterior (τ i) := (B i).partition ▸ Or.inr hv
    exact hi.elim (fun h => disjoint_left.mp (B i).separated h hv) hp.2

/-- The true component cannot cross any incident cut of a shell. -/
theorem OpenCutSide₂.component_subset_shell₅ (A : OpenCutSide₂ P σ)
    (B : ∀ i, OpenCutSide₂ P (τ i)) {R : Set Plane} {p : Plane}
    (hR : R ⊆ P \ cutInterior σ) (hRi : ∀ i, R ⊆ P \ cutInterior (τ i))
    (hpR : p ∈ R) (hpS : p ∈ A.shell₅ B) : connectedComponentIn R p ⊆ A.shell₅ B := by
  rw [A.shell_eq_inter₅ B] at hpS ⊢
  let C := connectedComponentIn R p
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hpC : p ∈ C := mem_connectedComponentIn hpR
  have hCR : C ⊆ R := connectedComponentIn_subset _ _
  have hA := preconnected_subset_of_open_partition₂ hC A.outward_open A.other_open
    A.separated A.partition (hCR.trans hR) ⟨p,hpC,hpS.1⟩
  intro w hw
  refine ⟨hA hw,mem_iInter.mpr fun i => ?_⟩
  exact preconnected_subset_of_open_partition₂ hC (B i).other_open (B i).outward_open
    (B i).separated.symm ((union_comm _ _).trans (B i).partition) (hCR.trans (hRi i))
      ⟨p,hpC,mem_iInter.mp hpS.2 i⟩ hw

/-- Exact reduction even when the proposed shell is not yet known connected
or free of all the other cuts. -/
theorem OpenCutSide₂.component_eq_restricted_shell₅ (A : OpenCutSide₂ P σ)
    (B : ∀ i, OpenCutSide₂ P (τ i)) {R : Set Plane} {p : Plane}
    (hR : R ⊆ P \ cutInterior σ) (hRi : ∀ i, R ⊆ P \ cutInterior (τ i))
    (hpR : p ∈ R) (hpS : p ∈ A.shell₅ B) :
    connectedComponentIn R p = connectedComponentIn (R ∩ A.shell₅ B) p := by
  apply subset_antisymm _ (connectedComponentIn_mono p inter_subset_left)
  have hsub := A.component_subset_shell₅ B hR hRi hpR hpS
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hpR) (fun _ hw => ⟨connectedComponentIn_subset _ _ hw,hsub hw⟩)

/-- If the geometric shell is eventually proved connected and free of all
cuts, it is exactly one component, not merely a subset of one. -/
theorem OpenCutSide₂.component_eq_shell₅ (A : OpenCutSide₂ P σ)
    (B : ∀ i, OpenCutSide₂ P (τ i)) {R : Set Plane} {p : Plane}
    (hR : R ⊆ P \ cutInterior σ) (hRi : ∀ i, R ⊆ P \ cutInterior (τ i))
    (hSR : A.shell₅ B ⊆ R) (hS : IsPreconnected (A.shell₅ B)) (hpS : p ∈ A.shell₅ B) :
    connectedComponentIn R p = A.shell₅ B :=
  subset_antisymm (A.component_subset_shell₅ B hR hRi (hSR hpS) hpS)
    (hS.subset_connectedComponentIn hpS hSR)

variable {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

theorem medialStopLevel_from_member₅ (child : Plane → Set Plane) {r x : Plane} {n : ℕ}
    (hx : x ∈ medialStopLevel child r n) : ∀ k,
    medialStopLevel child x k ⊆ medialStopLevel child r (n+k) := by
  intro k
  induction k with
  | zero =>
    intro z hz
    have he : z = x := by simpa [medialStopLevel] using hz
    simpa [he] using hx
  | succ k ih =>
    intro z hz
    obtain ⟨v,hv,hzv⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨v,ih hv,hzv⟩

theorem RegularMedialStoppingTree.child_active₅
    (T : RegularMedialStoppingTree hp hproper lo hi α) {x y : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val) :
    y ∈ activeStopCenters P T.child T.root.val := by
  obtain ⟨n,hn⟩ := hx
  exact ⟨n+1,mem_iUnion₂.mpr ⟨x.val,hn,hxy⟩⟩

/-- Avoidance of first-generation sides implies avoidance of every descendant
cut and side. All nodes are actual selected stops. -/
theorem StopSideCertificate.avoid_descendants₅
    {T : RegularMedialStoppingTree hp hproper lo hi α} (S : StopSideCertificate T)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) {K : Set Plane}
    (hfirst : ∀ y : T.StopNode, y.val ∈ T.child x.val →
      Disjoint K (S.side y) ∧ ∀ τ ∈ T.cuts y, Disjoint K (cutInterior τ)) :
    ∀ k : ℕ, ∀ y : T.StopNode, y.val ∈ medialStopLevel T.child x.val (k+1) →
      Disjoint K (S.side y) ∧ ∀ τ ∈ T.cuts y, Disjoint K (cutInterior τ) := by
  obtain ⟨n,hn⟩ := hx
  have hlevel (k : ℕ) {z : Plane} (hz : z ∈ medialStopLevel T.child x.val (k+1)) :
      z ∈ medialStopLevel T.child T.root.val (n+k+1+1) := by
    have h := medialStopLevel_from_member₅ T.child hn (k+1) hz
    rwa [show n+1+(k+1) = n+k+1+1 by omega] at h
  intro k
  induction k with
  | zero =>
    intro y hy
    exact hfirst y (by simpa only [Nat.zero_add, medialStopLevel_one₃] using hy)
  | succ k ih =>
    intro y hy
    obtain ⟨v,hv,hvy⟩ := mem_iUnion₂.mp hy
    have hv' := hlevel k hv
    let z : T.StopNode := ⟨v,T.positive_level_mem_punctured hv'⟩
    have hza : z ∈ activeStopCenters P T.child T.root.val := ⟨n+k+1,hv'⟩
    have hya := T.child_active₅ hza (show y.val ∈ T.child z.val from hvy)
    obtain ⟨hside,_⟩ := ih z hv
    exact ⟨hside.mono_right (S.nested z hza y hya hvy),
      fun τ hτ => hside.mono_right (S.next z hza y hya hvy τ hτ)⟩

/-- The chosen actual branch chart has a protected band avoiding all positive
 descendants. This does not assert avoidance of ancestors or other branches. -/
theorem RegularMedialStoppingTree.uniform_guard_descendants₅
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let K := topGuard₅ P x.val A.chart.pole A.chart.a A.chart.b (α-η)
    ∀ k : ℕ, ∀ y : T.StopNode, y.val ∈ medialStopLevel T.child x.val (k+1) →
      Disjoint K (T.actualSide₃ hα hαπ y) ∧ ∀ τ ∈ T.cuts y, Disjoint K (cutInterior τ) := by
  intro A K
  let S := T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap
  apply S.avoid_descendants₅ hx
  intro y hxy
  exact A.uniform_guard₅ hx (T.child_active₅ hx hxy) hxy hlo hhi hα hαπ hgap hη hηlo hηα

end
end Mo510489
