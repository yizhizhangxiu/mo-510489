import Mo510489.BishopCrescentReduction
import Mo510489.BishopCutNesting
import Mo510489.BishopActualChildCap

/-! # Propagation of certified sides on the actual stopping levels
The only geometric input below is a local side certificate for adjacent stops.
No choice of a new positive-depth cut family is made.
-/
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1000000

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- An outward step remains in the same branch at an earlier center. -/
theorem OutwardMedialStep.trans_stopSide {r x y z : Plane}
    (hp : JordanPolygon P) (hr : r ∈ medialAxis P) (hx : x ∈ medialAxis P)
    (hxy : OutwardMedialStep P r x y) (hyz : OutwardMedialStep P r y z) :
    OutwardMedialStep P r x z := by
  have hxroot := hxy.parent_on_root_side hp hr hx
  have hz := hyz.child_on_parent_side hp hxy.1.1 hxroot
  refine ⟨connectedComponentIn_subset _ _ hz,?_⟩
  intro hzr
  apply hxy.2
  rw [connectedComponentIn_eq hzr, ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hxy.1

/-- Unlike `outward_children_on_root_side`, only one of the two incomparable
centers moves to a child. This is the cross-level incomparable case. -/
theorem incomparable_stays_incomparable_of_outward_step {r x p y : Plane}
    (hp : JordanPolygon P) (hr : r ∈ medialAxis P) (hx : x ∈ medialAxis P)
    (hpM : p ∈ medialAxis P)
    (hxp : x ∈ connectedComponentIn (medialAxis P \ {p}) r)
    (hpx : p ∈ connectedComponentIn (medialAxis P \ {x}) r)
    (hy : OutwardMedialStep P r p y) :
    y ∈ connectedComponentIn (medialAxis P \ {x}) r ∧
      x ∈ connectedComponentIn (medialAxis P \ {y}) r := by
  have h₁ := hy.child_on_parent_side hp hpM hxp
  have hdiff : x ∉ connectedComponentIn (medialAxis P \ {p}) y := by
    intro h
    apply hy.2
    rw [connectedComponentIn_eq hxp, ← connectedComponentIn_eq h]
    exact mem_connectedComponentIn hy.1
  have h₂ := hp.opposite_branch_in_ancestor_component hpM hy.1
    (connectedComponentIn_subset _ _ hxp) hdiff
  rw [← connectedComponentIn_eq hpx] at h₁
  rw [← connectedComponentIn_eq (hy.parent_on_root_side hp hr hpM)] at h₂
  exact ⟨h₁,h₂⟩

abbrev RegularMedialStoppingTree.StopNode (T : RegularMedialStoppingTree hp hproper lo hi α) :=
  ↥(medialAxis P \ {T.root.val})

/-- The actual local geometric obligations. `side` is intended to be the
outward component (or a certified outward region) of the cut at that node.
The following two fields are not asserted automatically by immediate separation. -/
structure StopSideCertificate (T : RegularMedialStoppingTree hp hproper lo hi α) where
  side : T.StopNode → Set Plane
  self : ∀ x ∈ activeStopCenters P T.child T.root.val, ∀ γ ∈ T.cuts x,
    Disjoint (cutInterior γ) (side x)
  next : ∀ x ∈ activeStopCenters P T.child T.root.val,
    ∀ y ∈ activeStopCenters P T.child T.root.val, y.val ∈ T.child x.val →
    ∀ γ ∈ T.cuts y, cutInterior γ ⊆ side x
  nested : ∀ x ∈ activeStopCenters P T.child T.root.val,
    ∀ y ∈ activeStopCenters P T.child T.root.val, y.val ∈ T.child x.val →
    side y ⊆ side x

/-- Positive levels cannot contain the original root. -/
theorem RegularMedialStoppingTree.positive_level_mem_punctured
    (T : RegularMedialStoppingTree hp hproper lo hi α) {n : ℕ} {z : Plane}
    (hz : z ∈ medialStopLevel T.child T.root.val (n+1)) : z ∈ medialAxis P \ {T.root.val} := by
  obtain ⟨p,hp₀,hz⟩ := mem_iUnion₂.mp hz
  let x : medialAxis P := ⟨p,(T.level_spec n).2.1 hp₀⟩
  have h := ((T.child_spec x).2.1 z hz).1
  exact ⟨h.1.1,h.child_ne_root T.root.property⟩

/-- At a later level, either the center is the same, its cut and side are
contained in the earlier outward region, or the two centers are incomparable.
The proof uses the actual levels rather than assuming that arbitrary sequences
of medial centers are paths in the selected stopping tree. -/
theorem StopSideCertificate.later_level_cases
    {T : RegularMedialStoppingTree hp hproper lo hi α} (S : StopSideCertificate T)
    {n : ℕ} {x : T.StopNode} (hx : x.val ∈ medialStopLevel T.child T.root.val (n+1)) :
    ∀ k : ℕ, ∀ y : T.StopNode,
      y.val ∈ medialStopLevel T.child T.root.val (n+k+1) →
      x = y ∨
      ((∀ γ ∈ T.cuts y, cutInterior γ ⊆ S.side x) ∧ S.side y ⊆ S.side x) ∨
      (y.val ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val ∧
       x.val ∈ connectedComponentIn (medialAxis P \ {y.val}) T.root.val) := by
  have hxa : x ∈ activeStopCenters P T.child T.root.val := ⟨n,hx⟩
  intro k
  induction k with
  | zero =>
    intro y hy
    have hy' : y.val ∈ medialStopLevel T.child T.root.val (n+1) := by simpa using hy
    by_cases he : x = y
    · exact Or.inl he
    · have hne : x.val ≠ y.val := fun h => he (Subtype.ext h)
      have hanti := (T.level_spec (n+1)).2.2
      exact Or.inr (Or.inr ⟨hanti x.val hx y.val hy' hne,
        hanti y.val hy' x.val hx hne.symm⟩)
  | succ k ih =>
    intro y hy
    have hy' : y.val ∈ medialStopLevel T.child T.root.val ((n+k+1)+1) := by
      rw [show (n+k+1)+1 = n+(k+1)+1 by omega]
      exact hy
    obtain ⟨p,hp₀,hpy⟩ := mem_iUnion₂.mp hy'
    let v : T.StopNode := ⟨p,T.positive_level_mem_punctured hp₀⟩
    have hva : v ∈ activeStopCenters P T.child T.root.val := ⟨n+k,hp₀⟩
    have hya : y ∈ activeStopCenters P T.child T.root.val := ⟨n+k+1,hy'⟩
    have hstep := ((T.child_spec ⟨v.val,v.property.1⟩).2.1 y.val hpy).1
    rcases ih v hp₀ with he | hdesc | hinc
    · refine Or.inr (Or.inl ⟨?_,?_⟩)
      · rw [he]
        exact S.next v hva y hya hpy
      · rw [he]
        exact S.nested v hva y hya hpy
    · exact Or.inr (Or.inl ⟨fun γ hγ => (S.next v hva y hya hpy γ hγ).trans hdesc.2,
        (S.nested v hva y hya hpy).trans hdesc.2⟩)
    · exact Or.inr (Or.inr (incomparable_stays_incomparable_of_outward_step hp
        T.root.property x.property.1 v.property.1 hinc.2 hinc.1 hstep))

/-- All positive-depth cut interiors are disjoint if the two local side
relations have been constructed. Handles different levels and branches. -/
theorem StopSideCertificate.pairwise_positive
    {T : RegularMedialStoppingTree hp hproper lo hi α} (S : StopSideCertificate T) :
    T.positiveCuts.Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) := by
  have ordered (x y : T.StopNode) (n m : ℕ)
      (hx : x.val ∈ medialStopLevel T.child T.root.val (n+1))
      (hy : y.val ∈ medialStopLevel T.child T.root.val (m+1)) (hnm : n ≤ m)
      (γ η : Curve) (hγ : γ ∈ T.cuts x) (hη : η ∈ T.cuts y) (hne : γ ≠ η) :
      Disjoint (cutInterior γ) (cutInterior η) := by
    let k := m-n
    have he : n+k = m := by dsimp [k]; omega
    have hy' : y.val ∈ medialStopLevel T.child T.root.val (n+k+1) := by rwa [he]
    rcases S.later_level_cases hx k y hy' with h | h | h
    · subst y
      exact (T.cuts_spec x).1.2.2.2 hγ hη hne
    · exact (S.self x ⟨n,hx⟩ γ hγ).mono_right (h.1 η hη)
    · have hxy : x.val ≠ y.val := by
        intro hxy
        exact (connectedComponentIn_subset _ _ h.1).2 (mem_singleton_iff.mpr hxy.symm)
      exact disjoint_cuts_of_directed_medialStopFamilies hp T.root.property x.property y.property
        hproper hxy h.1 h.2 (T.cuts_spec x) (T.cuts_spec y) γ hγ η hη
  intro γ hγ η hη hne
  obtain ⟨x,hx,hγ⟩ := mem_iUnion₂.mp hγ
  obtain ⟨y,hy,hη⟩ := mem_iUnion₂.mp hη
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  rcases le_total n m with h|h
  · exact ordered x y n m hn hm h γ η hγ hη hne
  · exact (ordered y x m n hm hn h η γ hη hγ hne.symm).symm

/-- A protected set that misses each first cut AND its outward region misses
all later cuts and regions, even along different branches. -/
theorem StopSideCertificate.avoid_all_levels
    {T : RegularMedialStoppingTree hp hproper lo hi α} (S : StopSideCertificate T)
    (K : Set Plane)
    (hfirst : ∀ x : T.StopNode, x.val ∈ medialStopLevel T.child T.root.val 1 →
      Disjoint K (S.side x) ∧ ∀ γ ∈ T.cuts x, Disjoint K (cutInterior γ)) :
    ∀ n : ℕ, ∀ x : T.StopNode, x.val ∈ medialStopLevel T.child T.root.val (n+1) →
      Disjoint K (S.side x) ∧ ∀ γ ∈ T.cuts x, Disjoint K (cutInterior γ) := by
  intro n
  induction n with
  | zero => exact hfirst
  | succ n ih =>
    intro y hy
    obtain ⟨p,hp₀,hpy⟩ := mem_iUnion₂.mp hy
    let x : T.StopNode := ⟨p,T.positive_level_mem_punctured hp₀⟩
    have hx : x ∈ activeStopCenters P T.child T.root.val := ⟨n,hp₀⟩
    have hya : y ∈ activeStopCenters P T.child T.root.val := ⟨n+1,hy⟩
    have H := ih x hp₀
    exact ⟨H.1.mono_right (S.nested x hx y hya hpy),
      fun γ hγ => H.1.mono_right (S.next x hx y hya hpy γ hγ)⟩

theorem StopSideCertificate.avoid_positiveCuts
    {T : RegularMedialStoppingTree hp hproper lo hi α} (S : StopSideCertificate T)
    (K : Set Plane)
    (hfirst : ∀ x : T.StopNode, x.val ∈ medialStopLevel T.child T.root.val 1 →
      Disjoint K (S.side x) ∧ ∀ γ ∈ T.cuts x, Disjoint K (cutInterior γ)) :
    ∀ γ ∈ T.positiveCuts, Disjoint K (cutInterior γ) := by
  intro γ hγ
  obtain ⟨x,hx,hγ⟩ := mem_iUnion₂.mp hγ
  obtain ⟨n,hn⟩ := hx
  exact (S.avoid_all_levels K hfirst n x hn).2 γ hγ

/-- Protect the lens and the two root cut interiors at once. Only level one
requires a new root-vs-child argument, once `S` has been constructed. -/
theorem StopSideCertificate.rootLens_after_all_stops
    {T : RegularMedialStoppingTree hp hproper lo hi α} (S : StopSideCertificate T)
    {c : ℝ} {a b : Plane} {D : ℝ≥0} {M : Plane → Plane}
    (H : IsRootLensComponentFor P c T.root.val a b D M)
    (hfirst : ∀ x : T.StopNode, x.val ∈ medialStopLevel T.child T.root.val 1 →
      Disjoint (M '' rootLens c ∪ cutUnion (rootLensCuts M c)) (S.side x) ∧
      ∀ γ ∈ T.cuts x, Disjoint (M '' rootLens c ∪ cutUnion (rootLensCuts M c)) (cutInterior γ)) :
    (rootLensCuts M c ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) ∧
    ∀ z ∈ M '' rootLens c,
      connectedComponentIn (remainder P (rootLensCuts M c ∪ T.positiveCuts)) z = M '' rootLens c := by
  let K := M '' rootLens c ∪ cutUnion (rootLensCuts M c)
  have hav := S.avoid_positiveCuts K hfirst
  have hR : ∀ γ ∈ rootLensCuts M c, ∀ η ∈ T.positiveCuts,
      Disjoint (cutInterior γ) (cutInterior η) := by
    intro γ hγ η hη
    apply (hav η hη).mono_left
    intro w hw
    exact Or.inr (mem_iUnion₂.mpr ⟨γ,hγ,hw⟩)
  have hroot : (rootLensCuts M c).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) := by
    intro γ hγ η hη hne
    obtain ⟨u,rfl⟩ := hγ
    obtain ⟨v,rfl⟩ := hη
    cases u <;> cases v
    · exact (hne rfl).elim
    · exact H.2.1.symm
    · exact H.2.1
    · exact (hne rfl).elim
  refine ⟨?_,H.component_after_addition (fun γ hγ => (hav γ hγ).mono_left (fun _ h => Or.inl h))⟩
  intro γ hγ η hη hne
  rcases hγ with hγ|hγ <;> rcases hη with hη|hη
  · exact hroot hγ hη hne
  · exact hR γ hγ η hη
  · exact (hR η hη γ hγ).symm
  · exact S.pairwise_positive hγ hη hne

end
end Mo510489
