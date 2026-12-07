import Mo510489.BishopFirstGeneration
import Mo510489.BishopFirstStopFinite
import Mo510489.BishopAntichainCuts

/-! # A finite generation of disjoint cuts selected at an arbitrary medial root -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 (Plane Curve)

noncomputable section

def medialBranchOf {P : Set Plane} {x : Plane} (z : ↥(medialAxis P \ {x})) :
    ↥(medialBranches P x) := ⟨connectedComponentIn (medialAxis P \ {x}) z.val,⟨z,rfl⟩⟩

def rootStopGeneration {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (Q : ↥(medialBranches P x) → Plane)
    (κ : ℝ) : Set ↥(medialAxis P \ {x}) :=
  {z | z ∈ medialFirstAngleCenters hp hx hproper
    (Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))) κ x}

private theorem branchOf_eq_of_mem {P : Set Plane} {x : Plane} {B : ↥(medialBranches P x)}
    {c : ↥(medialAxis P \ {x})} (hc : c.val ∈ B.val) : medialBranchOf c = B := by
  obtain ⟨y,hy⟩ := B.property
  change connectedComponentIn (medialAxis P \ {x}) y.val = B.val at hy
  apply Subtype.ext
  exact (connectedComponentIn_eq (hy.symm ▸ hc)).symm.trans hy

theorem finite_rootStopGeneration {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (Q : ↥(medialBranches P x) → Plane)
    (κ : ℝ) : (rootStopGeneration hp hx hproper Q κ).Finite := by
  have := (hp.finite_medialBranches hx).to_subtype
  apply (finite_iUnion fun B : ↥(medialBranches P x) =>
    hp.finite_medialFirstAngleCenters hx hproper (Complex.orthonormalBasisOneI.repr.symm (Q B)) κ hx).subset
  intro c hc
  exact mem_iUnion.mpr ⟨medialBranchOf c,hc⟩

theorem antichain_rootStopGeneration {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (Q : ↥(medialBranches P x) → Plane)
    (κ : ℝ) : RootFacingMedialAntichain P x (Subtype.val '' rootStopGeneration hp hx hproper Q κ) := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hne
  by_cases he : medialBranchOf i = medialBranchOf j
  · simp only [rootStopGeneration,mem_ofPred_eq] at hi hj
    rw [he] at hi
    exact (distinct_firstAngleCenters_on_base_side hi hj (fun h => hne (congrArg Subtype.val h))).2
  · apply hp.opposite_branch_in_ancestor_component hx i.property j.property
    exact fun h => he (Subtype.ext (connectedComponentIn_eq h))

/-- A complete first generation for all branches at once. Each branch has a
single pole. Every point beyond the angular threshold is reached by a simple
medial path that first meets one of the selected centers; all selected cuts,
including cuts belonging to distinct centers or branches, are disjoint inside. -/
theorem JordanPolygon.exists_finite_first_stop_generation {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) :
    ∃ Q : ↥(medialBranches P x) → Plane, (∀ B, IsBranchStopPole P x B.val (Q B)) ∧
    ∀ κ α : ℝ, 0 < κ → 0 < α → α < Real.pi / 2 →
      let S := Subtype.val '' rootStopGeneration hp hx hproper Q κ
      S.Finite ∧ RootFacingMedialAntichain P x S ∧
      (∀ c ∈ S, ContactChordStep P κ 96 x c) ∧
      (∃ F : S → Set Curve, (∀ c : S, IsMedialStopFamily P c.val α (F c)) ∧
        (⋃ c, F c).Finite ∧ (⋃ c, F c).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η))) ∧
      ∀ z : ↥(medialAxis P \ {x}),
        let q := Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))
        κ ≤ rootFarArcSineMax hp hx hproper q z → ∃ c ∈ S, c ∈ (medialBranchOf z).val ∧
          MedialFirstHitPath hp hx hproper q κ z.val c := by
  classical
  choose a ha b hb hab Q hQ hbound hhit using
    fun B : ↥(medialBranches P x) => hp.exists_centers_hitting_branch_superlevels hx hproper B.property
  refine ⟨Q,hQ,?_⟩
  intro κ α hκ hα hαπ S
  have hfin : S.Finite := (finite_rootStopGeneration hp hx hproper Q κ).image _
  have hanti := antichain_rootStopGeneration hp hx hproper Q κ
  have haxis : S ⊆ medialAxis P \ {x} := by rintro _ ⟨c,_,rfl⟩; exact c.property
  obtain ⟨F,hF,_,hpair⟩ := exists_pairwise_disjoint_medialAntichain_cuts hp hx hproper haxis hanti hα hαπ
  have := hfin.to_subtype
  refine ⟨hfin,hanti,?_,⟨F,fun c => (hF c).1,finite_iUnion (fun c => (hF c).1.1),hpair⟩,?_⟩
  · rintro _ ⟨c,hc,rfl⟩
    let B := medialBranchOf c
    have hd := hbound B c (mem_connectedComponentIn c.property)
    change c ∈ medialFirstAngleCenters hp hx hproper (Complex.orthonormalBasisOneI.repr.symm (Q B)) κ x at hc
    rw [hc.1] at hd
    exact ⟨a B,ha B,b B,hb B,hab B,hd⟩
  · intro z q hhigh
    let B := medialBranchOf z
    obtain ⟨c,hc,hfirst,hpath⟩ := hhit B κ hκ z (mem_connectedComponentIn z.property) hhigh
    refine ⟨c.val,⟨c,?_,rfl⟩,hc,hpath⟩
    change c ∈ medialFirstAngleCenters hp hx hproper (Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf c))) κ x
    rw [branchOf_eq_of_mem (B := B) hc]
    exact hfirst

end
end Mo510489
