import Mo510489.BishopPathChainFiniteness
import Mo510489.BishopCutLocalFiniteness

/-! # The locally finite family of cuts on the actual outward stopping tree -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 (Plane Curve)

noncomputable section

/-- The centers at positive depths. The type keeps the direction from the
original root available for the cut certificates. -/
def activeStopCenters (P : Set Plane) (child : Plane → Set Plane) (r : Plane) :
    Set ↥(medialAxis P \ {r}) := {c | ∃ n, c.val ∈ medialStopLevel child r (n+1)}

/-- Take the same directed curves on every level. Distinct centers are
indexed only once in the union. -/
theorem locallyFinite_activeStopCuts {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ)
    {r : Plane} (hr : r ∈ medialAxis P) (child : Plane → Set Plane) {α : ℝ}
    (F : ↥(medialAxis P \ {r}) → Set Curve)
    (hF : ∀ c, IsDirectedMedialStopFamily hp c.property.1
      ⟨hr,fun he => c.property.2 he.symm⟩ hproper α (F c))
    (hloc : LocallyFinite (fun c : {x : medialAxis P | x.val ∈ ⋃ n, medialStopLevel child r n} =>
      ({c.val} : Set (medialAxis P)))) :
    LocallyFinite (fun γ : ↥(⋃ c ∈ activeStopCenters P child r, F c) =>
      (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) := by
  classical
  let S := activeStopCenters P child r
  let embed (c : S) : {x : medialAxis P | x.val ∈ ⋃ n, medialStopLevel child r n} :=
    ⟨⟨c.val.val,c.val.property.1⟩,by
      obtain ⟨n,hn⟩ := c.property
      exact mem_iUnion.mpr ⟨n+1,hn⟩⟩
  have hinj : Function.Injective embed := fun _ _ he => Subtype.ext (Subtype.ext
    (congrArg (fun c => c.val.val) he))
  let pick (c : S) (γ : F c.val) : Curve := γ.val
  let (c : S) : Finite ↥(F c.val) := (hF c.val).1.1.to_subtype
  have h := hp.locallyFinite_supported_medial_cuts hproper (fun c : S => (embed c).val)
    (hloc.comp_injective hinj) pick (fun c γ =>
      ((hF c.val).1.2.2.1 γ.val γ.property).2.2.2.2.trans ball_subset_closedBall)
  let flatten (v : Σ c : S, ↥(F c.val)) : ↥(⋃ c ∈ S, F c) :=
    ⟨v.2.val,mem_iUnion₂.mpr ⟨v.1.val,v.1.property,v.2.property⟩⟩
  apply LocallyFinite.of_comp_surjective (f := fun γ : ↥(⋃ c ∈ S, F c) =>
    (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) (g := flatten) _ h
  rintro ⟨γ,hγ⟩
  obtain ⟨c,hc,hγ⟩ := mem_iUnion₂.mp hγ
  exact ⟨⟨⟨c,hc⟩,⟨γ,hγ⟩⟩,rfl⟩

/-- A single choice of actual normalized crosscuts serves every generation.
Local finiteness holds for their full union. Pairwise disjointness is proved
on every antichain of centers, including each individual generation. -/
theorem JordanPolygon.exists_locallyFinite_angular_stop_family {P : Set Plane} (hp : JordanPolygon P)
    {r : Plane} (hr : r ∈ medialAxis P) (hproper : P ≠ univ) {κ α : ℝ}
    (hκ : 0 < κ) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ (Q : (x : medialAxis P) → ↥(medialBranches P x.val) → Plane) (child : Plane → Set Plane)
      (F : ↥(medialAxis P \ {r}) → Set Curve),
      (∀ (x : medialAxis P) (B), IsBranchStopPole P x.val B.val (Q x B)) ∧
      (∀ x : medialAxis P, (child x.val).Finite ∧
        (∀ c ∈ child x.val, OutwardMedialStep P r x.val c ∧ ContactChordStep P κ 96 x.val c ∧
          c ∈ Subtype.val '' rootStopGeneration hp x.property hproper (Q x) κ) ∧
        ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P r x.val z.val →
          let q := Complex.orthonormalBasisOneI.repr.symm (Q x (medialBranchOf z))
          κ ≤ rootFarArcSineMax hp x.property hproper q z →
          ∃ c ∈ child x.val, MedialFirstHitPath hp x.property hproper q κ z.val c) ∧
      (∀ n, (medialStopLevel child r n).Finite ∧ medialStopLevel child r n ⊆ medialAxis P ∧
        RootFacingMedialAntichain P r (medialStopLevel child r n)) ∧
      (∀ n c, c ∈ medialStopLevel child r (n+1) → ∃ u ∈ activeStopCenters P child r, u.val = c) ∧
      (∀ c, IsDirectedMedialStopFamily hp c.property.1
        ⟨hr,fun he => c.property.2 he.symm⟩ hproper α (F c)) ∧
      (∀ S : Set ↥(medialAxis P \ {r}), RootFacingMedialAntichain P r (Subtype.val '' S) →
        (⋃ c ∈ S, F c).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η))) ∧
      LocallyFinite (fun γ : ↥(⋃ c ∈ activeStopCenters P child r, F c) =>
        (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) := by
  classical
  obtain ⟨Q,child,hQ,hchild,hlevel,_,hloc⟩ := hp.exists_locallyFinite_outward_stop_recursion hr hproper hκ
  obtain ⟨F,hF,hdis⟩ := hp.exists_common_directed_cut_choice hr hproper hα hαπ
  refine ⟨Q,child,F,hQ,fun x => ⟨(hchild x).1,(hchild x).2.2⟩,hlevel,?_,hF,hdis,?_⟩
  · intro n c hc
    obtain ⟨p,hp₀,hcp⟩ := mem_iUnion₂.mp hc
    have hs := ((hchild ⟨p,(hlevel n).2.1 hp₀⟩).2.2.1 c hcp).1
    exact ⟨⟨c,hs.1.1,hs.child_ne_root hr⟩,⟨n,hc⟩,rfl⟩
  · exact locallyFinite_activeStopCuts hp hproper hr child F hF hloc

end
end Mo510489
