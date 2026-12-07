import Mo510489.BishopGapDiskOrder
import Mo510489.BishopCoherentStops

/-! # Simultaneous cuts at incomparable centers of a rooted medial tree -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

noncomputable section

/-- Other members of the antichain remain on the root side when a center is
deleted. This definition applies to arbitrary subsets of the medial axis. -/
def RootFacingMedialAntichain (P : Set Plane) (root : Plane) (S : Set Plane) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → j ∈ connectedComponentIn (medialAxis P \ {i}) root

/-- Retain the center's chosen pole and the complete gap indexing of its
family, including the endpoints and which side of the geodesic is used. -/
def IsDirectedMedialStopFamily {P : Set Plane} (hp : JordanPolygon P)
    {root c : Plane} (hc : c ∈ medialAxis P) (hr : root ∈ medialAxis P \ {c})
    (hproper : P ≠ univ) (α : ℝ) (F : Set Curve) : Prop :=
  IsMedialStopFamily P c α F ∧
    ∃ q ∈ medialNearArc hp hc hr hproper,
      let G := boundedContactGaps (diskPoleCoordinate c q '' medialContacts P c)
      ∃ σ : G → Curve, F = range σ ∧
        ∀ i, cutInterior (σ i) ⊆ stopGapCap c q i.val ∧
          (∃ a ∈ medialContacts P c, ∃ b ∈ medialContacts P c,
            diskPoleCoordinate c q a = i.val.1 ∧ diskPoleCoordinate c q b = i.val.2 ∧
              ({σ i 0, σ i 1} : Set Plane) = {a,b}) ∧
          cutInterior (σ i) = cutInterior (planeBentCrosscut
            (Complex.orthonormalBasisOneI.repr.symm c) (Complex.orthonormalBasisOneI.repr.symm q)
            i.val.1 i.val.2 α)

theorem exists_directed_medialStopFamily {P : Set Plane} (hp : JordanPolygon P)
    {root c : Plane} (hc : c ∈ medialAxis P) (hr : root ∈ medialAxis P \ {c})
    (hproper : P ≠ univ) {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ F, IsDirectedMedialStopFamily hp hc hr hproper α F := by
  classical
  obtain ⟨q,hq,hfin,hne,_⟩ :=
    exists_nonroot_stopGap_cuts hp hc hr hproper hα hαπ
  let G := boundedContactGaps (diskPoleCoordinate c q '' medialContacts P c)
  let : Finite G := hfin.to_subtype
  obtain ⟨j,hj⟩ := hne
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp hc hr hproper
  obtain ⟨⟨a,_,he⟩,_⟩ := overlapNearArc_spec hp.1 hproper hc v
  have hq' := hq
  rw [← hv,he] at hq'
  have hqc := connectedComponentIn_subset _ _ hq'
  choose σ hcut hcert hend hball hcap hstrip himg using fun i : G =>
    exists_normalized_stopGap_cut_with_image hp.1 hproper hc.1 hqc.1 hqc.2 hα hαπ i.property
  refine ⟨range σ,⟨finite_range _,⟨σ ⟨j,hj⟩,mem_range_self _⟩,?_,?_⟩,
    q,hq,σ,rfl,fun i => ⟨hcap i,hend i,himg i⟩⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨a,ha,b,hb,_,_,he⟩ := hend i
    have hends : ({σ i 0, σ i 1} : Set Plane) ⊆ medialContacts P c := by
      rw [he]
      exact insert_subset ha (singleton_subset_iff.mpr hb)
    exact ⟨hcut i,hcert i,hends (mem_insert _ _),hends (mem_insert_of_mem _ rfl),hball i⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    exact disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp (disjoint_boundedContactGaps i.property j.property
        (fun h => hne (congrArg σ (Subtype.ext h)))) (hstrip i hi) (hstrip j hj)

/-- Directed families at incomparable centers are mutually disjoint for any
selection of curves satisfying the individual gap certificates. -/
theorem disjoint_cuts_of_directed_medialStopFamilies {P : Set Plane} (hp : JordanPolygon P)
    {root x y : Plane} (hr : root ∈ medialAxis P) (hx : x ∈ medialAxis P \ {root})
    (hy : y ∈ medialAxis P \ {root}) (hproper : P ≠ univ) (hne : x ≠ y)
    (hxy : y ∈ connectedComponentIn (medialAxis P \ {x}) root)
    (hyx : x ∈ connectedComponentIn (medialAxis P \ {y}) root)
    {α β : ℝ} {F G : Set Curve}
    (hF : IsDirectedMedialStopFamily hp hx.1 ⟨hr,fun he => hx.2 he.symm⟩ hproper α F)
    (hG : IsDirectedMedialStopFamily hp hy.1 ⟨hr,fun he => hy.2 he.symm⟩ hproper β G) :
    ∀ σ ∈ F, ∀ τ ∈ G, Disjoint (cutInterior σ) (cutInterior τ) := by
  obtain ⟨_,q,hq,σ,rfl,hσ⟩ := hF
  obtain ⟨_,s,hs,τ,rfl,hτ⟩ := hG
  have h₁ := (medialNearArc_eq_iff_puncturedMedialComponent hp hx.1
    ⟨hr,fun he => hx.2 he.symm⟩ ⟨hy.1,hne.symm⟩ hproper).mpr hxy
  have h₂ := (medialNearArc_eq_iff_puncturedMedialComponent hp hy.1
    ⟨hr,fun he => hy.2 he.symm⟩ ⟨hx.1,hne⟩ hproper).mpr hyx
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact (disjoint_stopGapCaps_of_mutual_nearArcs hp hx.1 hy.1 hne hproper
    (h₁ ▸ hq) (h₂ ▸ hs) i.property j.property).mono (hσ i).1 (hτ j).1

/-- Choose one complete family per antichain center. All cuts chosen at two
different centers have disjoint interiors, and so do all distinct curves in
the entire union. The antichain may be infinite. -/
theorem exists_pairwise_disjoint_medialAntichain_cuts {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ) {S : Set Plane}
    (hS : S ⊆ medialAxis P \ {root}) (hanti : RootFacingMedialAntichain P root S)
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ F : S → Set Curve,
      (∀ i, IsDirectedMedialStopFamily hp (hS i.property).1
        ⟨hr,fun he => (hS i.property).2 he.symm⟩ hproper α (F i)) ∧
      (∀ i j, i ≠ j → ∀ σ ∈ F i, ∀ τ ∈ F j, Disjoint (cutInterior σ) (cutInterior τ)) ∧
      (⋃ i, F i).Pairwise (fun σ τ => Disjoint (cutInterior σ) (cutInterior τ)) := by
  classical
  have hex (i : S) := exists_directed_medialStopFamily hp (hS i.property).1
    ⟨hr,fun he => (hS i.property).2 he.symm⟩ hproper hα hαπ
  choose F hF using hex
  have hcross (i j : S) (hne : i ≠ j) :=
    disjoint_cuts_of_directed_medialStopFamilies hp hr (hS i.property) (hS j.property) hproper
      (fun he => hne (Subtype.ext he))
      (hanti i i.property j j.property (fun he => hne (Subtype.ext he)))
      (hanti j j.property i i.property (fun he => hne (Subtype.ext he.symm))) (hF i) (hF j)
  refine ⟨F,hF,hcross,?_⟩
  intro σ hσ τ hτ hne
  obtain ⟨i,hi⟩ := mem_iUnion.mp hσ
  obtain ⟨j,hj⟩ := mem_iUnion.mp hτ
  by_cases he : i = j
  · subst j
    exact (hF i).1.2.2.2 hi hj hne
  · exact hcross i j he σ hi τ hj

end

end Mo510489
