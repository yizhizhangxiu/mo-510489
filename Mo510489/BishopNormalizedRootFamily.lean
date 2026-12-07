import Mo510489.BishopRootNormalization

/-! Assemble normalized root edges with the *unchanged* positive-depth cuts.
Candidate source, not yet kernel-checked here. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
private noncomputable abbrev e₄ := Complex.orthonormalBasisOneI.repr

/-- Replacing the two root edges by equal-interior representatives preserves
exactly the full removed set. This lemma does not require a parametrization
identity or any assumption on the additional family A. -/
theorem rootReplacement_remainder_eq₄ {P : Set Plane} {c : ℝ} {M : Plane → Plane}
    {σ : Bool → Curve} {A : Set Curve}
    (hσ : ∀ u, cutInterior (σ u) = cutInterior (M ∘ rootLensArc c u)) :
    remainder P (range σ ∪ A) = remainder P (rootLensCuts M c ∪ A) := by
  have hU : cutUnion (range σ ∪ A) = cutUnion (rootLensCuts M c ∪ A) := by
    ext w
    constructor
    · intro hw
      obtain ⟨γ,hγ,hwγ⟩ := mem_iUnion₂.mp hw
      rcases hγ with hγ|hγ
      · obtain ⟨u,rfl⟩ := hγ
        exact mem_iUnion₂.mpr ⟨M ∘ rootLensArc c u,Or.inl (mem_range_self u),by rwa [← hσ u]⟩
      · exact mem_iUnion₂.mpr ⟨γ,Or.inr hγ,hwγ⟩
    · intro hw
      obtain ⟨γ,hγ,hwγ⟩ := mem_iUnion₂.mp hw
      rcases hγ with hγ|hγ
      · obtain ⟨u,rfl⟩ := hγ
        exact mem_iUnion₂.mpr ⟨σ u,Or.inl (mem_range_self u),by rwa [hσ u]⟩
      · exact mem_iUnion₂.mpr ⟨γ,Or.inr hγ,hwγ⟩
  change P \ cutUnion (range σ ∪ A) = P \ cutUnion (rootLensCuts M c ∪ A)
  rw [hU]

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- All data needed for the root part of the final polygonal reduction,
including exact equality of remainders and uniform root disk model. -/
theorem RegularMedialStoppingTree.normalized_root_family₄
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {A B : Plane} (hAB : A ≠ B)
    (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm T.root.val)) (e₄.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm T.root.val)) (e₄.symm A*I) t I
    ∃ σ : Bool → Curve,
      (∀ u, IsCrosscut P (σ u) ∧ Nonempty (NormalizedCut P (σ u) (Real.pi^2/(2*α)) (Real.sin α)) ∧
        cutInterior (σ u) = cutInterior (M ∘ rootLensArc c u)) ∧
      (range σ).Finite ∧
      (∀ γ ∈ range σ ∪ T.positiveCuts, IsCrosscut P γ ∧
        Nonempty (NormalizedCut P γ (Real.pi^2/(2*α)) (Real.sin α))) ∧
      (range σ ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) ∧
      LocallyFinite (fun γ : ↥(range σ ∪ T.positiveCuts) => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) ∧
      remainder P (range σ ∪ T.positiveCuts) = remainder P (rootLensCuts M c ∪ T.positiveCuts) ∧
      (∀ z ∈ M '' rootLens c,
        connectedComponentIn (remainder P (range σ ∪ T.positiveCuts)) z = M '' rootLens c) ∧
      ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0), 0 < L ∧ 0 < J ∧ LipschitzWith L F ∧
        LipschitzWith J F.symm ∧ L*J ≤ D ∧ F '' ball 0 1 = M '' rootLens c := by
  intro c M
  classical
  have hA : A ∈ medialContacts P T.root.val := by rw [hpair]; simp
  have hB : B ∈ medialContacts P T.root.val := by rw [hpair]; simp
  have hr := clearance_pos hp.1 hproper T.root.property.1
  have hex (u : Bool) := exists_normalized_rootLens_edge₄ hα hαπ hr hA hB hAB H u
  choose σ hσ hnorm him using hex
  have hfin : (range σ).Finite := finite_range _
  let S := T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap
  let K := M '' rootLens c ∪ cutUnion (rootLensCuts M c)
  have hav : ∀ γ ∈ T.positiveCuts, Disjoint K (cutInterior γ) :=
    S.avoid_positiveCuts K (fun y hy => T.first_root_protection₃ hlo hhi hα hαπ hgap hAB hpair H y hy)
  have hR : ∀ γ ∈ range σ, ∀ η ∈ T.positiveCuts, Disjoint (cutInterior γ) (cutInterior η) := by
    rintro γ ⟨u,rfl⟩ η hη
    rw [him u]
    apply (hav η hη).mono_left
    intro w hw
    exact Or.inr (mem_iUnion₂.mpr ⟨M ∘ rootLensArc c u,mem_range_self u,hw⟩)
  have hroot : (range σ).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) := by
    intro γ hγ η hη hne
    obtain ⟨u,rfl⟩ := hγ
    obtain ⟨v,rfl⟩ := hη
    rw [him u,him v]
    cases u <;> cases v
    · exact (hne rfl).elim
    · exact H.2.1.symm
    · exact H.2.1
    · exact (hne rfl).elim
  have hdis : (range σ ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) := by
    intro γ hγ η hη hne
    rcases hγ with hγ|hγ <;> rcases hη with hη|hη
    · exact hroot hγ hη hne
    · exact hR γ hγ η hη
    · exact (hR η hη γ hγ).symm
    · exact S.pairwise_positive hγ hη hne
  have he := rootReplacement_remainder_eq₄ (P := P) (A := T.positiveCuts) (M := M) (c := c) him
  have hcomp := (T.rootLens_all_levels₃ hlo hhi hα hαπ hgap hAB hpair H).2
  refine ⟨σ,fun u => ⟨hσ u,hnorm u,him u⟩,hfin,?_,hdis,T.locallyFinite_add_root (range σ) hfin,he,?_,?_⟩
  · intro γ hγ
    rcases hγ with hγ|hγ
    · obtain ⟨u,rfl⟩ := hγ
      exact ⟨hσ u,hnorm u⟩
    · exact T.positiveCuts_spec hγ
  · intro z hz
    rw [he]
    exact hcomp z hz
  · exact H.2.2.2.2.2

/-- Select the compatible root and its normalized representatives with a
single distortion constant chosen before the polygon and stopping tree. -/
theorem exists_normalized_compatible_root_family₄ {α : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi : ℝ}
      (T : RegularMedialStoppingTree hp hproper lo hi α)
      (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hgap : hi ≤ Real.sin α),
      ∃ A B : Plane, A ≠ B ∧ medialContacts P T.root.val = {A,B} ∧ ∃ t : ℝ,
      let c := Real.tan α/2
      let M := fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm T.root.val)) (e₄.symm A*I) t I
      IsRootLensComponentFor P c T.root.val A B D M ∧ ∃ σ : Bool → Curve,
        (∀ u, IsCrosscut P (σ u) ∧ Nonempty (NormalizedCut P (σ u) (Real.pi^2/(2*α)) (Real.sin α)) ∧
          cutInterior (σ u) = cutInterior (M ∘ rootLensArc c u)) ∧
        (range σ).Finite ∧
        (∀ γ ∈ range σ ∪ T.positiveCuts, IsCrosscut P γ ∧
          Nonempty (NormalizedCut P γ (Real.pi^2/(2*α)) (Real.sin α))) ∧
        (range σ ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) ∧
        LocallyFinite (fun γ : ↥(range σ ∪ T.positiveCuts) => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) ∧
        remainder P (range σ ∪ T.positiveCuts) = remainder P (rootLensCuts M c ∪ T.positiveCuts) ∧
        (∀ z ∈ M '' rootLens c,
          connectedComponentIn (remainder P (range σ ∪ T.positiveCuts)) z = M '' rootLens c) ∧
        ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0), 0 < L ∧ 0 < J ∧ LipschitzWith L F ∧
          LipschitzWith J F.symm ∧ L*J ≤ D ∧ F '' ball 0 1 = M '' rootLens c := by
  obtain ⟨D,hD,hroot⟩ := exists_compatible_rootLens₃ hα hαπ
  refine ⟨D,hD,?_⟩
  intro P hp hproper lo hi T hlo hhi hgap
  obtain ⟨A,B,hAB,hpair,t,H,_,_⟩ := hroot T hlo hhi hgap
  exact ⟨A,B,hAB,hpair,t,H,T.normalized_root_family₄ hlo hhi hα hαπ hgap hAB hpair H⟩

end
end Mo510489
