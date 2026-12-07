import Mo510489.BishopRootGlobalSides

/-! R11: exclude all nonincident cuts from initial root shells. Then classify
all actual remainder components as the root lens or certified crescents. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- Root shell avoidance of ALL positive cuts, by first-generation
avoidance plus the already verified propagation certificate. -/
theorem RegularMedialStoppingTree.rootBranch_shell_subset_remainder₁₁
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I))
    {z : T.StopNode} (u : Bool)
    (L : SignedGapChart₂ hp hproper T.root.property z.property α
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I ∘ rootLensArc (Real.tan α/2) u)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
    T.rootBranchShell₁₀ hα hαπ L ⊆ remainder P (rootLensCuts M c ∪ T.positiveCuts) := by
  intro c M
  let Q := T.rootBranchShell₁₀ hα hαπ L
  let W := L.toOpenCutSide hα hαπ
  let S := T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap
  have hQW : Q ⊆ W.outward := fun _ h => h.1
  have hfirst (y : T.StopNode) (hy : y.val ∈ medialStopLevel T.child T.root.val 1) :
      Disjoint Q (S.side y) ∧ ∀ τ ∈ T.cuts y, Disjoint Q (cutInterior τ) := by
    have hyc : y.val ∈ T.child T.root.val := by rwa [medialStopLevel_one₃] at hy
    have hya := T.first_child_active₁₀ hyc
    by_cases hbranch : y.val ∈ connectedComponentIn (medialAxis P \ {T.root.val}) z.val
    · let i : T.RootBranchChild₁₀ z := ⟨y,hyc,hbranch⟩
      let N := T.rootBranchChildNode₁₀ hα hαπ i
      have havoid (p : Plane) (hpQ : p ∈ Q) : p ∉ (N.chart.toOpenCutSide hα hαπ).outward ∪ cutInterior N.σ := by
        intro he
        exact hpQ.2 (mem_iUnion.mpr ⟨i,he⟩)
      constructor
      · apply disjoint_left.mpr
        intro p hpQ hpS
        change p ∈ T.actualSide₃ hα hαπ y at hpS
        rw [T.actualSide_active₃ hα hαπ hya] at hpS
        exact havoid p hpQ (Or.inl hpS)
      · intro τ hτ
        obtain ⟨κ,_,huniq⟩ := T.unique_cut_at_active hya
        rw [(huniq τ hτ).trans (huniq N.σ N.σmem).symm]
        exact disjoint_left.mpr (fun p hpQ hpC => havoid p hpQ (Or.inr hpC))
    · obtain ⟨v,N,hN⟩ := T.exists_root_branch_chart₁₀ hα hαπ hAB hpair H y
      let i : T.RootBranchChild₁₀ y := ⟨y,hyc,mem_connectedComponentIn y.property⟩
      have hdis := T.rootBranch_sides_disjoint₁₁ hα hαπ hAB hpair H hbranch u v L N
      have hnest := T.rootBranch_edge_nested₁₀ N hN (H.1 v).1 i hlo hhi hα hαπ hgap
      have hcuts := (T.rootBranch_edge_geometry₁₀ N hN i hlo hhi hα hαπ hgap).2
      exact ⟨hdis.mono hQW hnest,fun τ hτ => hdis.mono hQW (hcuts τ hτ)⟩
  have hpositive := S.avoid_positiveCuts Q hfirst
  have hroot := T.rootBranch_protected₁₁ hα hαπ hAB hpair H L
  intro p hpQ
  have hpP : p ∈ P \ cutInterior (M ∘ rootLensArc c u) := W.partition ▸ Or.inl (hQW hpQ)
  refine ⟨hpP.1,?_⟩
  intro h
  obtain ⟨γ,hγ,hpγ⟩ := mem_iUnion₂.mp h
  rcases hγ with hγ|hγ
  · exact disjoint_left.mp hroot (Or.inr (mem_iUnion₂.mpr ⟨γ,hγ,hpγ⟩)) (hQW hpQ)
  · exact disjoint_left.mp (hpositive γ hγ) hpQ hpγ

/-- A remainder point not in any active positive side belongs to the
initial shell of its root branch, if it is outside the lens. -/
theorem RegularMedialStoppingTree.rootBranch_remainder_covered₁₁
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
    ∀ p ∈ remainder P (rootLensCuts M c ∪ T.positiveCuts), p ∉ M '' rootLens c →
      (¬ ∃ x ∈ activeStopCenters P T.child T.root.val, p ∈ T.actualSide₃ hα hαπ x) →
      ∃ z : T.StopNode, ∃ u : Bool, ∃ L : SignedGapChart₂ hp hproper T.root.property z.property α (M ∘ rootLensArc c u),
        L.pole = T.pole T.root (medialBranchOf z) ∧ p ∈ T.rootBranchShell₁₀ hα hαπ L := by
  intro c M p hpR hn hpos
  have hpR₀ : p ∈ remainder P (rootLensCuts M c) := ⟨hpR.1,fun h => by
    obtain ⟨γ,hγ,hpγ⟩ := mem_iUnion₂.mp h
    exact hpR.2 (mem_iUnion₂.mpr ⟨γ,Or.inl hγ,hpγ⟩)⟩
  obtain ⟨z,u,L,hL,hpW⟩ := T.rootBranch_cover₁₁ hα hαπ hAB hpair H p hpR₀ hn
  refine ⟨z,u,L,hL,hpW,?_⟩
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  let N := T.rootBranchChildNode₁₀ hα hαπ i
  have hia := T.first_child_active₁₀ i.property.1
  rcases hi with hi|hi
  · apply hpos
    refine ⟨i.val,hia,?_⟩
    rw [T.actualSide_active₃ hα hαπ hia]
    exact hi
  · exact hpR.2 (mem_iUnion₂.mpr ⟨N.σ,Or.inr (mem_iUnion₂.mpr ⟨i.val,hia,N.σmem⟩),hi⟩)

/-- All components outside the root lens are actual crescents, with the
same constants as R9 and R10. No global topology premises remain. -/
theorem RegularMedialStoppingTree.nonlens_remainder_crescent₁₁
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ))
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
    let R := remainder P (rootLensCuts M c ∪ T.positiveCuts)
    ∀ p ∈ R, p ∉ M '' rootLens c →
      HasCircularCrescentChart (capAngleParameter₅ α) (capAngleParameter₅ (α-η)) K (connectedComponentIn R p) := by
  intro c M R p hpR hn
  by_cases hpos : ∃ x ∈ activeStopCenters P T.child T.root.val, p ∈ T.actualSide₃ hα hαπ x
  · exact T.positive_remainder_crescent₉ hlo hhi hα hαπ hgap hsmall hη hηlo hηα K hK₁ hK₂ hK₃ hAB hpair H p hpR hpos
  · obtain ⟨z,u,L,hL,hpQ⟩ := T.rootBranch_remainder_covered₁₁ hα hαπ hAB hpair H p hpR hn hpos
    let Q := T.rootBranchShell₁₀ hα hαπ L
    have hQR : Q ⊆ R := T.rootBranch_shell_subset_remainder₁₁ hlo hhi hα hαπ hgap hAB hpair H u L
    have hchart := T.rootBranch_has_crescent₁₀ hlo hhi hα hαπ hgap hsmall hη hηlo hηα L hL K hK₁ hK₂ hK₃
    obtain ⟨D',_,hmodel⟩ := exists_rootBranch_disk_models₁₀ hα hαπ hη hηα K
    obtain ⟨F,l,k,_,_,_,_,_,hF⟩ := hmodel Q (hp.2.1.subset (hQR.trans (fun _ h => h.1))) hchart
    have hR₀ : R ⊆ P \ cutInterior (M ∘ rootLensArc c u) := by
      intro q hq
      exact ⟨hq.1,fun h => hq.2 (mem_iUnion₂.mpr ⟨_,Or.inl (mem_range_self u),h⟩)⟩
    have hRi (i : T.RootBranchChild₁₀ z) : R ⊆ P \ cutInterior (T.rootBranchChildNode₁₀ hα hαπ i).σ := by
      intro q hq
      exact ⟨hq.1,fun h => hq.2 (mem_iUnion₂.mpr ⟨_,Or.inr (mem_iUnion₂.mpr ⟨i.val,T.first_child_active₁₀ i.property.1,
        (T.rootBranchChildNode₁₀ hα hαπ i).σmem⟩),h⟩)⟩
    have he := T.rootBranch_component_of_model₁₀ hα hαπ L hR₀ hRi hQR ⟨F,hF⟩ hpQ
    rw [he]
    exact hchart

end
end Mo510489
