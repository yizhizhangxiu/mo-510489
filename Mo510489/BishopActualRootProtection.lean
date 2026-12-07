import Mo510489.BishopActualStopCertificate

/-! Protect the existing explicit root lens without constructing root
outward-side certificates. Each point of the lens and its two cuts
can reach the safe pole while avoiding the actual first child cut. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₃ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- The actual first level is exactly the child set of the root. -/
theorem medialStopLevel_one₃ (child : Plane → Set Plane) (r : Plane) :
    medialStopLevel child r 1 = child r := by
  ext x
  simp [medialStopLevel]

/-- The two endpoints of the root have one of the two orders in the
actual branch chart. No choice of endpoint orientation is needed. -/
theorem root_contact_order₃ {x s A B : Plane} {a b : ℝ}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hAs : A ≠ s) (hBs : B ≠ s) (hAB : A ≠ B)
    (hpair : medialContacts P x = {A,B})
    (him : signedSupportChart x s '' medialContacts P x = {(a:ℂ),(b:ℂ)}) :
    (signedSupportChart x s A = (a:ℂ) ∧ signedSupportChart x s B = (b:ℂ)) ∨
    (signedSupportChart x s A = (b:ℂ) ∧ signedSupportChart x s B = (a:ℂ)) := by
  let J := signedSupportChart x s
  have hA : J A ∈ ({(a:ℂ),(b:ℂ)} : Set ℂ) := him ▸ mem_image_of_mem J (hpair ▸ (by simp))
  have hB : J B ∈ ({(a:ℂ),(b:ℂ)} : Set ℂ) := him ▸ mem_image_of_mem J (hpair ▸ (by simp))
  have hn : J A ≠ J B := fun he => hAB (chart_inj_off₂ hr hs hAs hBs he)
  simp only [mem_insert_iff,mem_singleton_iff] at hA hB
  rcases hA with ha|ha <;> rcases hB with hb|hb
  · exact (hn (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hn (ha.trans hb.symm)).elim

/-- Root to first selected child: protect the root lens AND both boundary
cut interiors. This theorem uses the actual branch pole and actual
threshold, and the actual chosen side at the child. -/
theorem RegularMedialStoppingTree.first_root_protection₃
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {A B : Plane} (hAB : A ≠ B)
    (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₃.symm A*t-2*I*(e₃.symm A-e₃.symm T.root.val)) (e₃.symm A*I) t I))
    (y : T.StopNode) (hy : y.val ∈ medialStopLevel T.child T.root.val 1) :
    let M := fractionalLinearPlane (e₃.symm A*t-2*I*(e₃.symm A-e₃.symm T.root.val)) (e₃.symm A*I) t I
    let K := M '' rootLens (Real.tan α/2) ∪ cutUnion (rootLensCuts M (Real.tan α/2))
    Disjoint K (T.actualSide₃ hα hαπ y) ∧ ∀ τ ∈ T.cuts y, Disjoint K (cutInterior τ) := by
  intro M K
  let X := T.root
  have hyc : y.val ∈ T.child X.val := by rwa [medialStopLevel_one₃] at hy
  have hstep := ((T.child_spec X).2.1 y.val hyc).1
  let Y : ↥(medialAxis P \ {X.val}) := ⟨y.val,hstep.1⟩
  let s := T.pole X (medialBranchOf Y)
  have hs := T.pole_spec X (medialBranchOf Y)
  have hsafe := hs.2 Y (mem_connectedComponentIn Y.property)
  obtain ⟨m,hm,δ,hδ,hN,hL,hU,_,_⟩ := exists_medialNearArc_rotation hp X.property Y.property hproper
  obtain ⟨hab,_,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property Y.property hs.1
    (hs.notMem_closed_nearArc hp X.property hproper Y) ⟨A,B,hpair⟩ hm hδ hN hL hU
  let f := supportCircleRotation (e₃.symm X.val) m
  let a := (bishopMobius (e₃.symm X.val) (e₃.symm s) (f (-δ))).re
  let b := (bishopMobius (e₃.symm X.val) (e₃.symm s) (f δ)).re
  have hA : A ∈ medialContacts P X.val := by
    change A ∈ medialContacts P T.root.val
    rw [hpair]; simp
  have hB : B ∈ medialContacts P X.val := by
    change B ∈ medialContacts P T.root.val
    rw [hpair]; simp
  have hAs : A ≠ s := by
    intro he
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hA.1 (he.symm ▸ hs.1.2)
  have hBs : B ≠ s := by
    intro he
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hB.1 (he.symm ▸ hs.1.2)
  have hr := clearance_pos hp.1 hproper X.property.1
  have horder := root_contact_order₃ hr hs.1.1 hAs hBs hAB hpair hcontacts
  have hK : ∀ w ∈ K, w ∈ ball X.val (clearance P X.val) ∧
      orientedTopBarrier a b α (signedSupportChart X.val s w) ≤ 0 :=
    rootLens_actual_protected_barrier hα hαπ hab hA hB hr hs.1.1 hAs hBs horder H
  have hya : y ∈ activeStopCenters P T.child T.root.val := ⟨0,hy⟩
  let N := T.activeSignedNode₃ hα hαπ hya
  let Cside := N.chart.toOpenCutSide hα hαπ
  have hsp := N.chart.parent_pole_other_of_steps (hx := X.property) T.root.property hstep N.outward hs.1 hsafe hα hαπ
  have hτball := ((T.cuts_spec y).1.2.2.1 N.σ N.σmem).2.2.2.2
  have hchildF : ∀ w ∈ cutInterior N.σ, w ∈ ball X.val (clearance P X.val) →
      0 < orientedTopBarrier a b α (signedSupportChart X.val s w) := by
    intro w hw hb
    exact T.child_visible_below_top hlo hhi hα hαπ hgap X Y hyc m hm δ hδ hN N.σ N.σmem w hw
      (chart_ball_im₂ hs.1.1 hb)
  have hprotect : Disjoint K Cside.outward ∧ Disjoint K (cutInterior N.σ) :=
    Cside.protected_of_pole_access (K := K) hsp (by
      intro w hw
      obtain ⟨hwb,hFw⟩ := hK w hw
      obtain ⟨C,hC,hwC,hsC,hsub⟩ := signedPhysicalPoleAccess hr hs.1.1 hwb hab hα hαπ hFw
      refine ⟨C,hC,hwC,hsC,?_⟩
      intro v hv
      rcases hsub hv with rfl|⟨hvb,hFv⟩
      · exact ⟨hs.1.2,fun h => hsafe (ball_subset_closedBall (hτball h))⟩
      · exact ⟨ball_clearance_subset P X.val hvb,fun h => (hchildF v h hvb).not_ge hFv⟩)
  refine ⟨?_,?_⟩
  · rw [T.actualSide_active₃ hα hαπ hya]
    exact hprotect.1
  · intro τ hτ
    obtain ⟨σ,_,huniq⟩ := T.unique_cut_at_active hya
    rw [(huniq τ hτ).trans (huniq N.σ N.σmem).symm]
    exact hprotect.2

/-- Both requested targets on the existing actual cut family. Only the
original numerical threshold hypotheses and explicit root lens certificate
remain; no side, nesting, or root compatibility assumption. -/
theorem RegularMedialStoppingTree.rootLens_all_levels₃
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {A B : Plane} (hAB : A ≠ B)
    (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₃.symm A*t-2*I*(e₃.symm A-e₃.symm T.root.val)) (e₃.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₃.symm A*t-2*I*(e₃.symm A-e₃.symm T.root.val)) (e₃.symm A*I) t I
    (rootLensCuts M c ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) ∧
    ∀ z ∈ M '' rootLens c,
      connectedComponentIn (remainder P (rootLensCuts M c ∪ T.positiveCuts)) z = M '' rootLens c := by
  intro c M
  exact (T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap).rootLens_after_all_stops H
    (fun y hy => T.first_root_protection₃ hlo hhi hα hαπ hgap hAB hpair H y hy)
/-- Select the already certified explicit root lens, now compatible with
all actual positive-depth cuts. The uniform D is chosen before P and T. -/
theorem exists_compatible_rootLens₃ {α : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi : ℝ}
      (T : RegularMedialStoppingTree hp hproper lo hi α)
      (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hgap : hi ≤ Real.sin α),
      ∃ A B : Plane, A ≠ B ∧ medialContacts P T.root.val = {A,B} ∧ ∃ t : ℝ,
      let c := Real.tan α/2
      let M := fractionalLinearPlane (e₃.symm A*t-2*I*(e₃.symm A-e₃.symm T.root.val)) (e₃.symm A*I) t I
      IsRootLensComponentFor P c T.root.val A B D M ∧
      (rootLensCuts M c ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) ∧
      ∀ z ∈ M '' rootLens c,
        connectedComponentIn (remainder P (rootLensCuts M c ∪ T.positiveCuts)) z = M '' rootLens c := by
  obtain ⟨D,hD,hroot⟩ := RegularMedialStoppingTree.rootLens_component_with_angle hα hαπ
  refine ⟨D,hD,?_⟩
  intro P hp hproper lo hi T hlo hhi hgap
  obtain ⟨A,B,hAB,hpair⟩ := T.root_pair
  obtain ⟨t,H,_⟩ := hroot T A B hAB hpair
  exact ⟨A,B,hAB,hpair,t,H,T.rootLens_all_levels₃ hlo hhi hα hαπ hgap hAB hpair H⟩
end
end Mo510489
