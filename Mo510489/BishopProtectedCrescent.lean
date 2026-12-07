import Mo510489.BishopUniformChildCap

/-! A quantitative protected region in the actual parent disk. The branch
version also applies at the original root, before identifying its two caps. -/
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₅ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

def topGuard₅ (P : Set Plane) (x s : Plane) (a b β : ℝ) : Set Plane :=
  {w | w ∈ ball x (clearance P x) ∧ orientedTopBarrier a b β (signedSupportChart x s w) ≤ 0}

theorem RegularMedialStoppingTree.branch_uniform_guard₅
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo)
    (hηα : η < α) (X : medialAxis P) (y : T.StopNode)
    (hyc : y.val ∈ T.child X.val) (hya : y ∈ activeStopCenters P T.child T.root.val) :
    let hstep := ((T.child_spec X).2.1 y.val hyc).1
    let Y : ↥(medialAxis P \ {X.val}) := ⟨y.val,hstep.1⟩
    let s := T.pole X (medialBranchOf Y)
    ∀ m ∈ sphere (e₅.symm X.val) (clearance P X.val), ∀ θ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e₅.symm X.val) m
      let a := (bishopMobius (e₅.symm X.val) (e₅.symm s) (f (-θ))).re
      let b := (bishopMobius (e₅.symm X.val) (e₅.symm s) (f θ)).re
      e₅.symm '' medialNearArc hp X.property Y.property hproper = f '' Ioo (-θ) θ →
      a < b →
      Disjoint (topGuard₅ P X.val s a b (α-η)) (T.actualSide₃ hα hαπ y) ∧
      ∀ τ ∈ T.cuts y, Disjoint (topGuard₅ P X.val s a b (α-η)) (cutInterior τ) := by
  intro hstep Y s m hm θ hθ f a b hnear hab
  let K := topGuard₅ P X.val s a b (α-η)
  let N := T.activeSignedNode₃ hα hαπ hya
  let Cside := N.chart.toOpenCutSide hα hαπ
  have hs := T.pole_spec X (medialBranchOf Y)
  have hsafe := hs.2 Y (mem_connectedComponentIn Y.property)
  have hr := clearance_pos hp.1 hproper X.property.1
  have hsp := N.chart.parent_pole_other_of_steps (hx := X.property) T.root.property hstep N.outward hs.1 hsafe hα hαπ
  have hτball := ((T.cuts_spec y).1.2.2.1 N.σ N.σmem).2.2.2.2
  have hchildF : ∀ w ∈ cutInterior N.σ, w ∈ ball X.val (clearance P X.val) →
      0 < orientedTopBarrier a b (α-η) (signedSupportChart X.val s w) := by
    intro w hw hb
    exact T.child_visible_below_uniform_cap₅ hlo hhi hα hαπ hgap hη hηlo X Y hyc m hm θ hθ hnear N.σ N.σmem w hw
      (chart_ball_im₂ hs.1.1 hb)
  have hprotect : Disjoint K Cside.outward ∧ Disjoint K (cutInterior N.σ) :=
    Cside.protected_of_pole_access (K := K) hsp (by
      intro w hw
      obtain ⟨hwb,hFw⟩ := hw
      obtain ⟨C,hC,hwC,hsC,hsub⟩ := signedPhysicalPoleAccess hr hs.1.1 hwb hab
        (show 0 < α-η by linarith) (show α-η < Real.pi/2 by linarith) hFw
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

/-- A single guard works for all actual children of a positive-depth stop. -/
theorem ActiveSignedNode₃.uniform_guard₅ {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x y : T.StopNode} (A : ActiveSignedNode₃ T x)
    (hx : x ∈ activeStopCenters P T.child T.root.val)
    (hya : y ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α) :
    let K := topGuard₅ P x.val A.chart.pole A.chart.a A.chart.b (α-η)
    Disjoint K (T.actualSide₃ hα hαπ y) ∧ ∀ τ ∈ T.cuts y, Disjoint K (cutInterior τ) := by
  intro K
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have hstep := ((T.child_spec X).2.1 y.val hxy).1
  let Y : ↥(medialAxis P \ {x.val}) := ⟨y.val,hstep.1⟩
  obtain ⟨p,q,_,hpq⟩ := T.active_pair₃ hx
  have hbranch := hp.outward_branch_unique₃ hproper x.property.1
    ⟨T.root.property,Ne.symm x.property.2⟩ A.outward hstep ⟨p,q,hpq⟩
  have hBeq : medialBranchOf A.z = medialBranchOf Y := by
    apply Subtype.ext
    change connectedComponentIn (medialAxis P \ {x.val}) A.z.val =
      connectedComponentIn (medialAxis P \ {x.val}) y.val
    first | exact connectedComponentIn_eq hbranch | exact (connectedComponentIn_eq hbranch).symm
  let s := T.pole X (medialBranchOf Y)
  have hsEq : A.chart.pole = s := by rw [A.pole_eq,hBeq]
  have hs := T.pole_spec X (medialBranchOf Y)
  obtain ⟨m,hm,δ,hδ,hN,hL,hU,hcut⟩ := T.active_top_cut hα hαπ hx Y hstep
  obtain ⟨hab,_,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property Y.property hs.1
    (hs.notMem_closed_nearArc hp X.property hproper Y) ⟨p,q,hpq⟩ hm hδ hN hL hU
  have he := A.chart.contact_image
  rw [hsEq] at he
  obtain ⟨ha,hb⟩ := ordered_real_pair_eq₃ A.chart.ab hab (he.symm.trans hcontacts)
  dsimp only [K]
  rw [hsEq,ha,hb]
  exact T.branch_uniform_guard₅ hlo hhi hα hαπ hgap hη hηlo hηα X y hxy hya m hm δ hδ hN hab

end
end Mo510489
