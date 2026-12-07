import Mo510489.BishopRootChildForward
import Mo510489.BishopShellChartRegularity

/-! The initial branch shell uses only first stops in its own punctured
medial component. Local chart and quantitative guard are unconditional
on shell connectedness. Candidate, not kernel checked here. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₁₀ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

def RegularMedialStoppingTree.RootBranchChild₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (z : ↥(medialAxis P \ {T.root.val})) :=
  {y : T.StopNode // y.val ∈ T.child T.root.val ∧
    y.val ∈ connectedComponentIn (medialAxis P \ {T.root.val}) z.val}

theorem RegularMedialStoppingTree.first_child_active₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) {y : T.StopNode}
    (hy : y.val ∈ T.child T.root.val) : y ∈ activeStopCenters P T.child T.root.val :=
  ⟨0,by rwa [medialStopLevel_one₃]⟩

def RegularMedialStoppingTree.rootBranchChildNode₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} (y : T.RootBranchChild₁₀ z) : ActiveSignedNode₃ T y.val :=
  T.activeSignedNode₃ hα hαπ (T.first_child_active₁₀ y.property.1)

def RegularMedialStoppingTree.rootBranchShell₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ) : Set Plane :=
  (L.toOpenCutSide hα hαπ).shell₅ (fun y : T.RootBranchChild₁₀ z =>
    (T.rootBranchChildNode₁₀ hα hαπ y).chart.toOpenCutSide hα hαπ)

/-- Every child in this index has exactly the same actual branch pole. -/
theorem RegularMedialStoppingTree.rootBranch_child_pole₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) (y : T.RootBranchChild₁₀ z) :
    let Y : ↥(medialAxis P \ {T.root.val}) := ⟨y.val.val,((T.child_spec T.root).2.1 y.val.val y.property.1).1.1⟩
    L.pole = T.pole T.root (medialBranchOf Y) := by
  intro Y
  have he : medialBranchOf z = medialBranchOf Y := by
    apply Subtype.ext
    exact connectedComponentIn_eq y.property.2
  rw [hL,he]

/-- Quantitative guard for every incident first child, with the root chart
endpoints identified from its actual two contacts. -/
theorem RegularMedialStoppingTree.rootBranch_uniform_guard₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) (y : T.RootBranchChild₁₀ z) :
    let G := topGuard₅ P T.root.val L.pole L.a L.b (α-η)
    Disjoint G (T.actualSide₃ hα hαπ y.val) ∧ ∀ τ ∈ T.cuts y.val, Disjoint G (cutInterior τ) := by
  intro G
  let X := T.root
  let Y : ↥(medialAxis P \ {X.val}) := ⟨y.val.val,((T.child_spec X).2.1 y.val.val y.property.1).1.1⟩
  let s := T.pole X (medialBranchOf Y)
  have hsEq : L.pole = s := T.rootBranch_child_pole₁₀ L hL y
  have hs := T.pole_spec X (medialBranchOf Y)
  obtain ⟨m,hm,δ,hδ,hN,hA,hB,_,_⟩ := exists_medialNearArc_rotation hp X.property Y.property hproper
  obtain ⟨A,B,_,hpair⟩ := T.root_pair
  obtain ⟨hab,_,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property Y.property hs.1
    (hs.notMem_closed_nearArc hp X.property hproper Y) ⟨A,B,hpair⟩ hm hδ hN hA hB
  have he := L.contact_image
  rw [hsEq] at he
  obtain ⟨ha,hb⟩ := ordered_real_pair_eq₃ L.ab hab (he.symm.trans hcontacts)
  dsimp only [G]
  rw [hsEq,ha,hb]
  exact T.branch_uniform_guard₅ hlo hhi hα hαπ hgap hη hηlo hηα X y.val y.property.1
    (T.first_child_active₁₀ y.property.1) m hm δ hδ hN hab

/-- Openness, regularity, and chart boundedness hold even for branches
with no selected first stops. -/
theorem RegularMedialStoppingTree.rootBranch_shell_regular₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ) :
    let Q := T.rootBranchShell₁₀ hα hαπ L
    IsOpen Q ∧ interior (closure Q) = Q := by
  intro Q
  let A := L.toOpenCutSide hα hαπ
  let B (y : T.RootBranchChild₁₀ z) := (T.rootBranchChildNode₁₀ hα hαπ y).chart.toOpenCutSide hα hαπ
  let : Finite ↥(T.child T.root.val) := ((T.child_spec T.root).1).to_subtype
  let : Finite (T.RootBranchChild₁₀ z) := Finite.of_injective
    (fun y : T.RootBranchChild₁₀ z => (⟨y.val.val,y.property.1⟩ : T.child T.root.val))
    (fun u v h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
  have hopen : IsOpen Q := by
    change IsOpen (A.shell₅ B)
    rw [A.shell_eq_inter₅ B]
    exact A.outward_open.inter (isOpen_iInter_of_finite (fun i => (B i).other_open))
  exact ⟨hopen,A.shell_regular₈ B hp.regular_open₈ hopen (L.other_accumulates₈ hα hαπ)⟩

theorem RegularMedialStoppingTree.rootBranch_chart_regular_bounded₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ) :
    let Q := T.rootBranchShell₁₀ hα hαπ L
    let J := signedSupportChart T.root.val L.pole
    IsOpen (J '' Q) ∧ closure (J '' Q) = J '' closure Q ∧
      interior (closure (J '' Q)) = J '' Q ∧ Bornology.IsBounded (J '' Q) := by
  intro Q J
  let B := L.toOpenCutSide hα hαπ
  have hQB : Q ⊆ B.outward := sdiff_subset
  have hQP : Q ⊆ P := fun w h => (show w ∈ P \ cutInterior σ from B.partition ▸ Or.inl (hQB h)).1
  have hcompact : IsCompact (closure Q) := hp.2.1.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hQP)
  have havoid : L.pole ∉ closure Q := fun h => disjoint_left.mp
    (disjoint_open_of_disjoint_closure_side B.other_open (B.separated.mono_left hQB)) h
    (L.pole_mem_other₈ hα hαπ)
  obtain ⟨ho,hreg⟩ := T.rootBranch_shell_regular₁₀ hα hαπ L
  exact signedSupportChart_regular_image₈ (clearance_pos hp.1 hproper T.root.property.1) L.pole_mem.1
    ho hreg hcompact havoid

theorem RegularMedialStoppingTree.rootBranch_guard_mem_shell₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) :
    ∀ w ∈ topGuard₅ P T.root.val L.pole L.a L.b (α-η),
      0 < orientedTopBarrier L.a L.b α (signedSupportChart T.root.val L.pole w) →
      w ∈ T.rootBranchShell₁₀ hα hαπ L := by
  intro w hw hF
  change w ∈ (L.toOpenCutSide hα hαπ).outward \ ⋃ y : T.RootBranchChild₁₀ z,
    ((T.rootBranchChildNode₁₀ hα hαπ y).chart.toOpenCutSide hα hαπ).outward ∪
      cutInterior (T.rootBranchChildNode₁₀ hα hαπ y).σ
  refine ⟨?_,?_⟩
  · change w ∈ actualSignedOutward P T.root.val z.val L.pole L.a L.b α
    refine Or.inl ⟨⟨ball_clearance_subset P T.root.val hw.1,hw.1⟩,?_⟩
    change 0 < signedSupportPolynomial T.root.val L.pole L.a L.b α w
    rw [chart_ball_polynomial₂ L.pole_mem.1 hw.1]
    have hn : e₁₀.symm w-e₁₀.symm L.pole ≠ 0 := by
      intro h
      have h' := e₁₀.symm.injective (sub_eq_zero.mp h)
      exact (mem_ball.mp hw.1).ne (h'.symm ▸ mem_sphere.mp L.pole_mem.1)
    exact mul_pos (Complex.normSq_pos.mpr hn) hF
  · intro h
    obtain ⟨y,hy⟩ := mem_iUnion.mp h
    have hya := T.first_child_active₁₀ y.property.1
    let B := T.rootBranchChildNode₁₀ hα hαπ y
    have H := T.rootBranch_uniform_guard₁₀ hlo hhi hα hαπ hgap hη hηlo hηα L hL y
    change w ∈ (B.chart.toOpenCutSide hα hαπ).outward ∪ cutInterior B.σ at hy
    rcases hy with hy|hy
    · apply disjoint_left.mp H.1 hw
      rw [T.actualSide_active₃ hα hαπ hya]
      exact hy
    · exact disjoint_left.mp (H.2 B.σ B.σmem) hw hy

/-- In the normalized coordinates the whole strict band between the two
fixed circular caps is present in the incident shell. -/
theorem RegularMedialStoppingTree.rootBranch_two_cap_band₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) :
    let a := L.a
    let b := L.b
    ∀ u ∈ Ioo (0:ℝ) 1, ∀ v : ℝ,
      circularCapHeight (capAngleParameter₅ (α-η)) u < v →
      v < circularCapHeight (capAngleParameter₅ α) u →
      ∃ w ∈ T.rootBranchShell₁₀ hα hαπ L,
        signedSupportChart T.root.val L.pole w = ⟨a+(b-a)*u,(b-a)*v⟩ := by
  intro a b u hu v hv₁ hv₂
  have hc := capAngleParameter_pos₅ hα hαπ
  have hd := capAngleParameter_pos₅ (show 0 < α-η by linarith) (show α-η < Real.pi/2 by linarith)
  have hu' : u ∈ interval := ⟨hu.1.le,hu.2.le⟩
  have hv : 0 < v := (capHeight_nonneg₅ hd hu').trans_lt hv₁
  let z : ℂ := ⟨a+(b-a)*u,(b-a)*v⟩
  have hab : a < b := L.ab
  have hz : 0 < z.im := mul_pos (sub_pos.mpr hab) hv
  have hr := clearance_pos hp.1 hproper T.root.property.1
  have hq := chart_pole_ne_center₂ hr L.pole_mem.1
  have him := bishopMobius_image_ball hq
  have hzmem : z ∈ bishopMobius (e₁₀.symm T.root.val) (e₁₀.symm L.pole) ''
    ball (e₁₀.symm T.root.val) ‖e₁₀.symm L.pole-e₁₀.symm T.root.val‖ := by rw [him]; exact hz
  obtain ⟨w,hw,he⟩ := hzmem
  have hwb : e₁₀ w ∈ ball T.root.val (clearance P T.root.val) := by
    have h := mem_ball.mp hw
    rw [chart_norm_radius₂ L.pole_mem.1] at h
    apply mem_ball.mpr
    calc
      dist (e₁₀ w) T.root.val = dist (e₁₀ w) (e₁₀ (e₁₀.symm T.root.val)) := by rw [e₁₀.apply_symm_apply]
      _ = dist w (e₁₀.symm T.root.val) := e₁₀.isometry.dist_eq _ _
      _ < clearance P T.root.val := h
  have hJ : signedSupportChart T.root.val L.pole (e₁₀ w) = z := by
    unfold signedSupportChart
    rw [e₁₀.symm_apply_apply]
    exact he
  have hgap₁ := (capHeight_sign₅ hd hu' hv.le).2.mpr hv₁.le
  have hgap₂ := (capHeight_sign₅ hc hu' hv.le).1.mpr hv₂
  refine ⟨e₁₀ w,T.rootBranch_guard_mem_shell₁₀ hlo hhi hα hαπ hgap hη hηlo hηα L hL _ ⟨hwb,?_⟩ ?_,hJ⟩
  · rw [hJ]
    dsimp only [z]
    rw [normalized_barrier_eq₅]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (b-a)) hgap₁
  · rw [hJ]
    dsimp only [z]
    rw [normalized_barrier_eq₅]
    exact mul_pos (pow_pos (sub_pos.mpr hab) 2) hgap₂


end
end Mo510489
