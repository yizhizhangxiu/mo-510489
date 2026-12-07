import Mo510489.BishopChildForwardSide

/-! All ordinary boundary points except the parent arc have forward
support in the actual positive shell. Candidate, uncompiled here. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₉ := Complex.orthonormalBasisOneI.repr

/-- A closure point of one side which lies in the polygon and is not
on its cut is in that very open side. -/
theorem OpenCutSide₂.mem_other_of_closure₉ {P : Set Plane} {τ : Curve}
    (B : OpenCutSide₂ P τ) {w : Plane} (hw : w ∈ closure B.other)
    (hP : w ∈ P) (hcut : w ∉ cutInterior τ) : w ∈ B.other := by
  have hpart : w ∈ B.outward ∪ B.other := B.partition.symm ▸ ⟨hP,hcut⟩
  exact hpart.elim (fun h => (disjoint_left.mp
    (disjoint_open_of_disjoint_closure_side B.outward_open B.separated.symm) hw h).elim) id

/-- Intersect a local chart step with an open physical neighborhood.
The chart is used only off its pole; inverse continuity gives the
neighborhood without any assumption on the shape of the step set. -/
theorem chart_forward_inter_open₉ {P U V : Set Plane} {x s w : Plane} {d : ℂ}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hws : w ≠ s) (hU : IsOpen U) (hwU : w ∈ U) (hsV : s ∉ V)
    (hstep : ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
      signedSupportChart x s w+(t:ℂ)*d ∈ signedSupportChart x s '' V) :
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
      signedSupportChart x s w+(t:ℂ)*d ∈ signedSupportChart x s '' (U ∩ V) := by
  let J := signedSupportChart x s
  let g (t : ℝ) := J w+(t:ℂ)*d
  let f (t : ℝ) := e₉ (bishopMobiusInverse (e₉.symm x) (e₉.symm s) (g t))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hg0 : g 0 = J w := by simp [g]
  have hf0 : f 0 = w := by
    dsimp only [f]; rw [hg0]; exact chart_inverse₂ hr hs hws
  have hn : g 0+I ≠ 0 := by
    rw [hg0]; exact fun h => signedSupportChart_ne_inversePole₈ hr hs hws (eq_neg_of_add_eq_zero_left h)
  have hf : ContinuousAt f 0 := by
    apply e₉.continuous.continuousAt.comp
    unfold bishopMobiusInverse
    exact continuousAt_const.sub (continuousAt_const.div ((hg.add continuous_const).continuousAt) hn)
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (hf.preimage_mem_nhds (hU.mem_nhds (hf0.symm ▸ hwU)))
  obtain ⟨δ,hδ,hδV⟩ := hstep
  refine ⟨min ε δ,lt_min hε hδ,fun t ht => ?_⟩
  obtain ⟨v,hv,he⟩ := hδV t ⟨ht.1,ht.2.trans_le (min_le_right ..)⟩
  have hvne : v ≠ s := fun h => hsV (h ▸ hv)
  have hfV : f t = v := by
    change J v = g t at he
    dsimp only [f]; rw [← he]; exact chart_inverse₂ hr hs hvne
  have htε : t ∈ ball (0:ℝ) ε := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_left ..)
  have hvU : v ∈ U := hfV ▸ hεU htε
  exact ⟨v,⟨hvU,hv⟩,he⟩

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- The forward step at a child cut is a forward step in the WHOLE
shell, not merely in the complement of that child's cut. -/
theorem RegularMedialStoppingTree.shell_child_forward₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {x y : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val)
    (K : ℝ≥0) (hK : 1/Real.cos (2*α) ≤ (K:ℝ))
    {w : Plane} (hwcl : w ∈ closure (T.shell₅ hα hαπ hx)) (hw : w ∈ cutUnion (T.cuts y))
    (d : ℂ) (hd : SteepUp₇ K d) :
    let J := signedSupportChart x.val (T.activeSignedNode₃ hα hαπ hx).chart.pole
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, J w+(t:ℂ)*d ∈ J '' T.shell₅ hα hαπ hx := by
  intro J
  let A := T.activeSignedNode₃ hα hαπ hx
  let I := {y : T.StopNode // y.val ∈ T.child x.val}
  let j : I := ⟨y,hxy⟩
  let B (i : I) := T.activeSignedNode₃ hα hαπ (T.child_active₅ hx i.property)
  let W := A.chart.toOpenCutSide hα hαπ
  let V (i : I) := (B i).chart.toOpenCutSide hα hαπ
  let Q := W.shell₅ V
  have hwQ : w ∈ closure Q := hwcl
  have hcut : w ∈ cutInterior (B j).σ := by
    obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hw
    obtain ⟨κ,_,huniq⟩ := T.unique_cut_at_active (T.child_active₅ hx hxy)
    rwa [(huniq τ hτ).trans (huniq (B j).σ (B j).σmem).symm] at hwτ
  have hwW : w ∈ W.outward := (A.edge_geometry hx hxy hlo hhi hα hαπ hgap).2 (B j).σ (B j).σmem hcut
  have hwP : w ∈ P := ball_clearance_subset P y.val (((B j).chart.cut_zero hα hαπ).1 hcut)
  have hV (i : I) (hi : i ≠ j) : w ∈ (V i).other := by
    have hsub : Q ⊆ (V i).other := by
      change W.shell₅ V ⊆ (V i).other
      rw [OpenCutSide₂.shell_eq_inter₅]; exact fun _ h => mem_iInter.mp h.2 i
    apply (V i).mem_other_of_closure₉ (closure_mono hsub hwQ) hwP
    have hn : i.val.val ≠ y.val := fun h => hi (Subtype.ext (Subtype.ext h))
    have hxcopy := hx
    obtain ⟨n,hnx⟩ := hxcopy
    have hiL : i.val.val ∈ medialStopLevel T.child T.root.val ((n+1)+1) := mem_iUnion₂.mpr ⟨x.val,hnx,i.property⟩
    have hyL : y.val ∈ medialStopLevel T.child T.root.val ((n+1)+1) := mem_iUnion₂.mpr ⟨x.val,hnx,hxy⟩
    have hanti := (T.level_spec ((n+1)+1)).2.2
    have hdis := disjoint_cuts_of_directed_medialStopFamilies hp T.root.property i.val.property y.property hproper
      hn (hanti i.val.val hiL y.val hyL hn) (hanti y.val hyL i.val.val hiL hn.symm)
      (T.cuts_spec i.val) (T.cuts_spec y) (B i).σ (B i).σmem (B j).σ (B j).σmem
    exact fun h => disjoint_left.mp hdis h hcut
  let I' := {i : I // i ≠ j}
  let U := W.outward ∩ ⋂ i : I', (V i.val).other
  have hinj : Function.Injective (fun i : I => i.val.val) := fun u v h => Subtype.ext (Subtype.ext h)
  let : Finite ↥(T.child x.val) := ((T.child_spec ⟨x.val,x.property.1⟩).1).to_subtype
  let : Finite I := Finite.of_injective (fun i : I => (⟨i.val.val,i.property⟩ : T.child x.val))
    (fun u v h => hinj (by simpa using congrArg Subtype.val h))
  have hU : IsOpen U := W.outward_open.inter (isOpen_iInter_of_finite (fun i : I' => (V i.val).other_open))
  have hwU : w ∈ U := ⟨hwW,mem_iInter.mpr (fun i => hV i.val i.property)⟩
  have hsafe := (A.edge_geometry hx hxy hlo hhi hα hαπ hgap).1
  have hwne : w ≠ A.chart.pole := fun h => hsafe (h ▸ ball_subset_closedBall (((B j).chart.cut_zero hα hαπ).1 hcut))
  have hstep := A.child_other_forward₉ (B j) hx hxy hlo hhi hα hαπ hgap hsmall K hK hcut d hd
  obtain ⟨δ,hδ,hδU⟩ := chart_forward_inter_open₉ (clearance_pos hp.1 hproper x.property.1.1) A.chart.pole_mem.1
    hwne hU hwU (show A.chart.pole ∉ (V j).other ∩ ball y.val (clearance P y.val) from
      fun h => hsafe (ball_subset_closedBall h.2)) hstep
  refine ⟨δ,hδ,fun t ht => ?_⟩
  obtain ⟨v,hv,he⟩ := hδU t ht
  refine ⟨v,?_,he⟩
  change v ∈ W.shell₅ V
  rw [OpenCutSide₂.shell_eq_inter₅]
  refine ⟨hv.1.1,mem_iInter.mpr fun i => ?_⟩
  by_cases hi : i = j
  · rw [hi]; exact hv.2.1
  · exact mem_iInter.mp hv.1.2 ⟨i,hi⟩

/-- All ordinary frontier points other than the actual parent cut admit
forward steps. In particular the child cuts are no longer exceptions. -/
theorem RegularMedialStoppingTree.shell_chart_forward_except_top₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ)) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    let Q := J '' T.shell₅ hα hαπ hx
    ∃ E : Set ℂ, E.Finite ∧ ForwardInterior₈ K Q (J '' cutUnion (T.cuts x))ᶜ E := by
  intro A J Q
  obtain ⟨hQ,hcl,_,_⟩ := T.shell_chart_regular_bounded₈ hα hαπ hx
  obtain ⟨E,hE,hfor⟩ := T.shell_chart_forward_off_incident₈ hlo hhi hα hαπ hx K hK₁
  refine ⟨E,hE,fun v hv hvtop hvE d hd => ?_⟩
  by_cases hc : ∃ y : T.StopNode, y.val ∈ T.child x.val ∧ v ∈ J '' cutUnion (T.cuts y)
  · obtain ⟨y,hy,w,hw,he⟩ := hc
    have hvcl : v ∈ J '' closure (T.shell₅ hα hαπ hx) := hcl ▸ frontier_subset_closure hv
    obtain ⟨z,hz,hzv⟩ := hvcl
    have hr := clearance_pos hp.1 hproper x.property.1.1
    have hwne : w ≠ A.chart.pole := by
      intro h
      have hsafe := (A.edge_geometry hx hy hlo hhi hα hαπ hgap).1
      obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hw
      exact hsafe (h ▸ ball_subset_closedBall (((T.cuts_spec y).1.2.2.1 τ hτ).2.2.2.2 hwτ))
    have hzne : z ≠ A.chart.pole := by
      intro h
      let W := A.chart.toOpenCutSide hα hαπ
      have hsub : T.shell₅ hα hαπ hx ⊆ W.outward := sdiff_subset
      exact disjoint_left.mp (disjoint_open_of_disjoint_closure_side W.other_open (W.separated.mono_left hsub))
        (h ▸ hz) (A.chart.pole_mem_other₈ hα hαπ)
    have hzw : z = w := chart_inj_off₂ hr A.chart.pole_mem.1 hzne hwne (hzv.trans he.symm)
    obtain ⟨δ,hδ,hstep⟩ := T.shell_child_forward₉ hlo hhi hα hαπ hgap hsmall hx hy K hK₂ (hzw ▸ hz) hw d hd
    exact ⟨δ,hδ,fun t ht => he ▸ hstep t ht⟩
  · exact hfor v hv hvE hvtop (fun y hy h => hc ⟨y,hy,h⟩) d hd

end
end Mo510489
