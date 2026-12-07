import Mo510489.BishopShellRegularity

/-! Regular openness and boundedness survive the actual pole chart. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₈ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- The support chart is continuous at every nonpole. -/
theorem signedSupportChart_continuousAt₈ {x s w : Plane} (hw : w ≠ s) :
    ContinuousAt (signedSupportChart x s) w := by
  exact (hasDerivAt_bishopMobius (e₈.symm.injective.ne hw)).continuousAt.comp e₈.symm.continuous.continuousAt

/-- The finite chart value never equals the inverse pole −i. -/
theorem signedSupportChart_ne_inversePole₈ {P : Set Plane} {x s w : Plane}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x)) (hw : w ≠ s) :
    signedSupportChart x s w ≠ -I := by
  intro h
  have he := chart_inverse₂ hr hs hw
  rw [h] at he
  have hzero : bishopMobiusInverse (e₈.symm x) (e₈.symm s) (-I) = e₈.symm s := by simp [bishopMobiusInverse]
  rw [hzero,e₈.apply_symm_apply] at he
  exact hw he.symm

/-- A regular open bounded set away from the pole has regular open,
bounded chart image. The compact closure image equality is explicit. -/
theorem signedSupportChart_regular_image₈ {P Q : Set Plane} {x s : Plane}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hQ : IsOpen Q) (hreg : interior (closure Q) = Q)
    (hcompact : IsCompact (closure Q)) (havoid : s ∉ closure Q) :
    let J := signedSupportChart x s
    IsOpen (J '' Q) ∧ closure (J '' Q) = J '' closure Q ∧
      interior (closure (J '' Q)) = J '' Q ∧ Bornology.IsBounded (J '' Q) := by
  intro J
  let K (v : ℂ) := e₈ (bishopMobiusInverse (e₈.symm x) (e₈.symm s) v)
  have hnon {w : Plane} (hw : w ∈ closure Q) : w ≠ s := fun h => havoid (h ▸ hw)
  have hJ : ContinuousOn J (closure Q) := fun w hw => (signedSupportChart_continuousAt₈ (hnon hw)).continuousWithinAt
  have hK (v : ℂ) (hv : v ≠ -I) : ContinuousAt K v := by
    apply e₈.continuous.continuousAt.comp
    unfold bishopMobiusInverse
    exact continuousAt_const.sub (continuousAt_const.div ((continuous_id.add continuous_const).continuousAt)
      (fun h => hv (eq_neg_of_add_eq_zero_left h)))
  have hJK (v : ℂ) (hv : v ≠ -I) : J (K v) = v := by
    dsimp only [J,K,signedSupportChart]
    rw [e₈.symm_apply_apply,bishopMobius_bishopMobiusInverse (chart_pole_ne_center₂ hr hs) hv]
  have hopen : IsOpen (J '' Q) := by
    rw [isOpen_iff_mem_nhds]
    rintro v ⟨w,hw,rfl⟩
    have hwne := hnon (subset_closure hw)
    have hvne := signedSupportChart_ne_inversePole₈ hr hs hwne
    have hKw : K (J w) = w := chart_inverse₂ hr hs hwne
    have hN : K ⁻¹' Q ∩ ({-I}:Set ℂ)ᶜ ∈ 𝓝 (J w) := inter_mem
      ((hK _ hvne).preimage_mem_nhds (hQ.mem_nhds (hKw.symm ▸ hw)))
      (isClosed_singleton.isOpen_compl.mem_nhds (show J w ∈ ({-I}:Set ℂ)ᶜ from hvne))
    exact Filter.mem_of_superset hN (fun v hv => ⟨K v,hv.1,hJK v hv.2⟩)
  have hcl : closure (J '' Q) = J '' closure Q := by
    apply Subset.antisymm
    · exact (hcompact.image_of_continuousOn hJ).isClosed.closure_subset_iff.mpr (image_mono subset_closure)
    · exact hJ.image_closure
  refine ⟨hopen,hcl,?_,(hcompact.image_of_continuousOn hJ).isBounded.subset (image_mono subset_closure)⟩
  apply Subset.antisymm
  · intro v hv
    have hvcl : v ∈ J '' closure Q := hcl ▸ interior_subset hv
    obtain ⟨w,hw,rfl⟩ := hvcl
    have hN : J ⁻¹' interior (closure (J '' Q)) ∩ ({s}:Set Plane)ᶜ ∈ 𝓝 w := inter_mem
      ((signedSupportChart_continuousAt₈ (hnon hw)).preimage_mem_nhds (isOpen_interior.mem_nhds hv))
      (isClosed_singleton.isOpen_compl.mem_nhds (show w ∈ ({s}:Set Plane)ᶜ from hnon hw))
    have hNsub : J ⁻¹' interior (closure (J '' Q)) ∩ ({s}:Set Plane)ᶜ ⊆ closure Q := by
      intro u hu
      have hmem : J u ∈ J '' closure Q := hcl ▸ interior_subset hu.1
      obtain ⟨p,hp,he⟩ := hmem
      exact (chart_inj_off₂ hr hs (hnon hp) hu.2 he) ▸ hp
    have hwQ : w ∈ Q := hreg ▸ mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hN hNsub)
    exact mem_image_of_mem J hwQ
  · calc J '' Q = interior (J '' Q) := hopen.interior_eq.symm
      _ ⊆ interior (closure (J '' Q)) := interior_mono subset_closure

/-- The stored pole lies on the root-facing open side, not only outside
its outgoing near arc. This gives separation from the CLOSED shell. -/
theorem SignedGapChart₂.pole_mem_other₈ {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {σ : Curve} (L : SignedGapChart₂ hp hproper hx hy α σ)
    (hα : 0 < α) (hαπ : α < Real.pi/2) : L.pole ∈ (L.toOpenCutSide hα hαπ).other := by
  have hr := clearance_pos hp.1 hproper hx.1
  have hout : L.pole ∈ P \ ball x (clearance P x) := ⟨L.pole_mem.2,fun h => (mem_ball.mp h).ne (mem_sphere.mp L.pole_mem.1)⟩
  have hfree : L.pole ∈ sphere x (clearance P x) \ medialContacts P x :=
    (sphere_inter_eq_sdiff_medialContacts hp.1 hr) ▸ L.pole_mem
  have hn : L.pole ∉ connectedComponentIn (P \ medialSpokes P x) y :=
    fun h => L.pole_off ((hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hfree).mpr h)
  exact Or.inr ⟨hout,outside_disk_mem_slit₂ hp hproper hout,hn⟩

/-- Actual chart shell is open, regular open, and bounded. In particular
all vertical fibers are bounded below. No graph hypothesis. -/
theorem RegularMedialStoppingTree.shell_chart_regular_bounded₈
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let Q := T.shell₅ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    IsOpen (J '' Q) ∧ closure (J '' Q) = J '' closure Q ∧
      interior (closure (J '' Q)) = J '' Q ∧ Bornology.IsBounded (J '' Q) := by
  intro A Q J
  let B := A.chart.toOpenCutSide hα hαπ
  have hQB : Q ⊆ B.outward := sdiff_subset
  have hQP : Q ⊆ P := fun w h => (show w ∈ P \ cutInterior A.σ from B.partition ▸ Or.inl (hQB h)).1
  have hcompact : IsCompact (closure Q) := hp.2.1.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hQP)
  have havoid : A.chart.pole ∉ closure Q := fun h => disjoint_left.mp
    (disjoint_open_of_disjoint_closure_side B.other_open (B.separated.mono_left hQB)) h
    (A.chart.pole_mem_other₈ hα hαπ)
  exact signedSupportChart_regular_image₈ (clearance_pos hp.1 hproper x.property.1.1) A.chart.pole_mem.1
    (T.shell_open₆ hα hαπ hx) (T.shell_regular_open₈ hα hαπ hx) hcompact havoid

end
end Mo510489
