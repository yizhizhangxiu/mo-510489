import Mo510489.BishopRegularStoppingTree
import Mo510489.BishopBentPoleInvariance

/-! # The actual top crosscut in each outgoing stopping chart -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 (Plane Curve)

noncomputable section

/-- A branch pole which avoids all its closed disks automatically avoids the
closed near arc. Indeed some maximal open disk contains the pole. Its own
branch cannot be the avoided branch, and its near arc misses the other closed arc. -/
theorem IsBranchStopPole.notMem_closed_nearArc {P : Set Plane} (hp : JordanPolygon P)
    {x q : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (z : ↥(medialAxis P \ {x})) (h : IsBranchStopPole P x (medialBranchOf z).val q) :
    q ∉ closure (medialNearArc hp hx z.property hproper) := by
  have hq := h.1.2
  rw [← hp.iUnion_medialDisks] at hq
  obtain ⟨c,hc,hball⟩ := mem_iUnion₂.mp hq
  have hcx : c ≠ x := by
    rintro rfl
    exact (mem_ball.mp hball).ne (mem_sphere.mp h.1.1)
  let w : ↥(medialAxis P \ {x}) := ⟨c,hc,hcx⟩
  have hpc := mem_medialNearArc_of_mem_closedBall hp hx w.property hproper h.1.2 h.1.1
    (ball_subset_closedBall hball)
  have hdiff : z.val ∉ connectedComponentIn (medialAxis P \ {x}) c := by
    intro hz
    have hc' : c ∈ (medialBranchOf z).val := by
      change c ∈ connectedComponentIn (medialAxis P \ {x}) z.val
      rw [← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn w.property
    exact h.2 w hc' (ball_subset_closedBall hball)
  exact disjoint_left.mp (hp.nearArc_disjoint_closure_other hx w.property z.property hproper hdiff) hpc

/-- For every selected positive-depth center and each outward continuation,
its unique physical crosscut has the precise standard circular-arc image in
the same chart that tests the angular threshold for that continuation. -/
theorem RegularMedialStoppingTree.active_top_cut {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {c : ↥(medialAxis P \ {T.root.val})}
    (hc : c ∈ activeStopCenters P T.child T.root.val) (z : ↥(medialAxis P \ {c.val}))
    (hout : OutwardMedialStep P T.root.val c.val z.val) :
    let x : medialAxis P := ⟨c.val,c.property.1⟩
    let s := T.pole x (medialBranchOf z)
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ m ∈ sphere (e x.val) (clearance P x.val), ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x.val) m
      let g := fun t => (bishopMobius (e x.val) (e s) (f t)).re
      e '' medialNearArc hp x.property z.property hproper = f '' Ioo (-δ) δ ∧
        f (-δ) ∈ e '' medialContacts P x.val ∧ f δ ∈ e '' medialContacts P x.val ∧
        ∀ σ ∈ T.cuts c, cutInterior σ =
          cutInterior (planeBentCrosscut (e x.val) (e s) (g (-δ)) (g δ) α) := by
  intro x s e
  have hs := T.pole_spec x (medialBranchOf z)
  obtain ⟨m,hm,δ,hδ,hgap,ha,hb,γ,hγ,he⟩ := IsDirectedMedialStopFamily.exists_top_cut_in_branch_chart
    hp x.property (show T.root.val ∈ medialAxis P \ {c.val} from ⟨T.root.property,Ne.symm c.property.2⟩)
    z.property hproper hout.2 hs.1.1 (hs.notMem_closed_nearArc hp x.property hproper z) hα hαπ (T.cuts_spec c)
  obtain ⟨η,_,huniq⟩ := T.unique_cut_at_active hc
  refine ⟨m,hm,δ,hδ,hgap,ha,hb,?_⟩
  intro σ hσ
  rwa [(huniq σ hσ).trans (huniq γ hγ).symm]

end
end Mo510489
