import Mo510489.BishopFarArcChordGeometry
import Mo510489.BishopNestedCharts

/-! # An eligible antipodal pole for a child chart in the parent coordinates -/

namespace Mo510489

open Set Metric Complex
open OMA.S_mo_510489 (Plane Curve)

noncomputable section

/-- The closure of an outgoing gap is contained in the far arc relative
to any point in a different medial branch. -/
theorem JordanPolygon.closed_outgoing_gap_subset_farArc {P : Set Plane} (hp : JordanPolygon P)
    {x y z : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {y})
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {y}) x) :
    closure (medialNearArc hp hy.1 hz hproper) ⊆ rootMedialFarArc hp hx hproper ⟨y,hy⟩ := by
  have hx' : x ∈ medialAxis P \ {y} := ⟨hx,fun h => hy.2 h.symm⟩
  have hdis := hp.nearArc_disjoint_closure_other hy.1 hx' hz hproper hdiff
  obtain ⟨j,_,he⟩ := medialNearArc_spec hp hy.1 hz hproper
  obtain ⟨⟨a,_,he'⟩,_⟩ := overlapNearArc_spec hp.1 hproper hy.1 j
  have hs : medialNearArc hp hy.1 hz hproper ⊆ sphere y (clearance P y) := by
    rw [← he,he']
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  intro p h
  refine ⟨closure_minimal hs isClosed_sphere h,?_⟩
  exact fun hn => disjoint_left.mp hdis hn h

/-- Any point on the transformed support circle on the opposite side
from the far arc lifts to a viable pole for every outgoing gap. -/
theorem JordanPolygon.exists_childPole_of_opposite_side {P : Set Plane} (hp : JordanPolygon P)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hy : y ∈ medialAxis P \ {x})
    (hs : s ∈ sphere x (clearance P x)) (hsafe : s ∉ closedBall y (clearance P y)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : Plane => bishopMobius (e x) (e s) (e w)
    let C := bishopDiskCenter (e x) (e s) (e y) (clearance P y)
    let R := bishopDiskRadius (e x) (e s) (e y) (clearance P y)
    ∀ f : ℂ → ℝ, (∀ w ∈ rootMedialFarArc hp hx hproper ⟨y,hy⟩, f (M w) < 0) →
    ∀ v ∈ sphere C R, 0 < f v →
    ∃ p ∈ sphere y (clearance P y), M p = v ∧
      ∀ z : ↥(medialAxis P \ {y}), z.val ∉ connectedComponentIn (medialAxis P \ {y}) x →
        p ∉ closure (medialNearArc hp hy.1 z.property hproper) := by
  intro e M C R f hlow v hv hvup
  have h0 : 0 < clearance P x := clearance_pos hp.1 hproper hx.1
  have hR : 0 < clearance P y := clearance_pos hp.1 hproper hy.1.1
  have hsne : s ≠ x := dist_pos.mp (h0.trans_eq (mem_sphere.mp hs).symm)
  have hsD : 0 < diskPolePower (e s) (e y) (clearance P y) := by
    have h := lt_of_not_ge (fun h => hsafe (mem_closedBall.mpr h))
    rw [← e.isometry.dist_eq,dist_comm (e s),dist_eq_norm] at h
    exact sub_pos.mpr ((sq_lt_sq₀ hR.le (norm_nonneg _)).mpr h)
  obtain ⟨q,hq,heq⟩ := (bishopMobius_image_child_sphere (e.injective.ne hsne) hR hsD).symm ▸ hv
  let p := e.symm q
  have hpSphere : p ∈ sphere y (clearance P y) := by
    rw [mem_sphere,← e.isometry.dist_eq,e.apply_symm_apply]
    exact mem_sphere.mp hq
  have hpv : M p = v := by dsimp only [M,p]; rwa [e.apply_symm_apply]
  refine ⟨p,hpSphere,hpv,fun z hz hcl => ?_⟩
  have hneg := hlow p (hp.closed_outgoing_gap_subset_farArc hx hproper hy z.property hz hcl)
  rw [hpv] at hneg
  exact hneg.not_gt hvup


/-- Every point of the upper transformed semicircle lifts to a genuine
child pole that avoids every closed outgoing gap when the child's far arc
lies on the lower transformed semicircle. -/
theorem JordanPolygon.exists_childPole_of_upper_point {P : Set Plane} (hp : JordanPolygon P)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hy : y ∈ medialAxis P \ {x})
    (hs : s ∈ sphere x (clearance P x)) (hsafe : s ∉ closedBall y (clearance P y)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : Plane => bishopMobius (e x) (e s) (e w)
    let C := bishopDiskCenter (e x) (e s) (e y) (clearance P y)
    let R := bishopDiskRadius (e x) (e s) (e y) (clearance P y)
    (∀ w ∈ rootMedialFarArc hp hx hproper ⟨y,hy⟩, (M w-C).im < 0) →
    ∀ v ∈ sphere C R, 0 < (v-C).im →
    ∃ p ∈ sphere y (clearance P y), M p = v ∧
      ∀ z : ↥(medialAxis P \ {y}), z.val ∉ connectedComponentIn (medialAxis P \ {y}) x →
        p ∉ closure (medialNearArc hp hy.1 z.property hproper) := by
  intro e M C R
  exact hp.exists_childPole_of_opposite_side hx hproper hy hs hsafe (fun w => (w-C).im)

/-- Once the stopping center has exactly two contacts, computing their
ordered real images determines the cut in every branch chart whose pole
avoids the closed gap. -/
theorem IsDirectedMedialStopFamily.cut_eq_bent_of_two_tips {P : Set Plane}
    (hp : JordanPolygon P) {x r y p a b : Plane} (hx : x ∈ medialAxis P)
    (hr : r ∈ medialAxis P \ {x}) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : y ∉ connectedComponentIn (medialAxis P \ {x}) r)
    (hpS : p ∈ sphere x (clearance P x)) (hpN : p ∉ closure (medialNearArc hp hx hy hproper))
    (hpair : medialContacts P x = {a,b}) {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2)
    {F : Set Curve} (hF : IsDirectedMedialStopFamily hp hx hr hproper α F) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let A := (bishopMobius (e x) (e p) (e a)).re
    let B := (bishopMobius (e x) (e p) (e b)).re
    A < B → ∀ σ ∈ F, cutInterior σ = cutInterior (planeBentCrosscut (e x) (e p) A B α) := by
  intro e A B hAB σ hσ
  obtain ⟨m,hm,δ,hδ,hgap,hL,hU,τ,hτ,he⟩ := hF.exists_top_cut_in_branch_chart
    hp hx hr hy hproper hdiff hpS hpN hα hαπ
  let f := supportCircleRotation (e x) m
  let g := fun z => (bishopMobius (e x) (e p) (f z)).re
  have hcont : Continuous f := by
    change Continuous (fun t => supportCircleRotation (e x) m t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hspan : -δ < δ := by linarith [hδ.1]
  have hav : e p ∉ f '' Icc (-δ) δ := by
    intro h
    have hc := image_closure_subset_closure_image hcont (closure_Ioo hspan.ne |>.symm ▸ h)
    rw [show f '' Ioo (-δ) δ = e '' medialNearArc hp hx hy hproper from hgap.symm] at hc
    have hh := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm hc)
    rw [e.symm_apply_apply,← image_comp,e.symm_comp_self,image_id] at hh
    exact hpN hh
  have hpR : ‖e p-e x‖ = clearance P x := by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hpS
  have hmR : ‖m-e x‖ = clearance P x := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hmono : g (-δ) < g δ := bishopMobius_re_strictMonoOn_rotated_gap
    (hmR ▸ clearance_pos hp.1 hproper hx.1) (hpR.trans hmR.symm) hav
    ⟨le_rfl,hspan.le⟩ ⟨hspan.le,le_rfl⟩ hspan
  have hval {t : ℝ} (ht : f t ∈ e '' medialContacts P x) : g t = A ∨ g t = B := by
    obtain ⟨u,hu,hu'⟩ := ht
    rw [hpair,mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · exact Or.inl (congrArg (fun z => (bishopMobius (e x) (e p) z).re) hu'.symm)
    · exact Or.inr (congrArg (fun z => (bishopMobius (e x) (e p) z).re) hu'.symm)
  have hh : g (-δ) = A ∧ g δ = B := by
    rcases hval hL with h|h <;> rcases hval hU with h'|h' <;> rw [h,h'] at hmono
    · exact (lt_irrefl _ hmono).elim
    · exact ⟨h,h'⟩
    · exact (hAB.not_gt hmono).elim
    · exact (lt_irrefl _ hmono).elim
  obtain ⟨κ,_,huniq⟩ := hF.unique_of_two_contacts hpair
  rw [(huniq σ hσ).trans (huniq τ hτ).symm]
  change cutInterior τ = cutInterior (planeBentCrosscut (e x) (e p) A B α)
  change cutInterior τ = cutInterior (planeBentCrosscut (e x) (e p) (g (-δ)) (g δ) α) at he
  rwa [hh.1,hh.2] at he



/-- A regular two-contact center always has an outward medial continuation.
The antipode of the midpoint of the incoming gap is neither a contact nor
in that gap; an actual maximal open disk covering it supplies a center in
a different punctured branch. -/
theorem JordanPolygon.exists_outward_at_two_contacts {P : Set Plane} (hp : JordanPolygon P)
    {r y a b : Plane} (hr : r ∈ medialAxis P \ {y}) (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (hpair : medialContacts P y = {a,b}) :
    ∃ z : ↥(medialAxis P \ {y}), OutwardMedialStep P r y z.val := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨m,hm,δ,hδ,hgap,ha,hb,hne,havoid⟩ := exists_medialNearArc_rotation hp hy hr hproper
  let f := supportCircleRotation (e y) m
  let q := e.symm (e y-(m-e y))
  have hq : e q = e y-(m-e y) := e.apply_symm_apply _
  have hspan : -δ < δ := by linarith [hδ.1]
  have hqa : f (-δ) ≠ e q := by
    intro he
    apply havoid
    exact ⟨-δ,⟨le_rfl,hspan.le⟩,he.trans hq⟩
  have hqb : f δ ≠ e q := by
    intro he
    apply havoid
    exact ⟨δ,⟨hspan.le,le_rfl⟩,he.trans hq⟩
  have hqS : q ∈ sphere y (clearance P y) := by
    rw [mem_sphere,← e.isometry.dist_eq,hq]
    exact mem_sphere.mp (antipodal_mem_supportCircle hm)
  have hqC : q ∉ medialContacts P y := by
    intro h
    obtain ⟨p,hp,hL⟩ := ha
    obtain ⟨v,hv,hU⟩ := hb
    have hpv : p ≠ v := fun he => hne (hL.symm.trans ((congrArg e he).trans hU))
    rw [hpair,mem_insert_iff,mem_singleton_iff] at h hp hv
    rcases hp with hp|hp <;> rcases hv with hv|hv
    · exact hpv (hp.trans hv.symm)
    · exact h.elim
        (fun h' => hqa (hL.symm.trans (congrArg e (hp.trans h'.symm))))
        (fun h' => hqb (hU.symm.trans (congrArg e (hv.trans h'.symm))))
    · exact h.elim
        (fun h' => hqb (hU.symm.trans (congrArg e (hv.trans h'.symm))))
        (fun h' => hqa (hL.symm.trans (congrArg e (hp.trans h'.symm))))
    · exact hpv (hp.trans hv.symm)
  have hqP := ((sphere_inter_eq_sdiff_medialContacts hp.1
    (clearance_pos hp.1 hproper hy.1)).symm ▸ (show q ∈ sphere y (clearance P y) \ medialContacts P y from ⟨hqS,hqC⟩)).2
  have hqN : q ∉ medialNearArc hp hy hr hproper := by
    intro hh
    have hi := mem_image_of_mem e hh
    rw [show e '' medialNearArc hp hy hr hproper = f '' Ioo (-δ) δ from hgap,hq] at hi
    exact havoid (image_mono Ioo_subset_Icc_self hi)
  have hqP' : q ∈ ⋃ w ∈ medialAxis P, ball w (clearance P w) := hp.iUnion_medialDisks.symm ▸ hqP
  obtain ⟨z,hz,hball⟩ := mem_iUnion₂.mp hqP'
  have hzy : z ≠ y := by
    rintro rfl
    exact (mem_ball.mp hball).ne (mem_sphere.mp hqS)
  let Z : ↥(medialAxis P \ {y}) := ⟨z,hz,hzy⟩
  refine ⟨Z,Z.property,fun h => ?_⟩
  have he := (medialNearArc_eq_iff_puncturedMedialComponent hp hy hr Z.property hproper).mpr h
  exact hqN (he.symm ▸ mem_medialNearArc_of_mem_closedBall hp hy Z.property hproper hqP hqS
    (ball_subset_closedBall hball))


end
end Mo510489
