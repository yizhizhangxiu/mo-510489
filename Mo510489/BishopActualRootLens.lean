import Mo510489.BishopRootLensChart
import Mo510489.BishopRegularStoppingTree
import Mo510489.BishopRootLensAngle

/-!
# The actual root component cut off by a pair of circular sides

Choosing an ordinary medial root and using its two contacts fixes the
two tips. The bounded lens is exactly a connected component after removing
the two cut interiors, with a disk-model bound independent of the polygon.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

noncomputable def rootLensCuts (M : Plane → Plane) (c : ℝ) : Set Curve :=
  Set.range (fun u : Bool => M ∘ rootLensArc c u)

private noncomputable abbrev e := Complex.orthonormalBasisOneI.repr

private theorem rootLens_transported_crosscuts {P : Set Plane} {M : Plane → Plane}
    {c : ℝ} (hc : 0 < c) (hcont : ContinuousOn M (closedBall (e (1/2)) (1/2)))
    (hinj : InjOn M (closedBall (e (1/2)) (1/2))) (h₀ : M 0 ∈ frontier P) (h₁ : M (e 1) ∈ frontier P)
    (hmap : MapsTo M (ball (e (1/2)) (1/2)) P) :
    (∀ u : Bool, IsCrosscut P (M ∘ rootLensArc c u)) ∧
      Disjoint (cutInterior (M ∘ rootLensArc c true)) (cutInterior (M ∘ rootLensArc c false)) := by
  constructor
  · intro u
    have hm : MapsTo (rootLensArc c u) interval (closedBall (e (1/2)) (1/2)) :=
      fun _ ht => rootLensArc_mem_closedDisk hc u ht
    refine ⟨hcont.comp (rootLensArc_cont hc u) hm, hinj.comp (rootLensArc_injective c u).injOn hm,
      ?_,?_,fun t ht => hmap (rootLensArc_interior_mem hc u ht)⟩
    · simpa only [Function.comp_apply,(rootLensArc_start_end hc u).1] using h₀
    · simpa only [Function.comp_apply,(rootLensArc_start_end hc u).2] using h₁
  · apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,he⟩
    have hh := hinj (rootLensArc_mem_closedDisk hc false ⟨hs.1.le,hs.2.le⟩)
      (rootLensArc_mem_closedDisk hc true ⟨ht.1.le,ht.2.le⟩) he
    exact disjoint_left.mp (rootLensArc_interiors_disjoint hc) ⟨t,ht,rfl⟩ ⟨s,hs,hh⟩

private theorem rootLens_is_component {P : Set Plane} (ho : IsOpen P) {M : Plane → Plane}
    {c : ℝ} (hc : 0 < c) (hcont : ContinuousOn M (closedBall (e (1/2)) (1/2)))
    (hinj : InjOn M (closedBall (e (1/2)) (1/2))) (h₀ : M 0 ∈ frontier P) (h₁ : M (e 1) ∈ frontier P)
    (hmap : MapsTo M (ball (e (1/2)) (1/2)) P)
    (hopen : IsOpen (M '' rootLens c)) (hconn : IsPreconnected (M '' rootLens c))
    {z : Plane} (hz : z ∈ M '' rootLens c) :
    connectedComponentIn (remainder P (rootLensCuts M c)) z = M '' rootLens c := by
  let W := M '' rootLens c
  let R := remainder P (rootLensCuts M c)
  have hWR : W ⊆ R := by
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨hmap (rootLens_subset_refDisk hc hp),?_⟩
    intro hcut
    obtain ⟨γ,hγ⟩ := mem_iUnion.mp hcut
    obtain ⟨hγ,hmem⟩ := mem_iUnion.mp hγ
    obtain ⟨u,rfl⟩ := hγ
    obtain ⟨t,ht,he⟩ := hmem
    have hh := hinj (rootLensArc_mem_closedDisk hc u ⟨ht.1.le,ht.2.le⟩)
      (ball_subset_closedBall (rootLens_subset_refDisk hc hp)) he
    exact rootLensArc_notMem_rootLens hc u t (hh.symm ▸ hp)
  have hK : IsClosed (M '' rootClosedLens c) :=
    ((isCompact_rootClosedLens c).image_of_continuousOn (hcont.mono (rootClosedLens_subset_closedDisk hc))).isClosed
  have hcl : closure W ⊆ M '' rootClosedLens c :=
    hK.closure_subset_iff.mpr (image_mono (rootLens_subset_closedLens c))
  have hrel : closure W ∩ R ⊆ W := by
    rintro p ⟨hp,hR⟩
    obtain ⟨s,hs,rfl⟩ := hcl hp
    rcases rootClosedLens_cases hc hs with h|⟨u,t,ht,rfl⟩
    · exact mem_image_of_mem M h
    · exfalso
      by_cases h₀' : t = 0
      · exact h₀.2 (ho.interior_eq.symm ▸ (by simpa only [h₀',(rootLensArc_start_end hc u).1] using hR.1))
      by_cases h₁' : t = 1
      · exact h₁.2 (ho.interior_eq.symm ▸ (by simpa only [h₁',(rootLensArc_start_end hc u).2] using hR.1))
      apply hR.2
      apply mem_iUnion.mpr
      refine ⟨M ∘ rootLensArc c u,mem_iUnion.mpr ⟨mem_range_self u,?_⟩⟩
      exact ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm h₀'),lt_of_le_of_ne ht.2 h₁'⟩,rfl⟩
  have hzR := hWR hz
  apply Set.Subset.antisymm _ (hconn.subset_connectedComponentIn hz hWR)
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
    ⟨z,mem_connectedComponentIn hzR,hz⟩
  exact fun _ h => hrel ⟨h.1,connectedComponentIn_subset R z h.2⟩

/-- The geometric root data for the specified support center and ordered tips. -/
def IsRootLensComponentFor (P : Set Plane) (c : ℝ) (x a b : Plane) (D : ℝ≥0) (M : Plane → Plane) : Prop :=
        let W := M '' rootLens c
        (∀ u : Bool, IsCrosscut P (M ∘ rootLensArc c u) ∧
           (M ∘ rootLensArc c u) 0 = a ∧ (M ∘ rootLensArc c u) 1 = b) ∧
        Disjoint (cutInterior (M ∘ rootLensArc c true)) (cutInterior (M ∘ rootLensArc c false)) ∧
        W ⊆ ball x (clearance P x) ∧ W.Nonempty ∧
        (∀ z ∈ W, connectedComponentIn (remainder P (rootLensCuts M c)) z = W) ∧
        ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
          LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = W

def IsRootLensComponent (P : Set Plane) (c : ℝ) (x a b : Plane) (D : ℝ≥0) : Prop :=
  ∃ α β γ δ : ℂ, α*δ-β*γ ≠ 0 ∧ IsRootLensComponentFor P c x a b D (fractionalLinearPlane α β γ δ)
/-- The common bound can be chosen before specifying the polygon, its root,
or its two contacts. In particular no second choice of root is necessary. -/
theorem rootLens_component_at_contacts_explicit {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ P : Set Plane, JordanPolygon P → ∀ x a b : Plane,
      a ∈ medialContacts P x → b ∈ medialContacts P x → a ≠ b → ∃ t : ℝ, IsRootLensComponentFor P c x a b D
        (fractionalLinearPlane (e.symm a*t-2*Complex.I*(e.symm a-e.symm x)) (e.symm a*Complex.I) t Complex.I) := by
  obtain ⟨D,hD,hmodels⟩ := rootLens_mobius_diskModels hc
  refine ⟨D,hD,?_⟩
  intro P hp x a b ha hb hab
  obtain ⟨α,β,γ,δ,_,hcont,hinj,h₀,h₁,hmap,t,rfl,rfl,rfl,rfl⟩ := exists_rootLens_chart_of_contacts_explicit ha hb hab
  let M := fractionalLinearPlane (e.symm a*t-2*Complex.I*(e.symm a-e.symm x)) (e.symm a*Complex.I) t Complex.I
  have h₀' : M 0 ∈ frontier P := by
    dsimp only [M]
    rw [h₀]
    exact ha.1
  have h₁' : M (e 1) ∈ frontier P := by
    dsimp only [M]
    rw [h₁]
    exact hb.1
  have hmapP := hmap.mono_right (ball_clearance_subset P x)
  have hcuts := rootLens_transported_crosscuts hc hcont hinj h₀' h₁' hmapP
  have hW : M '' rootLens c ⊆ ball x (clearance P x) := by
    rintro _ ⟨p,hp,rfl⟩
    exact hmap (rootLens_subset_refDisk hc hp)
  have hax : e.symm a ≠ e.symm x := by
    intro he
    have h₁ := mem_sphere.mp ha.2
    have h₂ := mem_sphere.mp hb.2
    have hax := e.symm.injective he
    rw [hax,dist_self] at h₁
    exact hab (hax.trans (dist_eq_zero.mp (h₂.trans h₁.symm)).symm)
  have hdet : (e.symm a*t-2*Complex.I*(e.symm a-e.symm x))*Complex.I - (e.symm a*Complex.I)*t ≠ 0 := by
    intro he
    apply sub_ne_zero.mpr hax
    linear_combination he/2 + (e.symm a-e.symm x)*Complex.I_sq
  obtain ⟨H,l,k,hl,hk,hH,hI,hbound,hE⟩ := hmodels _ _ _ _ hdet (isBounded_ball.subset hW)
  refine ⟨t,?_,hcuts.2,hW,?_,?_,H,l,k,hl,hk,hH,hI,hbound,hE⟩
  · intro u
    exact ⟨hcuts.1 u, by simpa only [Function.comp_apply,(rootLensArc_start_end hc u).1] using h₀,
      by simpa only [Function.comp_apply,(rootLensArc_start_end hc u).2] using h₁⟩
  · rw [← hE]
    exact (nonempty_ball.mpr (by norm_num)).image H
  · apply rootLens_is_component hp.1 hc hcont hinj h₀' h₁' hmapP
    · rw [← hE]; exact H.isOpenMap _ isOpen_ball
    · rw [← hE]
      exact (convex_ball (0:Plane) 1).isPreconnected.image _ H.continuous.continuousOn

theorem rootLens_component_at_contacts {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ P : Set Plane, JordanPolygon P → ∀ x a b : Plane,
      a ∈ medialContacts P x → b ∈ medialContacts P x → a ≠ b → IsRootLensComponent P c x a b D := by
  obtain ⟨D,hD,h⟩ := rootLens_component_at_contacts_explicit hc
  refine ⟨D,hD,?_⟩
  intro P hp x a b ha hb hab
  obtain ⟨t,ht⟩ := h P hp x a b ha hb hab
  have hax : e.symm a ≠ e.symm x := by
    intro he
    have h₁ := mem_sphere.mp ha.2
    have h₂ := mem_sphere.mp hb.2
    have hax := e.symm.injective he
    rw [hax,dist_self] at h₁
    exact hab (hax.trans (dist_eq_zero.mp (h₂.trans h₁.symm)).symm)
  refine ⟨_,_,_,_,?_,ht⟩
  intro he
  apply sub_ne_zero.mpr hax
  linear_combination he/2 + (e.symm a-e.symm x)*Complex.I_sq

/-- For a fixed root cap, every Jordan polygon with an ordinary two-contact
root has two disjoint genuine crosscut interiors, hitting the actual contacts.
Their intermediate component is the chart image of the root lens and has a
disk model with a uniform distortion product. -/
theorem JordanPolygon.exists_rootLens_component {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ P : Set Plane, JordanPolygon P → P ≠ univ →
      ∃ x ∈ medialAxis P, ∃ a b : Plane, a ≠ b ∧ medialContacts P x = {a,b} ∧
      ∃ α β γ δ : ℂ, α*δ-β*γ ≠ 0 ∧
        let M := fractionalLinearPlane α β γ δ
        let W := M '' rootLens c
        (∀ u : Bool, IsCrosscut P (M ∘ rootLensArc c u) ∧
           (M ∘ rootLensArc c u) 0 = a ∧ (M ∘ rootLensArc c u) 1 = b) ∧
        Disjoint (cutInterior (M ∘ rootLensArc c true)) (cutInterior (M ∘ rootLensArc c false)) ∧
        W ⊆ ball x (clearance P x) ∧ W.Nonempty ∧
        (∀ z ∈ W, connectedComponentIn (remainder P (rootLensCuts M c)) z = W) ∧
        ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
          LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = W := by
  obtain ⟨D,hD,h⟩ := rootLens_component_at_contacts hc
  refine ⟨D,hD,?_⟩
  intro P hp hproper
  obtain ⟨x,hx,a,b,hab,hpair⟩ := hp.exists_two_contact_root hproper
  exact ⟨x,hx,a,b,hab,hpair,h P hp x a b (hpair ▸ (by simp)) (hpair ▸ (by simp)) hab⟩

/-- Use the actual root and the actual contacts stored by the stopping tree.
The cap parameter is chosen to meet the supporting circle at angle α. -/
theorem RegularMedialStoppingTree.rootLens_component {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ {P : Set Plane} {hp : JordanPolygon P} {hne : P ≠ univ} {lo hi : ℝ}
      (T : RegularMedialStoppingTree hp hne lo hi α) (a b : Plane),
      a ≠ b → medialContacts P T.root.val = {a,b} →
      IsRootLensComponent P (Real.tan α / 2) T.root.val a b D := by
  obtain ⟨D,hD,h⟩ := rootLens_component_at_contacts (show 0 < Real.tan α / 2 from
    div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num))
  refine ⟨D,hD,?_⟩
  intro P hp hne lo hi T a b hab hpair
  exact h P hp T.root.val a b (hpair ▸ (by simp)) (hpair ▸ (by simp)) hab

/-- The same two physical crosscuts exhibit the prescribed endpoint angle
and the certified component for the root selected in this tree. -/
theorem RegularMedialStoppingTree.rootLens_component_with_angle {α : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ {P : Set Plane} {hp : JordanPolygon P} {hne : P ≠ univ} {lo hi : ℝ}
      (T : RegularMedialStoppingTree hp hne lo hi α) (a b : Plane),
      a ≠ b → medialContacts P T.root.val = {a,b} → ∃ t : ℝ,
      let x := T.root.val
      let A := e.symm a
      let X := e.symm x
      let c := Real.tan α/2
      let M := fractionalLinearPlane (A*t-2*Complex.I*(A-X)) (A*Complex.I) t Complex.I
      IsRootLensComponentFor P c x a b D M ∧
        ∀ u : Bool, ∃ v : Plane, v ≠ 0 ∧ HasDerivAt (M ∘ rootLensArc c u) v 0 ∧
          |inner ℝ v (a-x)| = Real.sin α * ‖v‖ * clearance P x := by
  obtain ⟨D,hD,h⟩ := rootLens_component_at_contacts_explicit (show 0 < Real.tan α / 2 from
    div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num))
  refine ⟨D,hD,?_⟩
  intro P hp hne lo hi T a b hab hpair
  have ha : a ∈ medialContacts P T.root.val := hpair ▸ (by simp)
  have hb : b ∈ medialContacts P T.root.val := hpair ▸ (by simp)
  obtain ⟨t,ht⟩ := h P hp T.root.val a b ha hb hab
  have hR : ‖e.symm a - e.symm T.root.val‖ = clearance P T.root.val := by
    rw [← dist_eq_norm,e.symm.isometry.dist_eq]; exact ha.2
  have hax : e.symm a ≠ e.symm T.root.val :=
    sub_ne_zero.mp (norm_ne_zero_iff.mp (hR.trans_gt (clearance_pos hp.1 hne T.root.property.1)).ne')
  refine ⟨t,ht,?_⟩
  intro u
  obtain ⟨v,hv,hd,hangle⟩ := rootLensChart_radial_angle hax t hα hαπ u
  exact ⟨v,hv,hd,by simpa only [e.apply_symm_apply,hR] using hangle⟩

end Mo510489