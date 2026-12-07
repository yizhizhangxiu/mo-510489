import Mo510489.BishopTreeArrival
import Mo510489.BishopNormalizedDisks

/-! # Choosing a stopping threshold away from multiple-contact centers -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

noncomputable section

/-- A polygon has only finitely many medial centers whose contact set
fails to be a pair of distinct points. The edge parametrizations can
have additional exceptional parameters beyond the graph vertices. -/
theorem JordanPolygon.finite_multiple_contact_centers {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) :
    {z ∈ medialAxis P | ¬ ∃ a b : Plane, a ≠ b ∧ medialContacts P z = {a,b}}.Finite := by
  classical
  obtain ⟨E,_,hcover,_,_,hquad⟩ := hp.exists_medialAxis_tree_with_quadratic ∅
  let : Finite E.Edge := E.finite_edge
  obtain ⟨m,v,_,_,hfront,_,_⟩ := hp.exists_indexed_frontier
  choose cuts hcuts using fun j => (hquad j).exists_two_contact_edge_cells hp.1 hproper hfront
    (E.injective_curve j) (E.continuous_curve j)
  let bad := (E.vertices : Set Plane) ∪ ⋃ j, E.curve j '' (cuts j : Set ℝ)
  have hfin : bad.Finite := E.vertices.finite_toSet.union
    (Set.finite_iUnion (fun j => (cuts j).finite_toSet.image (E.curve j)))
  apply hfin.subset
  rintro z ⟨hz,hbad⟩
  rcases hcover ▸ hz with hv | he
  · exact Or.inl hv.1
  obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp he
  by_cases htbad : t ∈ cuts j
  · exact Or.inr (mem_iUnion.mpr ⟨j,mem_image_of_mem _ htbad⟩)
  obtain ⟨left,_,htcell⟩ := exists_signInterval_of_notMem_cuts htbad
  obtain ⟨i,k,hpair⟩ := hcuts j left t htcell hz
  obtain ⟨hEq,hne⟩ := hpair t htcell hz.1
  exact (hbad ⟨_,_,hne,hEq⟩).elim

/-- In every prescribed nonempty threshold interval one can choose a
level for a fixed root and pole such that every hit, on every branch,
is a center with precisely two distinct contacts. -/
theorem JordanPolygon.exists_two_contact_threshold {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ)
    {κ₀ κ₁ : ℝ} (hlt : κ₀ < κ₁) :
    ∃ κ ∈ Ioo κ₀ κ₁, ∀ z : ↥(medialAxis P \ {x}), rootFarArcSineMax hp hx hproper q z = κ →
      ∃ a b : Plane, a ≠ b ∧ medialContacts P z.val = {a,b} := by
  classical
  let E := {z ∈ medialAxis P | ¬ ∃ a b : Plane, a ≠ b ∧ medialContacts P z = {a,b}}
  let B := (Subtype.val : ↥(medialAxis P \ {x}) → Plane) ⁻¹' E
  have hfin : B.Finite := (hp.finite_multiple_contact_centers hproper).preimage
    (fun _ _ _ _ h => Subtype.ext h)
  have hvals := hfin.image (rootFarArcSineMax hp hx hproper q)
  obtain ⟨κ,hκ,havoid⟩ := (Ioo_infinite hlt).exists_notMem_finset hvals.toFinset
  refine ⟨κ,hκ,?_⟩
  intro z he
  by_contra hbad
  apply havoid
  exact hvals.mem_toFinset.mpr ⟨z,⟨z.property.1,hbad⟩,he⟩

/-- Below sine one, a maximum of the angle on a far arc is attained at a
boundary contact. At a noncontact maximizer the real part of the moving
normalized point would have a local extremum. Its tangent would be vertical. -/
theorem JordanPolygon.farArcSineMax_attained_at_contact {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (y : ↥(medialAxis P \ {x}))
    (q : Plane) (hqx : q ≠ x) (hsafe : q ∉ closedBall y.val (clearance P y.val)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := rootFarArcSineMax hp hx hproper (e q) y
    M < 1 → ∃ a ∈ medialContacts P y.val, a ∈ rootMedialFarArc hp hx hproper y ∧
      bishopTangentSine (e x) (e q) (e a) (Complex.I*(e a-e y.val)) = M := by
  intro e M hsmall
  let F := rootMedialFarArc hp hx hproper y
  let inv := bishopMobius (e x) (e q)
  let R := clearance P y.val
  let C := bishopDiskCenter (e x) (e q) (e y.val) R
  let r := bishopDiskRadius (e x) (e q) (e y.val) R
  let val := fun z : Plane => bishopTangentSine (e x) (e q) (e z) (Complex.I*(e z-e y.val))
  have hpq := e.injective.ne hqx
  have hqF : e q ∉ e '' F := by
    rintro ⟨z,hz,he⟩
    exact hsafe (e.injective he ▸ sphere_subset_closedBall hz.1)
  obtain ⟨a,ha,hm⟩ := exists_isMaxOn_bishopFarArcSine hp y.property.1
    ⟨hx,fun he => y.property.2 he.symm⟩ hproper hpq hqF
  have hgreat : IsGreatest (val '' F) (val a) := by
    refine ⟨mem_image_of_mem _ ha,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hm hv
  have heq : val a = M := hgreat.csSup_eq.symm
  refine ⟨a,?_,ha,heq⟩
  by_contra hnot
  let N := medialNearArc hp y.property.1 ⟨hx,fun he => y.property.2 he.symm⟩ hproper
  let S := sphere y.val R \ medialContacts P y.val
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp y.property.1
    ⟨hx,fun he => y.property.2 he.symm⟩ hproper
  obtain ⟨⟨b,hb,hN⟩,_⟩ := overlapNearArc_spec hp.1 hproper y.property.1 v
  have hNc : N = connectedComponentIn S b := hv.symm.trans hN
  have hav : a ∉ closure N := by
    intro h
    apply ha.2
    change a ∈ N
    rw [hNc] at h ⊢
    have hpc : IsPreconnected (insert a (connectedComponentIn S b)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert ..) (insert_subset h subset_closure)
    have hS : a ∈ S := ⟨ha.1,hnot⟩
    exact hpc.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hb))
      (insert_subset hS (connectedComponentIn_subset S b)) (mem_insert ..)
  have hR := clearance_pos hp.1 hproper y.property.1.1
  have hgap : R < ‖e y.val-e q‖ := by
    rw [← dist_eq_norm,e.isometry.dist_eq,dist_comm]
    exact lt_of_not_ge hsafe
  have hΔ : 0 < diskPolePower (e q) (e y.val) R :=
    sub_pos.mpr ((sq_lt_sq₀ hR.le (norm_nonneg _)).mpr hgap)
  have hr : 0 < r := by
    change 0 < 2*‖e q-e x‖*R/diskPolePower (e q) (e y.val) R
    exact div_pos (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))) hR) hΔ
  have hshape {w : Plane} (hw : w ∈ sphere y.val R) : val w = |(inv (e w)-C).re|/r := by
    apply bishopTangentSine_of_transformed_circle hR hΔ
    rwa [mem_sphere,e.isometry.dist_eq]
  let u := fun t => supportCircleRotation (e y.val) (e a) t
  have hu₀ : u 0 = e a := by simp [u,supportCircleRotation_apply]
  have haR : ‖e a-e y.val‖ = R := by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp ha.1
  have huS (t : ℝ) : e.symm (u t) ∈ sphere y.val R := by
    rw [mem_sphere,← e.isometry.dist_eq,e.apply_symm_apply,dist_eq_norm]
    simp [u,supportCircleRotation_apply,Complex.norm_exp,Complex.mul_re,haR]
  have huc : Continuous u := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]; fun_prop
  have hfar : ∀ᶠ t in nhds (0 : ℝ), e.symm (u t) ∈ F := by
    have h := (e.symm.continuous.comp huc).continuousAt (x := (0:ℝ))
    have h' := h (isClosed_closure.isOpen_compl.mem_nhds
      (show e.symm (u 0) ∉ closure N by simpa [hu₀] using hav))
    filter_upwards [h'] with t ht
    exact ⟨huS t,fun h => ht (subset_closure h)⟩
  let L := (bishopMobiusDeriv (e x) (e q) (e a))*(Complex.I*(e a-e y.val))
  let f := fun t => (inv (u t)-C).re
  have he' : ∀ᶠ t in nhds (0 : ℝ), |f t| ≤ |f 0| := by
    filter_upwards [hfar] with t ht
    have hh := hm ht
    change val (e.symm (u t)) ≤ val a at hh
    rw [hshape (huS t),hshape ha.1,e.apply_symm_apply] at hh
    simpa [f,hu₀] using (div_le_div_iff_of_pos_right hr).mp hh
  have hcoe : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) 0
    exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have huD : HasDerivAt u (Complex.I*(e a-e y.val)) 0 := by
    have hexp := (Complex.hasDerivAt_exp ((0 : ℂ)*Complex.I)).comp (0 : ℝ) (hcoe.mul_const Complex.I)
    have hd := (hexp.const_mul (e a-e y.val)).const_add (e y.val)
    convert! hd using 1
    · funext t; simp [u,supportCircleRotation_apply]
    · simp; ring
  have haneq : e a ≠ e q := fun h => hqF ⟨a,ha,h⟩
  have hd := hasDerivAt_bishopMobius_curve (x := e x) huD (hu₀ ▸ haneq)
  rw [hu₀] at hd
  have hder : HasDerivAt f L.re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hd.sub_const C)
  have hre : L.re = 0 := by
    rcases le_or_gt 0 (f 0) with h|h
    · apply IsLocalMax.hasDerivAt_eq_zero _ hder
      filter_upwards [he'] with t ht
      exact (le_abs_self _).trans (by rwa [abs_of_nonneg h] at ht)
    · apply IsLocalMin.hasDerivAt_eq_zero _ hder
      filter_upwards [he'] with t ht
      have hh := neg_abs_le (f t)
      rw [abs_of_neg h] at ht
      linarith
  have hL : L ≠ 0 := mul_ne_zero (bishopMobiusDeriv_ne_zero hpq haneq)
    (mul_ne_zero Complex.I_ne_zero (norm_pos_iff.mp (haR ▸ hR)))
  have hv1 : val a = 1 := by
    change |L.im|/‖L‖ = 1
    rw [Complex.abs_im_eq_norm.mpr hre,div_self (norm_ne_zero_iff.mpr hL)]
  exact hsmall.ne (heq.symm.trans hv1)

end

end Mo510489
