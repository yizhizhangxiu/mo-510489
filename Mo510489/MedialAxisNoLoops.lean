import Mo510489.MedialAxisComplement
import Mo510489.MedialAxisGraph
import Mo510489.MedialAxisRetraction
import Mo510489.SchoenfliesBridge
import Mathlib.Analysis.Normed.Module.Connected

/-! # The polygonal medial axis contains no simple closed curve -/

namespace Mo510489

open Set Metric
open scoped Topology
open OMA.S_mo_510489

noncomputable section

private theorem isPathConnected_compl_unitBall : IsPathConnected (ball (0 : Plane) 1)ᶜ := by
  have hsphere : IsPathConnected (sphere (0 : Plane) 1) :=
    isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [Plane]) _ zero_le_one
  have hs : sphere (0 : Plane) 1 ⊆ (ball (0 : Plane) 1)ᶜ := fun x hx hx' =>
    (mem_ball_zero_iff.mp hx').ne (mem_sphere_zero_iff_norm.mp hx)
  obtain ⟨z, hz, hjoin⟩ := hsphere
  refine ⟨z, hs hz, ?_⟩
  intro x hx
  have hnorm : 1 ≤ ‖x‖ := le_of_not_gt (fun h => hx (mem_ball_zero_iff.mpr h))
  have hpos : 0 < ‖x‖ := zero_lt_one.trans_le hnorm
  let u := ‖x‖⁻¹
  have hu : 0 < u := inv_pos.mpr hpos
  have hu' : u ≤ 1 := inv_le_one_of_one_le₀ hnorm
  have hus : u • x ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hu]
    exact inv_mul_cancel₀ hpos.ne'
  have hj : JoinedIn (Icc u 1) u 1 := ((convex_Icc u 1).isPathConnected ⟨u, le_rfl, hu'⟩).joinedIn
    u ⟨le_rfl, hu'⟩ 1 ⟨hu', le_rfl⟩
  have hj' := hj.map (f := fun t : ℝ => t • x) (continuous_id.smul continuous_const)
  have hrad : (fun t : ℝ => t • x) '' Icc u 1 ⊆ (ball (0 : Plane) 1)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ h
    have hn := mem_ball_zero_iff.mp h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu.le.trans ht.1)] at hn
    have hm := mul_le_mul_of_nonneg_right ht.1 hpos.le
    rw [show u * ‖x‖ = 1 from inv_mul_cancel₀ hpos.ne'] at hm
    exact hn.not_ge hm
  exact ((hjoin hus).mono hs).trans (by simpa using hj'.mono hrad)

theorem JordanPolygon.isPathConnected_compl_medialAxis {P : Set Plane} (hp : JordanPolygon P) :
    IsPathConnected (medialAxis P)ᶜ := by
  obtain ⟨e, he⟩ := hp.exists_planeHomeomorph_image_ball
  have hproper : P ≠ univ := hp.2.1.isCompact_closure.ne_univ ∘ (fun h => by rw [h, closure_univ])
  have hcomp : Pᶜ = e '' (ball (0 : Plane) 1)ᶜ := by
    rw [← he, e.image_compl]
  exact Mo510489.isPathConnected_compl_medialAxis hp.1 hproper
    (hcomp.symm ▸ isPathConnected_compl_unitBall.image e.continuous)

/-- A simple closed curve in a polygonal medial axis would separate its
path-connected complement, by ambient Jordan–Schönflies. -/
theorem JordanPolygon.no_sphereHomeomorph_subset_medialAxis {P C : Set Plane} (hp : JordanPolygon P)
    (hC : C ⊆ medialAxis P) : IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨F, hF⟩ := polygonSphereExtension_of_schoenflies e
  let W := F.symm '' (medialAxis P)ᶜ
  have hw : IsPathConnected W := hp.isPathConnected_compl_medialAxis.image F.symm.continuous
  have hproper : P ≠ univ := hp.2.1.isCompact_closure.ne_univ ∘ (fun h => by rw [h, closure_univ])
  have hinside : ∃ x ∈ W, ‖x‖ < 1 := by
    by_contra! h
    have hsub : F '' ball (0 : Plane) 1 ⊆ medialAxis P := by
      rintro _ ⟨x, hx, rfl⟩
      by_contra hxm
      have hxw : x ∈ W := ⟨F x, hxm, F.symm_apply_apply x⟩
      exact (mem_ball_zero_iff.mp hx).not_ge (h x hxw)
    have h0 : F 0 ∈ F '' ball (0 : Plane) 1 := mem_image_of_mem F (mem_ball_self zero_lt_one)
    have hi := interior_mono hsub
    rw [(F.isOpenMap _ isOpen_ball).interior_eq, interior_medialAxis_eq_empty hp.1 hproper] at hi
    exact hi h0
  have houtside : ∃ y ∈ W, 1 < ‖y‖ := by
    let K := F.symm '' closure P ∪ closedBall (0 : Plane) 1
    have hK : IsCompact K := (hp.2.1.isCompact_closure.image F.symm.continuous).union (isCompact_closedBall _ _)
    obtain ⟨y, hy⟩ := nonempty_compl.mpr hK.ne_univ
    have hy' : F y ∉ medialAxis P := fun hm => hy (Or.inl ⟨F y, subset_closure hm.1, F.symm_apply_apply y⟩)
    exact ⟨y, ⟨F y, hy', F.symm_apply_apply y⟩,
      lt_of_not_ge (fun h => hy (Or.inr (mem_closedBall_zero_iff.mpr h)))⟩
  obtain ⟨x, hx, hx'⟩ := hinside
  obtain ⟨y, hy, hy'⟩ := houtside
  have horder : OrdConnected ((fun z : Plane => ‖z‖) '' W) :=
    (hw.isConnected.isPreconnected.image _ continuous_norm.continuousOn).ordConnected
  obtain ⟨z, hz, hz'⟩ := horder.out (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ⟨hx'.le, hy'.le⟩
  obtain ⟨w, hw', rfl⟩ := hz
  have hs : F.symm w ∈ sphere (0 : Plane) 1 := mem_sphere_zero_iff_norm.mpr hz'
  exact hw' (hC (hF ▸ ⟨F.symm w, hs, F.apply_symm_apply w⟩))

/-- Near a boundary point of the closure, every other closure point is
already on the open medial axis. -/
private theorem eventually_mem_medialAxis_of_mem_closure_diff {P : Set Plane}
    (hp : JordanPolygon P) (x : Plane) :
    ∀ᶠ y in 𝓝 x, y ∈ closure (medialAxis P) \ {x} → y ∈ medialAxis P := by
  obtain ⟨m, v, _, hcover⟩ := hp.exists_medialAxis_boundary_vertex_cover
  obtain ⟨n, w, _, _, hF, hne, _⟩ := hp.exists_indexed_frontier
  have hclosed : IsClosed (range v \ {x}) := ((finite_range v).sdiff).isClosed
  have hstay : ∀ᶠ y in 𝓝 x, y ∉ range v \ {x} :=
    hclosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  filter_upwards [hstay] with y hy hz
  have hyP : y ∈ P := by
    by_contra h
    exact hy ⟨hcover ⟨hz.1, h⟩, hz.2⟩
  have hproper : P ≠ univ := hp.2.1.isCompact_closure.ne_univ ∘ (fun h => by rw [h, closure_univ])
  exact medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne hyP hz.1

/-- Adding the boundary leaves does not create a simple closed curve. -/
theorem JordanPolygon.no_sphereHomeomorph_subset_closure_medialAxis {P C : Set Plane}
    (hp : JordanPolygon P) (hC : C ⊆ closure (medialAxis P)) :
    IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C) := by
  refine ⟨fun e => ?_⟩
  by_cases hsub : C ⊆ medialAxis P
  · exact (hp.no_sphereHomeomorph_subset_medialAxis hsub).false e
  obtain ⟨x, hxC, hxM⟩ := Set.not_subset.mp hsub
  have hx := hC hxC
  have hxP : x ∉ P := by
    obtain ⟨n, w, _, _, hF, hne, _⟩ := hp.exists_indexed_frontier
    have hproper : P ≠ univ := hp.2.1.isCompact_closure.ne_univ ∘ (fun h => by rw [h, closure_univ])
    exact fun h => hxM (medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne h hx)
  obtain ⟨d, hd, hlocal⟩ := hp.exists_positiveRay_of_medialAxis_boundary hx hxP
  let A := closure (medialAxis P) \ {x}
  have hray : ∀ᶠ y in 𝓝 x, y ∈ A → ∃ t : ℝ, 0 < t ∧ y = x + t • d := by
    filter_upwards [eventually_mem_medialAxis_of_mem_closure_diff hp x, hlocal] with y hy hy' hz
    exact hy' (hy hz)
  let h := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans
    (planeUnitSphereHomeomorph.symm.trans e)
  let q := h.symm ⟨x, hxC⟩
  let f (t : ℝ) : Plane := (h (q + (t : AddCircle (1 : ℝ)))).val
  have hf : Continuous f := continuous_subtype_val.comp
    (h.continuous.comp (continuous_const.add (AddCircle.continuous_mk' (1 : ℝ))))
  have hf₀ : f 0 = x := by simp [f, q]
  have hf₁ : f 1 = x := by simpa [f, AddCircle.coe_period] using hf₀
  have hinj : InjOn f (Ico (0 : ℝ) 1) := by
    intro s hs t ht he
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := 1)
      (by simpa using hs) (by simpa using ht)).mp (add_left_cancel (h.injective (Subtype.ext he)))
  have hmem : f '' Ioo (0 : ℝ) 1 ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hC (h _).property, ?_⟩
    intro he
    have ht0 := hinj ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_lt_one⟩ (he.trans hf₀.symm)
    exact ht.1.ne' ht0
  obtain ⟨R, hR, hR'⟩ := ray_initial_subset_of_endpoint hd hray hf (show (0 : ℝ) < 1 / 2 by norm_num)
    (Or.inl hf₀) ((image_mono (Ioo_subset_Ioo_right (by norm_num))).trans hmem)
  obtain ⟨S, hS, hS'⟩ := ray_initial_subset_of_endpoint hd hray hf (show (1 / 2 : ℝ) < 1 by norm_num)
    (Or.inr hf₁) ((image_mono (Ioo_subset_Ioo_left (by norm_num))).trans hmem)
  let r := min R S / 2
  have hr : 0 < r := half_pos (lt_min hR hS)
  have hstep := half_lt_self (lt_min hR hS)
  obtain ⟨s, hs, hs'⟩ := hR' r ⟨hr, hstep.trans_le (min_le_left _ _)⟩
  obtain ⟨t, ht, ht'⟩ := hS' r ⟨hr, hstep.trans_le (min_le_right _ _)⟩
  have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans (by norm_num)⟩
  have htI : t ∈ Ico (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1.le, ht.2⟩
  exact (hs.2.trans ht.1).ne (hinj hsI htI (hs'.trans ht'.symm))

/-- Each added boundary vertex can be reached along its incident arc.
The closed medial axis is therefore path-connected. -/
theorem JordanPolygon.isPathConnected_closure_medialAxis {P : Set Plane} (hp : JordanPolygon P) :
    IsPathConnected (closure (medialAxis P)) := by
  obtain ⟨J, f, a, b, vertices, _, hf, _, _, hmed, hclosure, _, hleaf⟩ :=
    hp.exists_medialAxis_embedded_graph_with_boundary_leaves
  obtain ⟨z, hz, hpath⟩ := hp.isSimplyConnected_medialAxis.isPathConnected
  refine ⟨z, subset_closure hz, ?_⟩
  intro x hx
  have hreach (j : J) (hxj : x ∈ f j '' Icc (a j) (b j)) :
      JoinedIn (closure (medialAxis P)) z x := by
    have hab := (hf j).2.2.1
    let s := (a j + b j) / 2
    have hs : s ∈ Ioo (a j) (b j) := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hsm : f j s ∈ medialAxis P := hmed.symm ▸ Or.inr (mem_iUnion.mpr ⟨j, s, hs, rfl⟩)
    have hxsub : f j '' Icc (a j) (b j) ⊆ closure (medialAxis P) :=
      fun _ hy => hclosure.symm ▸ Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
    have hpc : IsPathConnected (f j '' Icc (a j) (b j)) :=
      ((convex_Icc _ _).isPathConnected ⟨s, hs.1.le, hs.2.le⟩).image (hf j).1
    exact ((hpath hsm).mono subset_closure).trans
      ((hpc.joinedIn (f j s) (mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩) x hxj).mono hxsub)
  rw [hclosure] at hx
  rcases hx with hx | hx
  · by_cases hxP : x ∈ P
    · exact (hpath (hmed.symm ▸ Or.inl ⟨hx, hxP⟩)).mono subset_closure
    · obtain ⟨j, hends, _⟩ := hleaf x hx hxP
      have hab := (hf j).2.2.1
      exact hreach j (hends.elim (fun he => ⟨a j, ⟨le_rfl, hab.le⟩, he⟩)
        (fun he => ⟨b j, ⟨hab.le, le_rfl⟩, he⟩))
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact hreach j hj

end

end Mo510489
