import Mo510489.MedialAxisDisks
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.LocallyConstant.Basic

/-! # Near arcs of intersecting medial disks -/

namespace Mo510489

open Set Metric
open scoped InnerProductSpace Topology
open OMA.S_mo_510489

noncomputable section

/-- Two medial disks at different centers cannot contain one another. -/
theorem medialDisk_strict_radius_bounds {P : Set Plane} (ho : IsOpen P) (hproper : P ≠ univ)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P) (hne : x ≠ y) :
    clearance P y < clearance P x + dist x y ∧ clearance P x < clearance P y + dist x y := by
  constructor
  · by_contra! h
    exact hne.symm (medialAxis_ball_maximal ho hproper hx (ball_subset_ball' h) (ball_clearance_subset P y)).1
  · by_contra! h
    rw [dist_comm x y] at h
    exact hne (medialAxis_ball_maximal ho hproper hy (ball_subset_ball' h) (ball_clearance_subset P x)).1

/-- On the sphere of an inscribed disk of positive radius, the points
missing from the open domain are exactly its contacts. -/
theorem sphere_inter_eq_sdiff_medialContacts {P : Set Plane} (ho : IsOpen P) {x : Plane}
    (hr : 0 < clearance P x) :
    sphere x (clearance P x) ∩ P = sphere x (clearance P x) \ medialContacts P x := by
  have hclosed : closedBall x (clearance P x) ⊆ closure P := by
    rw [← closure_ball x hr.ne']
    exact closure_mono (ball_clearance_subset P x)
  ext z
  constructor
  · rintro ⟨hs, hz⟩
    exact ⟨hs, fun hc => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hc.1 hz⟩
  · rintro ⟨hs, hz⟩
    refine ⟨hs, ?_⟩
    by_contra h
    apply hz
    exact ⟨ho.frontier_eq.symm ▸ ⟨hclosed (sphere_subset_closedBall hs), h⟩, hs⟩

private theorem inner_stereoInvFun {e : Plane} (he : ‖e‖ = 1) (w : (ℝ ∙ e)ᗮ) :
    ⟪e, (stereoInvFun he w : Plane)⟫_ℝ = (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) := by
  have hw : ⟪e, (w : Plane)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  rw [stereoInvFun_apply, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hw, real_inner_self_eq_norm_sq, he]
  ring

/-- A strict spherical cap cut by a plane lying between the poles is
path connected. Stereographic projection from the omitted pole
identifies the cap with a ball. -/
theorem isPathConnected_unitSphere_inner_lt {e : Plane} (he : ‖e‖ = 1)
    {c : ℝ} (hlo : -1 < c) (hhi : c < 1) :
    IsPathConnected (sphere (0 : Plane) 1 ∩ {z | ⟪e, z⟫_ℝ < c}) := by
  let S := sphere (0 : Plane) 1 ∩ {z | ⟪e, z⟫_ℝ < c}
  let R := Real.sqrt (4 * (1 + c) / (1 - c))
  let f (w : (ℝ ∙ e)ᗮ) : Plane := (stereoInvFun he w : Plane)
  have hq : 0 < 4 * (1 + c) / (1 - c) := div_pos (by linarith) (by linarith)
  have hR : 0 < R := Real.sqrt_pos.mpr hq
  have hfit (w : (ℝ ∙ e)ᗮ) : ⟪e, f w⟫_ℝ < c ↔ w ∈ ball 0 R := by
    rw [inner_stereoInvFun he, mem_ball_zero_iff, div_lt_iff₀ (by positivity)]
    have hR2 : R ^ 2 = 4 * (1 + c) / (1 - c) := Real.sq_sqrt hq.le
    rw [← sq_lt_sq₀ (norm_nonneg w) hR.le, hR2, lt_div_iff₀ (sub_pos.mpr hhi)]
    constructor <;> intro h <;> nlinarith only [h]
  have hS : f '' ball 0 R = S := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(stereoInvFun he w).property, (hfit w).mpr hw⟩
    · rintro ⟨hz, hc⟩
      let z' : sphere (0 : Plane) 1 := ⟨z, hz⟩
      have hze : z ≠ e := by
        intro heq
        change ⟪e, z⟫_ℝ < c at hc
        rw [heq, real_inner_self_eq_norm_sq, he, one_pow] at hc
        exact hhi.not_ge hc.le
      let w := stereoToFun e z
      have hw : f w = z := congrArg Subtype.val (stereo_left_inv he (x := z') hze)
      exact ⟨w, (hfit w).mp (hw.symm ▸ hc), hw⟩
  change IsPathConnected S
  rw [← hS]
  exact (isPathConnected_ball hR).image (continuous_subtype_val.comp (continuous_stereoInvFun he))


/-- For a cap cut strictly between the poles, the weak inequality
describes the closure of the open cap. -/
theorem closure_unitSphere_inner_lt {e : Plane} (he : ‖e‖ = 1)
    {c : ℝ} (hlo : -1 < c) (hhi : c < 1) :
    closure (sphere (0 : Plane) 1 ∩ {z | ⟪e, z⟫_ℝ < c}) =
      sphere (0 : Plane) 1 ∩ {z | ⟪e, z⟫_ℝ ≤ c} := by
  let S := sphere (0 : Plane) 1 ∩ {z | ⟪e, z⟫_ℝ < c}
  let R := Real.sqrt (4 * (1 + c) / (1 - c))
  let f (w : (ℝ ∙ e)ᗮ) : Plane := (stereoInvFun he w : Plane)
  have hc : Continuous f := continuous_subtype_val.comp (continuous_stereoInvFun he)
  have hq : 0 < 4 * (1 + c) / (1 - c) := div_pos (by linarith) (by linarith)
  have hR : 0 < R := Real.sqrt_pos.mpr hq
  have hR2 : R ^ 2 = 4 * (1 + c) / (1 - c) := Real.sq_sqrt hq.le
  have hfit (w : (ℝ ∙ e)ᗮ) : ⟪e, f w⟫_ℝ ≤ c ↔ w ∈ closedBall 0 R := by
    rw [inner_stereoInvFun he, mem_closedBall_zero_iff, div_le_iff₀ (by positivity)]
    rw [← sq_le_sq₀ (norm_nonneg w) hR.le, hR2, le_div_iff₀ (sub_pos.mpr hhi)]
    constructor <;> intro h <;> nlinarith only [h]
  have hopen : f '' ball 0 R ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨(stereoInvFun he w).property, ?_⟩
    change ⟪e, f w⟫_ℝ < c
    rw [inner_stereoInvFun he, div_lt_iff₀ (by positivity)]
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg w) hR.le, hR2,
      lt_div_iff₀ (sub_pos.mpr hhi)] at hw
    nlinarith only [hw]
  apply subset_antisymm
  · apply closure_minimal _ (isClosed_sphere.inter (isClosed_le (by fun_prop) continuous_const))
    exact fun z h => ⟨h.1, (show ⟪e, z⟫_ℝ < c from h.2).le⟩
  · rintro z ⟨hz, hzle⟩
    let z' : sphere (0 : Plane) 1 := ⟨z, hz⟩
    have hze : z ≠ e := by
      intro h
      change ⟪e, z⟫_ℝ ≤ c at hzle
      rw [h, real_inner_self_eq_norm_sq, he, one_pow] at hzle
      exact hhi.not_ge hzle
    let w := stereoToFun e z
    have hw : f w = z := congrArg Subtype.val (stereo_left_inv he (x := z') hze)
    have hwR : w ∈ closedBall 0 R := (hfit w).mp (hw.symm ▸ hzle)
    have hmem : z ∈ f '' closure (ball 0 R) :=
      ⟨w, (closure_ball (0 : (ℝ ∙ e)ᗮ) hR.ne').symm ▸ hwR, hw⟩
    exact closure_mono hopen ((image_closure_subset_closure_image hc) hmem)

/-- The part of the first circle inside a properly overlapping disk is
a single connected open cap. The three inequalities exclude tangency and
containment. -/
private theorem sphere_inter_ball_geometry {x y : Plane} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hne : x ≠ y)
    (h₁ : dist x y < r + s) (h₂ : r < s + dist x y) (h₃ : s < r + dist x y) :
    IsPathConnected (sphere x r ∩ ball y s) ∧
      closure (sphere x r ∩ ball y s) = sphere x r ∩ closedBall y s := by
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr hne
  let e : Plane := d⁻¹ • (x - y)
  have he : ‖e‖ = 1 := by
    rw [show e = d⁻¹ • (x - y) by rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), ← dist_eq_norm]
    exact inv_mul_cancel₀ hd.ne'
  have hde : d • e = x - y := by
    dsimp [e]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  let c := (s ^ 2 - r ^ 2 - d ^ 2) / (2 * r * d)
  have hden : 0 < 2 * r * d := by positivity
  have hlo : -1 < c := by
    have hlt : |r - d| < s := abs_lt.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩
    have hh := (sq_lt_sq₀ (abs_nonneg (r - d)) hs.le).mpr hlt
    rw [sq_abs] at hh
    exact (lt_div_iff₀ hden).mpr (by nlinarith only [hh])
  have hhi : c < 1 := by
    have hh := (sq_lt_sq₀ hs.le (add_nonneg hr.le hd.le)).mpr h₃
    exact (div_lt_iff₀ hden).mpr (by nlinarith only [hh])
  let f (z : Plane) := x + r • z
  have hnorm (z : Plane) (hz : ‖z‖ = 1) :
      dist (f z) y ^ 2 = r ^ 2 + d ^ 2 + 2 * r * d * ⟪e, z⟫_ℝ := by
    have heq : f z - y = r • z + d • e := by dsimp [f]; rw [hde]; abel
    rw [dist_eq_norm, heq, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_pos hd, he, hz, real_inner_comm z e]
    ring
  have hball (z : Plane) (hz : ‖z‖ = 1) : f z ∈ ball y s ↔ ⟪e, z⟫_ℝ < c := by
    rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hs.le, hnorm z hz, lt_div_iff₀ hden]
    constructor <;> intro h <;> nlinarith only [h]
  have hsphere (z : Plane) : dist (f z) x = r * ‖z‖ := by
    dsimp [f]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have himg : f '' (sphere (0 : Plane) 1 ∩ {z | ⟪e, z⟫_ℝ < c}) = sphere x r ∩ ball y s := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      have hn := mem_sphere_zero_iff_norm.mp hw
      refine ⟨mem_sphere.mpr ?_, (hball w hn).mpr hw'⟩
      rw [hsphere, hn, mul_one]
    · rintro ⟨hz, hz'⟩
      let w : Plane := r⁻¹ • (z - x)
      have hw : f w = z := by
        dsimp [f, w]
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        abel
      have hw' := hsphere w
      rw [hw, mem_sphere.mp hz] at hw'
      have hn : ‖w‖ = 1 := by nlinarith only [hw', hr]
      exact ⟨w, ⟨mem_sphere_zero_iff_norm.mpr hn, (hball w hn).mp (hw.symm ▸ hz')⟩, hw⟩
  have hc : Continuous f := by unfold f; fun_prop

  change IsPathConnected (sphere x r ∩ ball y s) ∧
    closure (sphere x r ∩ ball y s) = sphere x r ∩ closedBall y s
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact (isPathConnected_unitSphere_inner_lt he hlo hhi).image hc
  · apply subset_antisymm
    · exact closure_minimal (inter_subset_inter_right _ ball_subset_closedBall)
        (isClosed_sphere.inter isClosed_closedBall)
    · rintro z ⟨hz, hz'⟩
      let w : Plane := r⁻¹ • (z - x)
      have hw : f w = z := by
        dsimp [f, w]
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        abel
      have hw' := hsphere w
      rw [hw, mem_sphere.mp hz] at hw'
      have hn : ‖w‖ = 1 := by nlinarith only [hw', hr]
      have hle : ⟪e, w⟫_ℝ ≤ c := by
        rw [le_div_iff₀ hden]
        have h := (sq_le_sq₀ dist_nonneg hs.le).mpr (mem_closedBall.mp hz')
        rw [← hw, hnorm w hn] at h
        linarith
      rw [← himg]
      apply image_closure_subset_closure_image hc
      exact ⟨w, (closure_unitSphere_inner_lt he hlo hhi).symm ▸
        ⟨mem_sphere_zero_iff_norm.mpr hn, hle⟩, hw⟩

/-- The open intersection of a circle with a properly overlapping disk is
a single path-connected cap. -/
theorem isPathConnected_sphere_inter_ball {x y : Plane} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hne : x ≠ y)
    (h₁ : dist x y < r + s) (h₂ : r < s + dist x y) (h₃ : s < r + dist x y) :
    IsPathConnected (sphere x r ∩ ball y s) :=
  (sphere_inter_ball_geometry hr hs hne h₁ h₂ h₃).1

/-- Every point in the corresponding weak cap is a limit of points of
the open cap. The strict overlap and non-containment hypotheses avoid
a cap consisting only of a tangent point. -/
theorem closure_sphere_inter_ball {x y : Plane} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hne : x ≠ y)
    (h₁ : dist x y < r + s) (h₂ : r < s + dist x y) (h₃ : s < r + dist x y) :
    closure (sphere x r ∩ ball y s) = sphere x r ∩ closedBall y s :=
  (sphere_inter_ball_geometry hr hs hne h₁ h₂ h₃).2

/-- For overlapping medial disks, exactly one connected component of the
first circle with its boundary contacts removed meets the second disk.
This is the near arc in the overlapping case. -/
theorem existsUnique_nearArc_of_medialDisks_overlap {P : Set Plane}
    (ho : IsOpen P) (hproper : P ≠ univ) {x y : Plane}
    (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P) (hne : x ≠ y)
    (hxy : dist x y < clearance P x + clearance P y) :
    let S := sphere x (clearance P x) \ medialContacts P x
    ∃! C : Set Plane, (∃ p ∈ S, C = connectedComponentIn S p) ∧
      (C ∩ ball y (clearance P y)).Nonempty := by
  dsimp only
  let S := sphere x (clearance P x) \ medialContacts P x
  let D := ball y (clearance P y)
  let A := sphere x (clearance P x) ∩ D
  obtain ⟨h₃, h₂⟩ := medialDisk_strict_radius_bounds ho hproper hx hy hne
  have hr := clearance_pos ho hproper hx.1
  have ha : IsPathConnected A := isPathConnected_sphere_inter_ball hr (clearance_pos ho hproper hy.1)
    hne hxy h₂ h₃
  have hAS : A ⊆ S := by
    change A ⊆ sphere x (clearance P x) \ medialContacts P x
    rw [← sphere_inter_eq_sdiff_medialContacts ho hr]
    exact inter_subset_inter_right _ (ball_clearance_subset P y)
  obtain ⟨p, hp⟩ := ha.nonempty
  have hC : A ⊆ connectedComponentIn S p := ha.isConnected.isPreconnected.subset_connectedComponentIn hp hAS
  refine ⟨connectedComponentIn S p, ⟨⟨p, hAS hp, rfl⟩, ⟨p, hC hp, hp.2⟩⟩, ?_⟩
  rintro C ⟨⟨q, _, rfl⟩, w, hw, hwD⟩
  have hwA : w ∈ A := ⟨(connectedComponentIn_subset S q hw).1, hwD⟩
  exact (connectedComponentIn_eq hw).trans (connectedComponentIn_eq (hC hwA)).symm

/-- The other medial centers whose open disks overlap the disk at `x`. -/
def overlappingMedialCenters (P : Set Plane) (x : Plane) : Set Plane :=
  {y ∈ medialAxis P | x ≠ y ∧ dist x y < clearance P x + clearance P y}

/-- The near arc on the support circle at `x`, for an overlapping disk. -/
def overlapNearArc {P : Set Plane} {x : Plane} (ho : IsOpen P) (hproper : P ≠ univ)
    (hx : x ∈ medialAxis P) (y : overlappingMedialCenters P x) : Set Plane :=
  Classical.choose ((existsUnique_nearArc_of_medialDisks_overlap ho hproper
    hx y.property.1 y.property.2.1 y.property.2.2).exists)

theorem overlapNearArc_spec {P : Set Plane} {x : Plane} (ho : IsOpen P) (hproper : P ≠ univ)
    (hx : x ∈ medialAxis P) (y : overlappingMedialCenters P x) :
    let S := sphere x (clearance P x) \ medialContacts P x
    (∃ p ∈ S, overlapNearArc ho hproper hx y = connectedComponentIn S p) ∧
      (overlapNearArc ho hproper hx y ∩ ball y.val (clearance P y.val)).Nonempty :=
  Classical.choose_spec ((existsUnique_nearArc_of_medialDisks_overlap ho hproper
    hx y.property.1 y.property.2.1 y.property.2.2).exists)

/-- The near arc cannot switch while the other center moves within a
connected region of overlapping disks. Locally, one point witnessing
the intersection stays in the moving disk. -/
theorem isLocallyConstant_overlapNearArc {P : Set Plane} {x : Plane}
    (ho : IsOpen P) (hproper : P ≠ univ) (hx : x ∈ medialAxis P) :
    IsLocallyConstant (overlapNearArc ho hproper hx) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro y
  obtain ⟨hC, p, hp, hpy⟩ := overlapNearArc_spec ho hproper hx y
  let U : Set (overlappingMedialCenters P x) :=
    {v | dist p v.val < clearance P v.val}
  have hU : IsOpen U := isOpen_lt
    (continuous_const.dist continuous_subtype_val)
    ((continuous_infDist_pt (Pᶜ)).comp continuous_subtype_val)
  refine ⟨U, hU, mem_ball.mp hpy, ?_⟩
  intro v hv
  have h₁ := overlapNearArc_spec ho hproper hx v
  have h₂ : (∃ z ∈ sphere x (clearance P x) \ medialContacts P x,
        overlapNearArc ho hproper hx y = connectedComponentIn (sphere x (clearance P x) \ medialContacts P x) z) ∧
      (overlapNearArc ho hproper hx y ∩ ball v.val (clearance P v.val)).Nonempty :=
    ⟨hC, ⟨p, hp, mem_ball.mpr hv⟩⟩
  exact (existsUnique_nearArc_of_medialDisks_overlap ho hproper hx v.property.1
    v.property.2.1 v.property.2.2).unique h₁ h₂

/-- Along a continuous path of other medial centers overlapping a fixed
support disk, all near arcs on the fixed circle coincide. -/
theorem overlapNearArc_eq_of_continuousPath {P : Set Plane} {x : Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) (hx : x ∈ medialAxis P)
    {f : ℝ → overlappingMedialCenters P x} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    overlapNearArc ho hproper hx (f s) = overlapNearArc ho hproper hx (f t) :=
  (isLocallyConstant_overlapNearArc ho hproper hx).apply_eq_of_isPreconnected
    (isPreconnected_Icc.image _ hf) (mem_image_of_mem _ hs) (mem_image_of_mem _ ht)

end

end Mo510489
