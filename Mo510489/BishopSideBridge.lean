import Mo510489.BishopOrientedChildBarrier
import Mo510489.BishopStopSidePropagation

/-! # Topological and algebraic bridges for the actual outward side
These lemmas do not assume a new cut family. They isolate boundary gluing,
exterior accessibility and the root lens comparison in reusable form.
-/
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1000000

/-- A point in the exterior part of a child support disk can reach its
parent's free near arc without crossing any cut supported in the open
parent disk. The first-hit path works even if the two disks are disjoint. -/
theorem JordanPolygon.exterior_child_reaches_nearArc {P : Set Plane}
    (hp : JordanPolygon P) {x y w : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hw : w ∈ ball y (clearance P y) \ ball x (clearance P x))
    {K : Set Plane} (hK : K ⊆ ball x (clearance P x)) :
    ∃ v ∈ medialNearArc hp hx hy hproper,
      v ∈ connectedComponentIn (P \ K) w := by
  have hwP := ball_clearance_subset P y hw.1
  let := (simplyConnected_of_registered hp.2.2.1).simplyConnectedSpace
  let a : P := ⟨w,hwP⟩
  let b : P := ⟨x,hx.1⟩
  let γ : Path a b := PathConnectedSpace.somePath a b
  let f (t : ℝ) : Plane := (γ (projIcc 0 1 zero_le_one t)).val
  have hf : Continuous f := continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)
  have h₀ : f 0 = w := by
    dsimp only [f]
    rw [show projIcc (0:ℝ) 1 zero_le_one 0 = 0 from projIcc_left _, γ.source]
  have h₁ : f 1 = x := by
    dsimp only [f]
    rw [show projIcc (0:ℝ) 1 zero_le_one 1 = 1 from projIcc_right _, γ.target]
  have hP : MapsTo f (Icc 0 1) P := fun t _ => (γ (projIcc 0 1 zero_le_one t)).property
  obtain ⟨t,ht,htS,htC,hbefore⟩ := first_supportCircle_hit_in_spokeComponent hp.1
    (clearance_pos hp.1 hproper hx.1) hf hP (by rw [h₀]; exact le_of_not_gt hw.2) h₁
  have hwC := hp.outer_medialDisk_subset_spokeComponent hx hy hproper hw
  rw [h₀,← connectedComponentIn_eq hwC] at htC
  refine ⟨f t,(hp.mem_medialNearArc_iff_spokeComponent hx hy hproper htS).mpr htC,?_⟩
  have hseg : f '' Icc 0 t ⊆ P \ K := by
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨hP ⟨hs.1,hs.2.trans ht.2⟩,?_⟩
    intro h
    have hlt := mem_ball.mp (hK h)
    rcases lt_or_eq_of_le hs.2 with hst|hst
    · exact (hbefore s ⟨hs.1,hst⟩).not_ge hlt.le
    · rw [hst,mem_sphere.mp htS.1] at hlt
      exact (lt_irrefl _ hlt)
  have h := (isPreconnected_Icc.image f hf.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem f (left_mem_Icc.mpr ht.1)) hseg
    (mem_image_of_mem f (right_mem_Icc.mpr ht.1))
  rwa [h₀] at h

/-- Glue an inside signed cap to an outside branch region. The only seam
condition is the sign on the frontier of the open support disk. No global
continuity of the half-plane coordinate at its pole is assumed here. -/
theorem isOpen_glued_side {X : Type*} [TopologicalSpace X]
    {P D E : Set X} (hP : IsOpen P) (hD : IsOpen D) (hE : IsOpen E)
    {F : X → ℝ} (hF : Continuous F)
    (hseam : ∀ w ∈ P ∩ frontier D, w ∈ E → 0 < F w) :
    IsOpen ((P ∩ D ∩ {w | 0 < F w}) ∪ ((P \ D) ∩ E)) := by
  let A : Set X := {w | 0 < F w}
  have hA : IsOpen A := isOpen_lt continuous_const hF
  have he : ((P ∩ D ∩ A) ∪ ((P \ D) ∩ E)) =
      ((P ∩ D ∩ A) ∪ ((P \ closure D) ∩ E)) ∪ (P ∩ E ∩ A) := by
    ext w
    constructor
    · rintro (h|h)
      · exact Or.inl (Or.inl h)
      · by_cases hc : w ∈ closure D
        · have hfront : w ∈ frontier D := by
            rw [frontier, hD.interior_eq]
            exact ⟨hc,h.1.2⟩
          exact Or.inr ⟨⟨h.1.1,h.2⟩,hseam w ⟨h.1.1,hfront⟩ h.2⟩
        · exact Or.inl (Or.inr ⟨⟨h.1.1,hc⟩,h.2⟩)
    · rintro ((h|h)|h)
      · exact Or.inl h
      · exact Or.inr ⟨⟨h.1.1,fun hd => h.1.2 (subset_closure hd)⟩,h.2⟩
      · by_cases hd : w ∈ D
        · exact Or.inl ⟨⟨h.1.1,hd⟩,h.2⟩
        · exact Or.inr ⟨⟨h.1.1,hd⟩,h.1.2⟩
  change IsOpen ((P ∩ D ∩ A) ∪ ((P \ D) ∩ E))
  rw [he]
  exact (((hP.inter hD).inter hA).union ((hP.sdiff isClosed_closure).inter hE)).union
    ((hP.inter hE).inter hA)

/-- If the child's cut misses a connected root-facing region, that region
and its frontier cannot enter the child's open outward component. This
allows the nesting interface to use a common root-facing witness rather
than pointwise tests of the entire parent's cut. -/
theorem disjoint_open_of_disjoint_closure_side {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hB : IsOpen B) (h : Disjoint A B) : Disjoint (closure A) B := by
  apply disjoint_left.mpr
  intro z hz hzB
  obtain ⟨w,hwB,hwA⟩ := (mem_closure_iff_nhds.mp hz) B (hB.mem_nhds hzB)
  exact disjoint_left.mp h hwA hwB

/-- Algebraic comparison between the root lens and a single outgoing cap.
This version has no divisions, so it remains useful after clearing all
Möbius denominators. -/
theorem root_lens_sector_excludes_outgoing {s c u v : ℝ}
    (hs : 0 < s) (hc : 0 < c)
    (hcap : c*v < s*u) (hlens : s*|u| ≤ c*v) : False := by
  have h := mul_le_mul_of_nonneg_left (le_abs_self u) hs.le
  linarith

/-- The elementary reference-lens inequality, in physical complex
coordinates before the actual root Möbius map. -/
theorem reference_lens_strict_polynomial {c : ℝ} (hc : 0 < c)
    {z : Plane} (hz : z ∈ rootLens c) :
    let w := Complex.orthonormalBasisOneI.repr.symm z
    2*c*|w.im| < w.re*(1-w.re)-w.im^2 := by
  obtain ⟨s,hs,t,ht,rfl⟩ := hz
  let H := circularCapHeight c s
  have hp : 0 < H := by
    dsimp [H,circularCapHeight]
    have hu := mul_pos hs.1 (sub_pos.mpr hs.2)
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2+s*(1-s) by positivity),
      Real.sqrt_nonneg (c^2+s*(1-s))]
  have he := circularCapHeight_circle ⟨hs.1.le,hs.2.le⟩ c
  change (s-1/2)^2+(H+c)^2=c^2+1/4 at he
  let v := -H+t*(H- -H)
  have hv : |v| < H := by
    apply abs_lt.mpr
    dsimp [v]
    constructor <;> nlinarith [mul_pos ht.1 hp,mul_pos (sub_pos.mpr ht.2) hp]
  have hsq : v^2 < H^2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg v) hp.le).mpr hv
  have hmul := mul_lt_mul_of_pos_left hv (show 0 < 2*c by positivity)
  simp only [graphFiber, LinearIsometryEquiv.symm_apply_apply, Pi.neg_apply, Pi.sub_apply]
  change 2*c*|v| < s*(1-s)-v^2
  nlinarith only [he,hsq,hmul]

/-- The signed polynomial in the half-plane is equivalent to an angular
inequality on the endpoint ratio. -/
theorem orientedTopBarrier_pos_ratio {a b α : ℝ} {w : ℂ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hw : w ≠ (b:ℂ))
    (h : 0 < orientedTopBarrier a b α w) :
    Real.cos α * ((w-(a:ℂ))/((b:ℂ)-w)).im <
      Real.sin α * ((w-(a:ℂ))/((b:ℂ)-w)).re := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hd : 0 < Complex.normSq ((b:ℂ)-w) := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)) 2
  have H := mul_pos hs h
  unfold orientedTopBarrier at H
  rw [Complex.div_re,Complex.div_im]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,zero_sub]
  field_simp [hd.ne']
  field_simp [hs.ne'] at H
  nlinarith only [H]


/-- A connected set that contains a root-facing witness lies wholly in
that component, provided it avoids the cut. Its closure misses every
open disjoint outward component. -/
theorem closure_root_facing_avoids_outward {X : Type*} [TopologicalSpace X]
    {U A W : Set X} {r : X} (hA : IsPreconnected A) (hr : r ∈ A)
    (hAU : A ⊆ U) (hW : IsOpen W)
    (hdis : Disjoint (connectedComponentIn U r) W) :
    Disjoint (closure A) W :=
  disjoint_open_of_disjoint_closure_side hW
    (hdis.mono_left (hA.subset_connectedComponentIn hr hAU))

/-- Exact endpoint-ratio algebra for any fractional linear map, once its
endpoint images and nonzero denominators are established. The actual root
chart is an instance with `a,b` real in a branch chart. -/
theorem fractional_endpoint_ratio {A B C D a b z : ℂ}
    (h0 : B = a*D) (h1 : A+B = b*(C+D))
    (hz : C*z+D ≠ 0) (hzd : z ≠ 1) (hk : A-b*C ≠ 0) :
    (((A*z+B)/(C*z+D))-a)/(b-((A*z+B)/(C*z+D))) =
      ((A-a*C)/(A-b*C))*(z/(1-z)) := by
  have hLn : A*z+B-a*(C*z+D) = (A-a*C)*z := by
    rw [h0]
    ring
  have hRn : b*(C*z+D)-(A*z+B) = (A-b*C)*(1-z) := by
    linear_combination -h1
  have hL : (A*z+B)/(C*z+D)-a = (A-a*C)*z/(C*z+D) := by
    calc
      _ = (A*z+B-a*(C*z+D))/(C*z+D) := by
        rw [sub_div, mul_div_cancel_right₀ _ hz]
      _ = _ := by rw [hLn]
  have hR : b-(A*z+B)/(C*z+D) = (A-b*C)*(1-z)/(C*z+D) := by
    calc
      _ = (b*(C*z+D)-(A*z+B))/(C*z+D) := by
        rw [sub_div, mul_div_cancel_right₀ _ hz]
      _ = _ := by rw [hRn]
  rw [hL,hR]
  have hz' : 1-z ≠ 0 := sub_ne_zero.mpr hzd.symm
  field_simp [hz,hz',hk] <;> ring

/-- The corresponding weak reference inequality for BOTH boundary arcs.
Together with `reference_lens_strict_polynomial`, this treats the entire
protected set, not just the open lens. -/
theorem reference_lens_arc_polynomial {c : ℝ} (hc : 0 < c)
    (u : Bool) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let w := Complex.orthonormalBasisOneI.repr.symm (rootLensArc c u t)
    2*c*|w.im| = w.re*(1-w.re)-w.im^2 := by
  let H := circularCapHeight c t
  have hp : 0 < H := by
    dsimp [H,circularCapHeight]
    have hu := mul_pos ht.1 (sub_pos.mpr ht.2)
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2+t*(1-t) by positivity),
      Real.sqrt_nonneg (c^2+t*(1-t))]
  have he := circularCapHeight_circle ⟨ht.1.le,ht.2.le⟩ c
  change (t-1/2)^2+(H+c)^2=c^2+1/4 at he
  cases u
  · simp only [rootLensArc, LinearIsometryEquiv.symm_apply_apply]
    change 2*c*|-H| = t*(1-t)-(-H)^2
    rw [abs_neg,abs_of_pos hp]
    nlinarith only [he]
  · simp only [rootLensArc, LinearIsometryEquiv.symm_apply_apply]
    change 2*c*|H| = t*(1-t)-H^2
    rw [abs_of_pos hp]
    nlinarith only [he]


/-- A common root-side witness suffices for local nesting. In particular,
we do not need to establish the position of every point of the parent's
cut by a second circle comparison. -/
theorem crosscut_nested_of_common_root_witness {P : Set Plane} (ho : IsOpen P)
    {σ τ : Curve} (hσ : IsCrosscut P σ) {x y r w : Plane}
    (hnext : cutInterior τ ⊆ connectedComponentIn (P \ cutInterior σ) x)
    (hr : r ∈ connectedComponentIn (P \ cutInterior σ) r)
    (hparentSides : Disjoint (connectedComponentIn (P \ cutInterior σ) r)
      (connectedComponentIn (P \ cutInterior σ) x))
    (hchildSides : Disjoint (connectedComponentIn (P \ cutInterior τ) r)
      (connectedComponentIn (P \ cutInterior τ) y))
    (hopen : IsOpen (connectedComponentIn (P \ cutInterior τ) y))
    (hfront : cutInterior σ ⊆ closure (connectedComponentIn (P \ cutInterior σ) r))
    (hw : w ∈ cutInterior τ)
    (hacc : w ∈ closure (connectedComponentIn (P \ cutInterior τ) y)) :
    connectedComponentIn (P \ cutInterior τ) y ⊆
      connectedComponentIn (P \ cutInterior σ) x := by
  have hV : connectedComponentIn (P \ cutInterior σ) r ⊆ P \ cutInterior τ := by
    intro z hz
    exact ⟨(connectedComponentIn_subset _ _ hz).1,
      fun h => disjoint_left.mp hparentSides hz (hnext h)⟩
  have hdis := closure_root_facing_avoids_outward isPreconnected_connectedComponentIn
    hr hV hopen hchildSides
  exact crosscut_outward_component_nested ho hσ (hnext hw) hacc (hdis.mono_left hfront)

/-- Clearing the pole denominator with a quadratic polynomial gives a
continuous physical signed barrier, including at the normalization pole. -/
def physicalTopBarrier (x s : ℂ) (a b α : ℝ) (z : ℂ) : ℝ :=
  let d := z-s
  let n := -I*((z-x)+(s-x))
  let v := n*conj d
  (-Complex.normSq n + (a+b)*v.re - a*b*Complex.normSq d -
    (b-a)*(Real.cos α/Real.sin α)*v.im)

theorem continuous_physicalTopBarrier (x s : ℂ) (a b α : ℝ) :
    Continuous (physicalTopBarrier x s a b α) := by
  unfold physicalTopBarrier
  dsimp only
  fun_prop

end
end Mo510489
