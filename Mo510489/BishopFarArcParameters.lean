import Mo510489.BishopMovingFarArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Common angular parameters for the two-contact far arcs -/

namespace Mo510489

open Set Metric
open scoped Topology
open OMA.S_mo_510489 (Plane)

noncomputable section

private theorem medialNearArc_eq_component_of_mem {P : Set Plane} (hp : JordanPolygon P)
    {x y p : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hpN : p ∈ medialNearArc hp hx hy hproper) :
    medialNearArc hp hx hy hproper =
      connectedComponentIn (sphere x (clearance P x) \ medialContacts P x) p := by
  obtain ⟨z, _, he⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨w, _, hw⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx z
  rw [← he, hw] at hpN ⊢
  exact connectedComponentIn_eq hpN


private theorem continuousAt_contactAngle_comp {T : Type*} [TopologicalSpace T]
    {t : T} {x a b : T → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a t ∈ sphere (x t) r) (hb : b t ∈ sphere (x t) r) (hne : b t ≠ a t)
    (hx : ContinuousAt x t) (hca : ContinuousAt a t) (hcb : ContinuousAt b t) :
    ContinuousAt (fun s => contactAngle (x s) (a s) (b s)) t := by
  let f (s : T) := (x s, a s, b s)
  let g (w : ℂ × ℂ × ℂ) := contactAngle w.1 w.2.1 w.2.2
  have hf : ContinuousAt f t := hx.prodMk (hca.prodMk hcb)
  have hg : ContinuousAt g (f t) := continuousAt_contactAngle_triple hr ha hb hne
  change ContinuousAt (g ∘ f) t
  exact ContinuousAt.comp hg hf

set_option maxHeartbeats 600000 in
/-- At a center in a two-contact family the actual far arcs have a
common compact parameter interval locally. The choice of the angular
interval is determined by a near-arc witness and persists locally. -/
theorem exists_locally_continuous_rootFarArc_parameters {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {y})) (t₀ : T)
    {a b : T → Plane} (ha : Continuous a) (hb : Continuous b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hab : ∀ t : T, b t ≠ a t) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ l u : T → ℝ, Continuous l ∧ Continuous u ∧
      (∀ s t : T, |l s - l t| + |u s - u t| =
        |contactAngle (e s.val.val) (e (a s)) (e (b s)) -
          contactAngle (e t.val.val) (e (a t)) (e (b t))|) ∧
      ∀ᶠ t in 𝓝 t₀, l t ≤ u t ∧
        e '' rootMedialFarArc hp hy hproper t.val =
          anglePoint (e t.val.val) (e (a t)) '' Icc (l t) (u t) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let c (t : T) := t.val.val
  let r (t : T) := clearance P (c t)
  have hc : Continuous c := continuous_subtype_val.comp continuous_subtype_val
  have hr : Continuous r := (continuous_infDist_pt Pᶜ).comp hc
  have hrpos (t : T) : 0 < r t := clearance_pos hp.1 hproper t.val.property.1.1
  have hcy (t : T) : y ∈ medialAxis P \ {c t} := ⟨hy, fun h => t.val.property.2 h.symm⟩
  let N (t : T) := medialNearArc hp t.val.property.1 (hcy t) hproper
  have hNs (t : T) {p : Plane} (hp' : p ∈ N t) :
      p ∈ sphere (c t) (r t) \ medialContacts P (c t) := by
    change p ∈ medialNearArc hp t.val.property.1 (hcy t) hproper at hp'
    have he := medialNearArc_eq_component_of_mem hp t.val.property.1 (hcy t) hproper hp'
    rw [he] at hp'
    exact connectedComponentIn_subset _ _ hp'
  obtain ⟨z, _, hz⟩ := medialNearArc_spec hp t₀.val.property.1 (hcy t₀) hproper
  obtain ⟨_, p, hpz, _⟩ := overlapNearArc_spec hp.1 hproper t₀.val.property.1 z
  have hpN : p ∈ N t₀ := by change p ∈ medialNearArc hp t₀.val.property.1 (hcy t₀) hproper; rwa [← hz]
  let w (t : T) := c t + (r t / r t₀) • (p - c t₀)
  have hw : Continuous w :=
    hc.add ((hr.div_const _).smul continuous_const)
  have hw₀ : w t₀ = p := by
    change c t₀ + (r t₀ / r t₀) • (p - c t₀) = p
    rw [div_self (hrpos t₀).ne', one_smul]
    abel
  have hws (t : T) : w t ∈ sphere (c t) (r t) := by
    have hnorm : ‖p - c t₀‖ = r t₀ := (dist_eq_norm _ _).symm.trans (mem_sphere.mp (hNs t₀ hpN).1)
    rw [mem_sphere, dist_eq_norm]
    change ‖c t + (r t / r t₀) • (p - c t₀) - c t‖ = r t
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (hrpos t) (hrpos t₀)), hnorm, div_mul_cancel₀ _ (hrpos t₀).ne']
  obtain ⟨ε, hε, hstable⟩ := hp.exists_neighborhood_mem_medialNearArc
    t₀.val.property.1 (hcy t₀) hproper hpN
  have hcε : ∀ᶠ t in 𝓝 t₀, dist (c t) (c t₀) < ε :=
    hc.continuousAt (Metric.ball_mem_nhds _ hε)
  have hwε : ∀ᶠ t in 𝓝 t₀, dist (w t) p < ε := by
    have h : ∀ᶠ t in 𝓝 t₀, w t ∈ ball (w t₀) ε :=
      hw.continuousAt (Metric.ball_mem_nhds (w t₀) hε)
    simpa only [Metric.mem_ball, hw₀] using h
  have hnear : ∀ᶠ t in 𝓝 t₀, w t ∈ N t := by
    filter_upwards [hcε, hwε] with t hct hwt
    exact hstable t.val.property.1 (hcy t) hct hwt (hws t)
  have hcircle (t : T) {p' : Plane} (h : p' ∈ sphere (c t) (r t)) :
      e p' ∈ sphere (e (c t)) (r t) := by
    rw [mem_sphere, e.isometry.dist_eq]
    exact mem_sphere.mp h
  have haS (t : T) : e (a t) ∈ sphere (e (c t)) (r t) := by
    apply hcircle t
    have h : a t ∈ medialContacts P (c t) := by
      change a t ∈ medialContacts P t.val.val
      rw [hcontacts]; simp
    exact h.2
  have hbS (t : T) : e (b t) ∈ sphere (e (c t)) (r t) := by
    apply hcircle t
    have h : b t ∈ medialContacts P (c t) := by
      change b t ∈ medialContacts P t.val.val
      rw [hcontacts]; simp
    exact h.2
  let β (t : T) := contactAngle (e (c t)) (e (a t)) (e (b t))
  let θ (t : T) := contactAngle (e (c t)) (e (a t)) (e (w t))
  have hβ : Continuous β := by
    rw [continuous_iff_continuousAt]
    intro t
    exact continuousAt_contactAngle_comp (x := e ∘ c) (a := e ∘ a) (b := e ∘ b)
      (hrpos t) (haS t) (hbS t) (fun h => hab t (e.injective h))
      (e.continuous.comp hc).continuousAt (e.continuous.comp ha).continuousAt
      (e.continuous.comp hb).continuousAt
  have hbase : w t₀ ∈ sphere (c t₀) (r t₀) \ ({a t₀, b t₀} : Set Plane) := by
    have hwN : w t₀ ∈ N t₀ := by rwa [hw₀]
    have h := hNs t₀ hwN
    change w t₀ ∈ sphere (c t₀) (r t₀) \ medialContacts P t₀.val.val at h
    rwa [hcontacts] at h
  have hθ : ContinuousAt θ t₀ := by
    exact continuousAt_contactAngle_comp (x := e ∘ c) (a := e ∘ a) (b := e ∘ w)
      (hrpos t₀) (haS t₀) (hcircle t₀ hbase.1)
      (fun h => hbase.2 (by simp [e.injective h]))
      (e.continuous.comp hc).continuousAt (e.continuous.comp ha).continuousAt
      (e.continuous.comp hw).continuousAt
  have hne : θ t₀ ≠ β t₀ := by
    intro h
    have h₁ := anglePoint_contactAngle (hrpos t₀) (haS t₀) (hcircle t₀ hbase.1)
    have h₂ := anglePoint_contactAngle (hrpos t₀) (haS t₀) (hbS t₀)
    change anglePoint (e (c t₀)) (e (a t₀)) (θ t₀) = _ at h₁
    change anglePoint (e (c t₀)) (e (a t₀)) (β t₀) = _ at h₂
    exact hbase.2 (by simp [e.injective (h₁.symm.trans ((congrArg _ h).trans h₂))])
  have hchart (t : T) (ht : w t ∈ N t) :
      (θ t < β t → e '' rootMedialFarArc hp hy hproper t.val =
        anglePoint (e (c t)) (e (a t)) '' Icc (β t) Real.pi) ∧
      (β t < θ t → e '' rootMedialFarArc hp hy hproper t.val =
        anglePoint (e (c t)) (e (a t)) '' Icc (-Real.pi) (β t)) := by
    have hws' := hNs t ht
    have hNS : N t = connectedComponentIn
      (sphere (c t) (r t) \ medialContacts P (c t)) (w t) :=
      medialNearArc_eq_component_of_mem hp t.val.property.1 (hcy t) hproper ht
    have himg : e '' (sphere (c t) (r t) \ medialContacts P (c t)) =
        sphere (e (c t)) (r t) \ ({e (a t), e (b t)} : Set ℂ) := by
      rw [image_sdiff e.injective, e.image_sphere]
      change sphere (e (c t)) (r t) \ e '' medialContacts P t.val.val = _
      rw [hcontacts, image_insert_eq, image_singleton]
    have heN : e '' N t = connectedComponentIn
        (sphere (e (c t)) (r t) \ ({e (a t), e (b t)} : Set ℂ)) (e (w t)) := by
      rw [hNS]
      exact (e.toHomeomorph.image_connectedComponentIn hws').trans (by
        change connectedComponentIn (e '' (sphere (c t) (r t) \ medialContacts P (c t)))
          (e (w t)) = _
        rw [himg])
    change (θ t < β t → e '' (sphere (c t) (r t) \ N t) = _) ∧
      (β t < θ t → e '' (sphere (c t) (r t) \ N t) = _)
    rw [image_sdiff e.injective, e.image_sphere, heN]
    exact circleFarArc_eq_anglePoint_image_of_two_contacts (hrpos t) (haS t) (hbS t)
      (fun h => hab t (e.injective h)) (himg ▸ mem_image_of_mem e hws')
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨β, fun _ => Real.pi, hβ, continuous_const, ?_, ?_⟩
    · intro s t
      change |β s - β t| + |Real.pi - Real.pi| = |β s - β t|
      simp
    have hs : ∀ᶠ t in 𝓝 t₀, θ t - β t ∈ Iio (0 : ℝ) :=
      (hθ.sub hβ.continuousAt) (Iio_mem_nhds (sub_neg.mpr h))
    filter_upwards [hnear, hs] with t ht hs
    exact ⟨(contactAngle_mem_Ioo (hrpos t) (haS t) (hbS t)
      (fun h => hab t (e.injective h))).2.le, (hchart t ht).1 (sub_neg.mp hs)⟩
  · refine ⟨fun _ => -Real.pi, β, continuous_const, hβ, ?_, ?_⟩
    · intro s t
      change |-Real.pi - (-Real.pi)| + |β s - β t| = |β s - β t|
      simp
    have hs : ∀ᶠ t in 𝓝 t₀, β t - θ t ∈ Iio (0 : ℝ) :=
      (hβ.continuousAt.sub hθ) (Iio_mem_nhds (sub_neg.mpr h))
    filter_upwards [hnear, hs] with t ht hs
    exact ⟨(contactAngle_mem_Ioo (hrpos t) (haS t) (hbS t)
      (fun h => hab t (e.injective h))).1.le, (hchart t ht).2 (sub_neg.mp hs)⟩


private theorem norm_exp_angle_sub_le (θ φ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤ |θ - φ| := by
  have he : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp,
    show ((φ : ℂ) * Complex.I).re = 0 by simp [Complex.mul_re], Real.exp_zero, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Moving the center, anchor contact, and argument bounds the
displacement of a point in the angular chart. -/
theorem dist_anglePoint_le (x a y b : ℂ) (θ φ : ℝ) :
    dist (anglePoint x a θ) (anglePoint y b φ) ≤
      2 * dist x y + dist a b + ‖y - b‖ * |θ - φ| := by
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let v := Complex.exp ((φ : ℂ) * Complex.I)
  rw [dist_eq_norm, dist_eq_norm x y, dist_eq_norm a b, anglePoint, anglePoint]
  change ‖x + (x - a) * u - (y + (y - b) * v)‖ ≤ _
  rw [show x + (x - a) * u - (y + (y - b) * v) =
    (x - y) + (((x - y) - (a - b)) * u + (y - b) * (u - v)) by ring]
  have hu : ‖u‖ = 1 := by
    rw [Complex.norm_exp, show ((θ : ℂ) * Complex.I).re = 0 by simp [Complex.mul_re],
      Real.exp_zero]
  calc
    _ ≤ ‖x - y‖ + ‖((x - y) - (a - b)) * u + (y - b) * (u - v)‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + (‖(x - y) - (a - b)‖ + ‖y - b‖ * ‖u - v‖) := by
      apply add_le_add_right
      simpa only [norm_mul, hu, mul_one] using
        (norm_add_le (((x - y) - (a - b)) * u) ((y - b) * (u - v)))
    _ ≤ _ := by
      have h₁ := norm_sub_le (x - y) (a - b)
      have h₂ := mul_le_mul_of_nonneg_left (norm_exp_angle_sub_le θ φ) (norm_nonneg (y - b))
      change ‖y - b‖ * ‖u - v‖ ≤ _ at h₂
      linarith

/-- On an angular chart of width at most π, Euclidean motion of the
three defining points bounds the radius-weighted change of endpoint angle. -/
theorem radius_mul_angle_sub_le (x a y b : ℂ) (θ φ : ℝ) (hθ : |θ-φ| ≤ Real.pi) :
    ‖y-b‖ * |θ-φ| ≤ Real.pi / 2 * (2 * dist x y + dist a b +
      dist (anglePoint x a θ) (anglePoint y b φ)) := by
  have hchord : |θ-φ| ≤ Real.pi / 2 *
      ‖Complex.exp ((θ : ℂ)*Complex.I) - Complex.exp ((φ : ℂ)*Complex.I)‖ := by
    have he : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I) =
        Complex.exp ((φ : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_exp,
      show ((φ : ℂ) * Complex.I).re = 0 by simp [Complex.mul_re], Real.exp_zero, one_mul]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh : |(θ-φ)/2| ≤ Real.pi/2 := by rw [abs_div]; norm_num; linarith
    have hj := Real.mul_abs_le_abs_sin hh
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hj
    have hj' := mul_le_mul_of_nonneg_left hj Real.pi_pos.le
    field_simp [Real.pi_ne_zero] at hj'
    linarith
  have hd : ‖y-b‖ * ‖Complex.exp ((θ : ℂ)*Complex.I) - Complex.exp ((φ : ℂ)*Complex.I)‖ =
      dist (anglePoint y b θ) (anglePoint y b φ) := by
    rw [dist_eq_norm, anglePoint, anglePoint, ← norm_mul]
    congr 1
    ring
  have hm := dist_anglePoint_le x a y b θ θ
  simp only [sub_self, abs_zero, mul_zero, add_zero] at hm
  have ht := dist_triangle (anglePoint y b θ) (anglePoint x a θ) (anglePoint y b φ)
  rw [dist_comm (anglePoint y b θ) (anglePoint x a θ)] at ht
  calc
    _ ≤ ‖y-b‖ * (Real.pi / 2 * _) := mul_le_mul_of_nonneg_left hchord (norm_nonneg _)
    _ = Real.pi / 2 * dist (anglePoint y b θ) (anglePoint y b φ) := by rw [← hd]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Matching points with the same affine parameter in two angular
intervals bounds the distance between the resulting circular arcs. -/
theorem dist_anglePoint_lineMap_le (x a y b : ℂ) (l u l' u' : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    dist (anglePoint x a (AffineMap.lineMap l u t)) (anglePoint y b (AffineMap.lineMap l' u' t)) ≤
      2 * dist x y + dist a b + ‖y - b‖ * (|l - l'| + |u - u'|) := by
  have hangle : |AffineMap.lineMap l u t - AffineMap.lineMap l' u' t| ≤ |l - l'| + |u - u'| := by
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
    rw [show (1 - t) * l + t * u - ((1 - t) * l' + t * u') =
      (1 - t) * (l - l') + t * (u - u') by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1]))
      (mul_le_of_le_one_left (abs_nonneg _) ht.2)
  exact (dist_anglePoint_le _ _ _ _ _ _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hangle (norm_nonneg _)) _)


private theorem contDiffAt_contactAngle_triple {x a b : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (hba : b ≠ a) :
    ContDiffAt ℝ 1 (fun p : ℂ × ℂ × ℂ => contactAngle p.1 p.2.1 p.2.2) (x, a, b) := by
  have hne {z : ℂ} (hz : z ∈ sphere x r) : z - x ≠ 0 := by
    intro he
    have hd := mem_sphere.mp hz
    rw [dist_eq_norm, he, norm_zero] at hd
    exact hr.ne' hd.symm
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hne ha)).symm
  have hs : (b - x) / (x - a) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr
      ⟨(contactAngle_mem_Ioo hr ha hb hba).2.ne, div_ne_zero (hne hb) hxa⟩
  let f (p : ℂ × ℂ × ℂ) := (p.2.2 - p.1) / (p.1 - p.2.1)
  have hnum : ContDiff ℂ 1 (fun p : ℂ × ℂ × ℂ => p.2.2 - p.1) := by fun_prop
  have hden : ContDiff ℂ 1 (fun p : ℂ × ℂ × ℂ => p.1 - p.2.1) := by fun_prop
  have hf : ContDiffAt ℂ 1 f (x, a, b) := hnum.contDiffAt.div hden.contDiffAt hxa
  have hl : ContDiffAt ℂ 1 Complex.log (f (x, a, b)) :=
    (analyticAt_clog hs).contDiffAt
  have hlog : ContDiffAt ℝ 1 (Complex.log ∘ f) (x, a, b) :=
    (hl.comp (x, a, b) hf).restrict_scalars ℝ
  have him : ContDiffAt ℝ 1 (Complex.imCLM ∘ (Complex.log ∘ f)) (x, a, b) :=
    Complex.imCLM.contDiff.contDiffAt.comp (x, a, b) hlog
  convert him using 1
  funext w
  exact (Complex.log_im (f w)).symm

set_option maxHeartbeats 600000 in
/-- On a two-contact family with nonexpansive contact motions, the true
far arcs admit pointwise matches whose displacement is locally bounded
by a constant times the center displacement. -/
theorem local_rootFarArc_matching_uniform {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {y})) (t₀ : T)
    {a b : T → Plane} (ha : LipschitzWith 1 a) (hb : LipschitzWith 1 b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hab : ∀ t : T, b t ≠ a t) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : T) := e '' rootMedialFarArc hp hy hproper t.val
    ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ w ∈ F s,
      ∃ w' ∈ F t, dist w w' ≤ (3 + 2 * Real.pi) * dist s t := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let c (t : T) := t.val.val
  let r (t : T) := clearance P (c t)
  let β (s : T) := contactAngle (e (c s)) (e (a s)) (e (b s))
  obtain ⟨l, u, _, _, hends, hchart⟩ := exists_locally_continuous_rootFarArc_parameters
    hp hy hproper T t₀ ha.continuous hb.continuous hcontacts hab
  have hS (v : T) : e (a v) ∈ sphere (e (c v)) (r v) ∧ e (b v) ∈ sphere (e (c v)) (r v) := by
    have h₁ : a v ∈ medialContacts P (c v) := by rw [hcontacts]; simp
    have h₂ : b v ∈ medialContacts P (c v) := by rw [hcontacts]; simp
    simpa only [mem_sphere, e.isometry.dist_eq] using And.intro h₁.2 h₂.2
  have hr (v : T) : 0 < r v := clearance_pos hp.1 hproper v.val.property.1.1
  have hβ₀ : ContinuousAt β t₀ := continuousAt_contactAngle_comp (hr t₀)
    (hS t₀).1 (hS t₀).2 (fun h => hab t₀ (e.injective h))
    ((e.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousAt)
    ((e.continuous.comp ha.continuous).continuousAt) ((e.continuous.comp hb.continuous).continuousAt)
  have hnear := Metric.tendsto_nhds.mp hβ₀ (Real.pi / 2) (half_pos Real.pi_pos)
  refine ⟨_, hchart.and hnear, fun s hs t ht w hw => ?_⟩
  have habs : |β s - β t| ≤ Real.pi := by
    have htri := dist_triangle_right (β s) (β t) (β t₀)
    have h₁ := hs.2
    have h₂ := ht.2
    rw [← Real.dist_eq]
    linarith
  have hβ := radius_mul_angle_sub_le (e (c s)) (e (a s)) (e (c t)) (e (a t)) (β s) (β t) habs
  have hend (v : T) : anglePoint (e (c v)) (e (a v)) (β v) = e (b v) :=
    anglePoint_contactAngle (hr v) (hS v).1 (hS v).2
  rw [hend, hend, e.isometry.dist_eq, e.isometry.dist_eq, e.isometry.dist_eq] at hβ
  have hb₂ : dist (b s) (b t) ≤ dist s t := by simpa using hb.dist_le_mul s t
  have ha₂ : dist (a s) (a t) ≤ dist s t := by simpa using ha.dist_le_mul s t
  change ‖e (c t) - e (a t)‖ * |β s - β t| ≤ Real.pi / 2 * (2 * dist s t + _ + _) at hβ
  change w ∈ e '' rootMedialFarArc hp hy hproper s.val at hw
  rw [hs.1.2] at hw
  obtain ⟨φ, hφ, rfl⟩ := hw
  rw [← segment_eq_Icc hs.1.1, segment_eq_image_lineMap] at hφ
  obtain ⟨v, hv, rfl⟩ := hφ
  let w' := anglePoint (e (c t)) (e (a t)) (AffineMap.lineMap (l t) (u t) v)
  have hw' : w' ∈ e '' rootMedialFarArc hp hy hproper t.val := by
    rw [ht.1.2, ← segment_eq_Icc ht.1.1]
    exact mem_image_of_mem _ (lineMap_mem_segment ℝ _ _ hv)
  have hrad : ‖e (c t) - e (a t)‖ = r t := by
    have h : a t ∈ medialContacts P t.val.val := by rw [hcontacts]; simp
    rw [← dist_eq_norm, e.isometry.dist_eq, dist_comm]
    exact mem_sphere.mp h.2
  have hd₁ : dist (e (a s)) (e (a t)) ≤ dist s t := by
    rw [e.isometry.dist_eq]
    simpa using ha.dist_le_mul s t
  have hm := dist_anglePoint_lineMap_le (e (c s)) (e (a s)) (e (c t)) (e (a t))
    (l s) (u s) (l t) (u t) hv
  rw [e.isometry.dist_eq (c s) (c t), hrad, hends] at hm
  change _ ≤ 2 * dist s t + dist (e (a s)) (e (a t)) + r t * |β s - β t| at hm
  refine ⟨w', hw', hm.trans ?_⟩
  rw [hrad] at hβ
  have hbound := mul_le_mul_of_nonneg_left (add_le_add ha₂ hb₂) Real.pi_pos.le
  nlinarith only [hd₁, hβ, hbound]

theorem exists_locally_lipschitz_rootFarArc_matching {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {y})) (t₀ : T)
    {a b : T → Plane} (ha : LipschitzWith 1 a) (hb : LipschitzWith 1 b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hab : ∀ t : T, b t ≠ a t) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : T) := e '' rootMedialFarArc hp hy hproper t.val
    ∃ L > (0 : ℝ), ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ w ∈ F s,
      ∃ w' ∈ F t, dist w w' ≤ L * dist s t := by
  exact ⟨_, by positivity, local_rootFarArc_matching_uniform hp hy hproper T t₀ ha hb hcontacts hab⟩

/-- The local matching estimate applies when the two contacts are the
projections onto two fixed polygon edges. -/
theorem exists_locally_lipschitz_rootFarArc_matching_of_fixed_edges {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {y})) (t₀ : T)
    (a₁ a₂ b₁ b₂ : Plane)
    (hcontacts : ∀ t : T, medialContacts P t.val.val =
      {closestOnEdge t.val.val a₁ a₂, closestOnEdge t.val.val b₁ b₂})
    (hne : ∀ t : T, closestOnEdge t.val.val b₁ b₂ ≠ closestOnEdge t.val.val a₁ a₂) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : T) := e '' rootMedialFarArc hp hy hproper t.val
    ∃ L > (0 : ℝ), ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ w ∈ F s,
      ∃ w' ∈ F t, dist w w' ≤ L * dist s t := by
  let c (t : T) : Plane := t.val.val
  have hc : LipschitzWith 1 c := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    change dist s t ≤ (1 : ℝ) * dist s t
    simp
  exact exists_locally_lipschitz_rootFarArc_matching hp hy hproper T t₀
    (by simpa only [one_mul, Function.comp_def, c] using (lipschitzWith_closestOnEdge a₁ a₂).comp hc)
    (by simpa only [one_mul, Function.comp_def, c] using (lipschitzWith_closestOnEdge b₁ b₂).comp hc)
    hcontacts hne

end

end Mo510489
