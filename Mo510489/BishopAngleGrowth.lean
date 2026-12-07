import Mo510489.BishopFarArcParameters
import Mo510489.BishopStopping
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Quantitative growth of the Bishop angle on a two-contact family -/

namespace Mo510489

open Set Metric
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane)

noncomputable section

private def signedCircularTangentSine (u q : ℂ) (p : ℂ × ℂ) : ℝ :=
  let v := bishopMobiusDeriv u q p.2 * (Complex.I * (p.2 - p.1))
  v.im / ‖v‖

private theorem contDiffAt_signedCircularTangentSine {u q : ℂ} (hqu : q ≠ u)
    {p : ℂ × ℂ} (hq : p.2 ≠ q) (hp : p.2 ≠ p.1) :
    ContDiffAt ℝ 1 (signedCircularTangentSine u q) p := by
  let D (s : ℂ × ℂ) := bishopMobiusDeriv u q s.2
  let V (s : ℂ × ℂ) := Complex.I * (s.2 - s.1)
  let W (s : ℂ × ℂ) := D s * V s
  have hD : ContDiffAt ℝ 1 D p := by
    have hnum : ContDiff ℂ 1 (fun _ : ℂ × ℂ => 2 * Complex.I * (q - u)) := contDiff_const
    have hden : ContDiff ℂ 1 (fun s : ℂ × ℂ => (s.2 - q) ^ 2) := by fun_prop
    have h : ContDiffAt ℂ 1 D p := hnum.contDiffAt.div hden.contDiffAt
      (pow_ne_zero 2 (sub_ne_zero.mpr hq))
    exact h.restrict_scalars ℝ
  have hV : ContDiff ℝ 1 V := by unfold V; fun_prop
  have hW : ContDiffAt ℝ 1 W p := hD.mul hV.contDiffAt
  have hne : W p ≠ 0 := mul_ne_zero (bishopMobiusDeriv_ne_zero hqu hq)
    (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hp))
  have him : ContDiffAt ℝ 1 (Complex.imCLM ∘ W) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p hW
  exact him.div (hW.norm ℝ hne) (norm_ne_zero_iff.mpr hne)

/-- The tangent sine is Lipschitz on a compact collection of center and
sample pairs that avoid zero radius and the Möbius pole. -/
theorem exists_lipschitzOnWith_circularTangentSine {u q : ℂ} (hqu : q ≠ u)
    {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (havoid : ∀ p ∈ K, p.2 ≠ q ∧ p.2 ≠ p.1) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fun p => bishopTangentSine u q p.2 (Complex.I * (p.2 - p.1))) K := by
  have hloc : LocallyLipschitzOn K (signedCircularTangentSine u q) := by
    intro p hp
    obtain ⟨L, V, hV, hL⟩ := (contDiffAt_signedCircularTangentSine hqu
      (havoid p hp).1 (havoid p hp).2).exists_lipschitzOnWith
    exact ⟨L, V, nhdsWithin_le_nhds hV, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨L, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro p hp p' hp'
  have he (s : ℂ × ℂ) : bishopTangentSine u q s.2 (Complex.I * (s.2 - s.1)) =
      |signedCircularTangentSine u q s| := by
    rw [bishopTangentSine, signedCircularTangentSine, abs_div, abs_of_nonneg (norm_nonneg _)]
  rw [he, he, Real.dist_eq]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hL.dist_le_mul p hp p' hp')

/-- Relative perturbation of a transformed tangent controls its angle sine
with an absolute constant, independently of the disk normalization. -/
private theorem tangentSine_relative_error (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    abs (|a.im| / ‖a‖ - |b.im| / ‖b‖) ≤ 2 * ‖a-b‖ / ‖a‖ := by
  have hA := norm_pos_iff.mpr ha
  have hB := norm_pos_iff.mpr hb
  let k := |b.im| / ‖b‖
  have hk : 0 ≤ k := div_nonneg (abs_nonneg _) hB.le
  have hk' : k ≤ 1 := (div_le_one hB).mpr (Complex.abs_im_le_norm b)
  have hkb : k * ‖b‖ = |b.im| := div_mul_cancel₀ _ hB.ne'
  have hi : abs (|a.im| - |b.im|) ≤ ‖a-b‖ :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (Complex.abs_im_le_norm (a-b))
  have hn := abs_norm_sub_norm_le a b
  change abs (|a.im| / ‖a‖ - k) ≤ _
  rw [div_sub' hA.ne', abs_div, abs_of_pos hA]
  apply div_le_div_of_nonneg_right _ hA.le
  calc
    _ = |(|a.im| - |b.im|) + k * (‖b‖ - ‖a‖)| := by congr 1; linarith only [hkb]
    _ ≤ _ := abs_add_le ..
    _ ≤ 2 * ‖a-b‖ := by
      rw [abs_mul, abs_of_nonneg hk, abs_sub_comm ‖b‖ ‖a‖]
      linarith only [hi, hn, mul_le_mul_of_nonneg_right hk' (abs_nonneg (‖a‖ - ‖b‖))]

/-- At two samples the common nonzero numerator in the Möbius derivative
cancels, leaving only the pole distances and original tangent vectors. -/
theorem bishopTangentSine_relative_error {x q z w v u : ℂ}
    (hx : q ≠ x) (hz : z ≠ q) (hw : w ≠ q) (hv : v ≠ 0) (hu : u ≠ 0) :
    |bishopTangentSine x q z v - bishopTangentSine x q w u| ≤
      2 * ‖v - ((z-q)/(w-q))^2 * u‖ / ‖v‖ := by
  let D := bishopMobiusDeriv x q z
  have hD : D ≠ 0 := bishopMobiusDeriv_ne_zero hx hz
  have he : bishopMobiusDeriv x q w = D * ((z-q)/(w-q))^2 := by
    unfold D bishopMobiusDeriv
    field_simp [sub_ne_zero.mpr hz, sub_ne_zero.mpr hw]
  have h := tangentSine_relative_error (D*v) (bishopMobiusDeriv x q w*u)
    (mul_ne_zero hD hv) (mul_ne_zero (bishopMobiusDeriv_ne_zero hx hw) hu)
  apply h.trans
  rw [he, mul_assoc, ← mul_sub, norm_mul, norm_mul]
  exact le_of_eq (by field_simp [norm_ne_zero_iff.mpr hD, norm_ne_zero_iff.mpr hv])

/-- For nearby samples the change in angle is bounded by the relative
tangent change and displacement measured in units of distance to the pole. -/
theorem bishopTangentSine_le_of_short_displacement {x q z w v u : ℂ}
    (hx : q ≠ x) (hz : z ≠ q) (hw : w ≠ q) (hv : v ≠ 0) (hu : u ≠ 0)
    (hshort : ‖z-w‖ ≤ ‖w-q‖) :
    |bishopTangentSine x q z v - bishopTangentSine x q w u| ≤
      2 * (‖v-u‖ + 3 * (‖z-w‖ / ‖w-q‖) * ‖u‖) / ‖v‖ := by
  let r := (z-q)/(w-q)
  have hden := sub_ne_zero.mpr hw
  have he : r - 1 = (z-w)/(w-q) := by unfold r; field_simp; ring
  have hr : ‖r-1‖ = ‖z-w‖ / ‖w-q‖ := by rw [he, norm_div]
  have hsmall : ‖r-1‖ ≤ 1 := hr.trans_le ((div_le_one (norm_pos_iff.mpr hden)).mpr hshort)
  have hlarge : ‖r+1‖ ≤ 3 := by
    calc
      ‖r+1‖ = ‖(r-1)+2‖ := by ring_nf
      _ ≤ ‖r-1‖ + ‖(2 : ℂ)‖ := norm_add_le ..
      _ ≤ 3 := by rw [Complex.norm_two]; linarith
  have hfactor : ‖1-r^2‖ ≤ 3 * (‖z-w‖ / ‖w-q‖) := by
    rw [show 1-r^2 = -((r-1)*(r+1)) by ring, norm_neg, norm_mul, ← hr, mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left hlarge (norm_nonneg _)
  apply (bishopTangentSine_relative_error hx hz hw hv hu).trans
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change ‖v-r^2*u‖ ≤ _
  rw [show v-r^2*u = (v-u)+(1-r^2)*u by ring]
  exact (norm_add_le ..).trans (by rw [norm_mul]; gcongr)

/-- The circular tangent estimate is explicit in the center displacement,
sample displacement, support radii and pole clearance. -/
theorem circularTangentSine_le_of_short_displacement {x q z w c d : ℂ}
    (hx : q ≠ x) (hz : z ≠ q) (hw : w ≠ q) (hc : z ≠ c) (hd : w ≠ d)
    (hshort : ‖z-w‖ ≤ ‖w-q‖) :
    |bishopTangentSine x q z (Complex.I*(z-c)) - bishopTangentSine x q w (Complex.I*(w-d))| ≤
      2 * ((‖z-w‖ + ‖c-d‖) + 3 * (‖z-w‖ / ‖w-q‖) * ‖w-d‖) / ‖z-c‖ := by
  have h := bishopTangentSine_le_of_short_displacement hx hz hw
    (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hc))
    (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hd)) hshort
  rw [← mul_sub, show z-c-(w-d) = (z-w)-(c-d) by ring] at h
  simp only [norm_mul, Complex.norm_I, one_mul] at h
  exact h.trans (by gcongr; exact norm_sub_le ..)

/-- Maximum tangent sine on the entire far arc at the moving center. -/
def rootFarArcSineMax {P : Set Plane} (hp : JordanPolygon P) {y : Plane}
    (hy : y ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ)
    (t : ↥(medialAxis P \ {y})) : ℝ :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  sSup ((fun w => bishopTangentSine (e y) q (e w)
    (Complex.I * (e w - e t.val))) '' rootMedialFarArc hp hy hproper t)

/-- A one-way matching of far arcs suffices for upper angle growth. The
estimate uses the support radii and the pole clearance of the target far arc. -/
theorem rootFarArcSineMax_sub_le_of_arc_matching {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (s t : ↥(medialAxis P \ {y})) {q : ℂ} {η δ : ℝ}
    (hδ : 0 < δ) (hη : η ≤ δ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (v : ↥(medialAxis P \ {y})) := rootMedialFarArc hp hy hproper v
    q ≠ e y → q ∉ e '' F s → (∀ w ∈ e '' F t, δ ≤ dist w q) →
    (∀ z ∈ e '' F s, ∃ w ∈ e '' F t, dist z w ≤ η) →
    rootFarArcSineMax hp hy hproper q s - rootFarArcSineMax hp hy hproper q t ≤
      2 * ((η + dist s.val t.val) + 3 * (η / δ) * clearance P t.val) / clearance P s.val := by
  intro e F hq hs hg hm
  let g (v : ↥(medialAxis P \ {y})) (w : Plane) := bishopTangentSine (e y) q (e w)
    (Complex.I * (e w - e v.val))
  have hy' : y ∈ medialAxis P \ {s.val} := ⟨hy, fun h => s.property.2 h.symm⟩
  obtain ⟨z, hz, hzmax⟩ := exists_isMaxOn_bishopFarArcSine hp s.property.1 hy' hproper hq hs
  have hgreat : IsGreatest (g s '' F s) (g s z) := by
    refine ⟨mem_image_of_mem _ hz, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hzmax hw
  obtain ⟨_, ⟨w, hw, rfl⟩, hdist⟩ := hm (e z) (mem_image_of_mem _ hz)
  have hRad (v : ↥(medialAxis P \ {y})) {u : Plane} (hu : u ∈ F v) :
      ‖e u - e v.val‖ = clearance P v.val := by
    rw [← dist_eq_norm, e.isometry.dist_eq]
    exact mem_sphere.mp hu.1
  have hgap := hg (e w) (mem_image_of_mem e hw)
  have hne (v : ↥(medialAxis P \ {y})) {u : Plane} (hu : u ∈ F v) : e u ≠ e v.val := by
    apply sub_ne_zero.mp
    apply norm_pos_iff.mp
    rw [hRad v hu]
    exact clearance_pos hp.1 hproper v.property.1.1
  have h := circularTangentSine_le_of_short_displacement hq
    (fun he => hs ⟨z, hz, he⟩) (dist_pos.mp (hδ.trans_le hgap)) (hne s hz) (hne t hw)
    (by simpa only [dist_eq_norm] using hdist.trans (hη.trans hgap))
  rw [hRad s hz, hRad t hw, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    e.isometry.dist_eq (s.val) (t.val)] at h
  have hratio : dist (e z) (e w) / dist (e w) q ≤ η / δ :=
    div_le_div₀ (dist_nonneg.trans hdist) hdist hδ hgap
  have hle : g t w ≤ sSup (g t '' F t) := by
    apply le_csSup _ (mem_image_of_mem _ hw)
    refine ⟨1, ?_⟩
    rintro _ ⟨a, _, rfl⟩
    exact (bishopTangentSine_mem_Icc ..).2
  change sSup (g s '' F s) - sSup (g t '' F t) ≤ _
  rw [hgreat.csSup_eq]
  apply (sub_le_sub_left hle (g s z)).trans
  apply (le_abs_self _).trans (h.trans ?_)
  gcongr <;> exact infDist_nonneg

/-- A one-way matching of far arcs suffices for upper angle growth. The
estimate uses the support radii and the pole clearance of the target disk. -/
theorem rootFarArcSineMax_sub_le_of_matching {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (s t : ↥(medialAxis P \ {y})) {q : ℂ} {η δ : ℝ}
    (hδ : 0 < δ) (hη : η ≤ δ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (v : ↥(medialAxis P \ {y})) := rootMedialFarArc hp hy hproper v
    q ≠ e y → q ∉ e '' F s → δ ≤ dist q (e t.val) - clearance P t.val →
    (∀ z ∈ e '' F s, ∃ w ∈ e '' F t, dist z w ≤ η) →
    rootFarArcSineMax hp hy hproper q s - rootFarArcSineMax hp hy hproper q t ≤
      2 * ((η + dist s.val t.val) + 3 * (η / δ) * clearance P t.val) / clearance P s.val := by
  intro e F hq hs hg hm
  apply rootFarArcSineMax_sub_le_of_arc_matching hp hy hproper s t hδ hη hq hs _ hm
  rintro _ ⟨w, hw, rfl⟩
  have h := dist_triangle q (e w) (e t.val)
  rw [dist_comm q (e w), e.isometry.dist_eq, mem_sphere.mp hw.1] at h
  linarith

/-- Every far-arc maximum belongs to the unit interval, including for a
pole where the totalized tangent function takes the value zero. -/
theorem rootFarArcSineMax_mem_unit {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ)
    (s : ↥(medialAxis P \ {y})) : rootFarArcSineMax hp hy hproper q s ∈ Icc 0 1 := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let S := (fun w => bishopTangentSine (e y) q (e w) (Complex.I * (e w - e s.val))) '' rootMedialFarArc hp hy hproper s
  change sSup S ∈ _
  have hb : S ⊆ Icc (0:ℝ) 1 := by
    rintro _ ⟨w, _, rfl⟩
    exact bishopTangentSine_mem_Icc ..
  rcases S.eq_empty_or_nonempty with he | ⟨w, hw⟩
  · simp [he]
  · exact ⟨(hb hw).1.trans (le_csSup (bddAbove_Icc.mono hb) hw),
      csSup_le ⟨w, hw⟩ fun v hv => (hb hv).2⟩

/-- Measured in units of both source radius and target far-arc pole
clearance, one-sided maximum growth has an absolute constant. -/
theorem rootFarArcSineMax_scaled_growth {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (s t : ↥(medialAxis P \ {y})) {q : ℂ} {D R : ℝ} (hR : 0 < R)
    (hrs : R ≤ clearance P s.val) (hd : dist s.val t.val ≤ D) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (v : ↥(medialAxis P \ {y})) := rootMedialFarArc hp hy hproper v
    q ≠ e y → q ∉ e '' F s → (∀ w ∈ e '' F t, R ≤ dist w q) →
    (∀ z ∈ e '' F s, ∃ w ∈ e '' F t, dist z w ≤ D) →
    rootFarArcSineMax hp hy hproper q s - rootFarArcSineMax hp hy hproper q t ≤ 16 * (D/R) := by
  intro e F hq hs hg hm
  by_cases hshort : D ≤ R
  · have hr : clearance P t.val ≤ clearance P s.val + dist s.val t.val := by
      rw [dist_comm]
      exact infDist_le_infDist_add_dist
    have h := rootFarArcSineMax_sub_le_of_arc_matching hp hy hproper s t hR hshort hq hs hg hm
    apply h.trans
    apply (div_le_iff₀ (hR.trans_le hrs)).mpr
    have hD := dist_nonneg.trans hd
    have he : D/R * R = D := div_mul_cancel₀ _ hR.ne'
    have h₁ := mul_le_mul_of_nonneg_left hrs (div_nonneg hD hR.le)
    have h₂ := mul_le_mul_of_nonneg_left (show clearance P t.val ≤ 2 * clearance P s.val by linarith)
      (div_nonneg hD hR.le)
    nlinarith only [he, h₁, h₂, hd]
  · have ha := (rootFarArcSineMax_mem_unit hp hy hproper q s).2
    have hb := (rootFarArcSineMax_mem_unit hp hy hproper q t).1
    have h := (one_le_div hR).mpr (le_of_not_ge hshort)
    linarith

/-- The distance from any pole to the moving far arc inherits the same
absolute local matching constant, on one neighborhood for all poles. -/
theorem local_farArc_infDist_variation {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (t₀ : T) {a b : T → Plane}
    (ha : LipschitzWith 1 a) (hb : LipschitzWith 1 b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hne : ∀ t : T, b t ≠ a t) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : T) := e '' rootMedialFarArc hp hy hproper t.val
    ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ q : ℂ,
      |infDist q (F s) - infDist q (F t)| ≤ (3 + 2 * Real.pi) * dist s t := by
  intro e F
  obtain ⟨V, hV, hm⟩ := local_rootFarArc_matching_uniform hp hy hproper T t₀ ha hb hcontacts hne
  have step {s t : T} (hs : s ∈ V) (ht : t ∈ V) (q : ℂ) :
      infDist q (F t) ≤ infDist q (F s) + (3 + 2 * Real.pi) * dist s t := by
    obtain ⟨hc, hn⟩ := medialFarArc_compact_nonempty hp s.val.property.1
      (show y ∈ medialAxis P \ {s.val.val} from ⟨hy, fun h => s.val.property.2 h.symm⟩) hproper
    obtain ⟨z, hz, he⟩ := (hc.image e.continuous).exists_infDist_eq_dist (hn.image e) q
    obtain ⟨w, hw, hd⟩ := hm s hs t ht z hz
    change infDist q (F s) = dist q z at he
    exact (infDist_le_dist_of_mem hw).trans ((dist_triangle q z w).trans (by rw [← he]; gcongr))
  refine ⟨V, hV, fun s hs t ht q => abs_le.mpr ?_⟩
  have h₁ := step hs ht q
  have h₂ := step ht hs q
  rw [dist_comm t s] at h₂
  constructor <;> linarith

/-- On any two-contact chart with nonexpansive labels, an angle increase
costs a definite center displacement measured in the source support radius
or in the distance from the pole to the target far arc, whichever is smaller. -/
theorem local_angle_gap_mul_farArc_scale_le {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (t₀ : T) {a b : T → Plane}
    (ha : LipschitzWith 1 a) (hb : LipschitzWith 1 b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hne : ∀ t : T, b t ≠ a t) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : T) := e '' rootMedialFarArc hp hy hproper t.val
    ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ q : ℂ, q ≠ e y → q ∉ F s → q ∉ F t →
      let R := min (clearance P s.val.val) (infDist q (F t))
      0 < R ∧
        (rootFarArcSineMax hp hy hproper q s.val - rootFarArcSineMax hp hy hproper q t.val) *
          R ≤ 16 * (3 + 2 * Real.pi) * dist s t := by
  intro e F
  obtain ⟨V, hV, hm⟩ := local_rootFarArc_matching_uniform hp hy hproper T t₀ ha hb hcontacts hne
  refine ⟨V, hV, ?_⟩
  intro s hs t ht q hq hsafe hsafe' R
  obtain ⟨hc, hn⟩ := medialFarArc_compact_nonempty hp t.val.property.1
    (show y ∈ medialAxis P \ {t.val.val} from ⟨hy, fun h => t.val.property.2 h.symm⟩) hproper
  have hR : 0 < R := lt_min (clearance_pos hp.1 hproper s.val.property.1.1)
    (((hc.image e.continuous).isClosed.notMem_iff_infDist_pos (hn.image e)).mp hsafe')
  let D := (3 + 2 * Real.pi) * dist s t
  have hd : dist s.val.val t.val.val ≤ D := by
    change dist s t ≤ (3 + 2 * Real.pi) * dist s t
    nlinarith [mul_nonneg Real.pi_pos.le (dist_nonneg (x := s) (y := t)), dist_nonneg (x := s) (y := t)]
  have h := rootFarArcSineMax_scaled_growth hp hy hproper s.val t.val hR
    (min_le_left _ _) hd hq hsafe (fun w hw => (min_le_right _ _).trans
      (by rw [dist_comm]; exact infDist_le_dist_of_mem hw)) (hm s hs t ht)
  refine ⟨hR, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ hR] at h
  simpa only [D, mul_assoc] using h

/-- A single base center supplies the scale for a two-sided angle bound.
Only the source far arc must avoid the pole. -/
theorem local_abs_angle_gap_at_source_scale {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (t₀ : T) {a b : T → Plane}
    (ha : LipschitzWith 1 a) (hb : LipschitzWith 1 b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hne : ∀ t : T, b t ≠ a t) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : T) := e '' rootMedialFarArc hp hy hproper t.val
    ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ q : ℂ, q ≠ e y → q ∉ F s →
      let R := min (clearance P s.val.val) (infDist q (F s))
      |rootFarArcSineMax hp hy hproper q s.val - rootFarArcSineMax hp hy hproper q t.val| *
        R ≤ 32 * (3 + 2 * Real.pi) * dist s t := by
  intro e F
  obtain ⟨U, hU, hdist⟩ := local_farArc_infDist_variation hp hy hproper T t₀ ha hb hcontacts hne
  obtain ⟨V, hV, hg⟩ := local_angle_gap_mul_farArc_scale_le hp hy hproper T t₀ ha hb hcontacts hne
  refine ⟨U ∩ V, Filter.inter_mem hU hV, ?_⟩
  intro s hs t ht q hq hsafe R
  let D := (3 + 2 * Real.pi) * dist s t
  let M (v : T) := rootFarArcSineMax hp hy hproper q v.val
  have hd : dist s t ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg Real.pi_pos.le (dist_nonneg (x := s) (y := t)), dist_nonneg (x := s) (y := t)]
  have hD := dist_nonneg.trans hd
  change |M s - M t| * R ≤ _
  suffices |M s - M t| * R ≤ 32 * D by simpa only [D, mul_assoc] using this
  by_cases hsmall : 2 * D < R
  · have hscale₁ : R ≤ clearance P s.val.val := min_le_left _ _
    have hscale₂ : R ≤ infDist q (F s) := min_le_right _ _
    have hgap := (abs_le.mp (hdist s hs.1 t ht.1 q)).2
    change infDist q (F s) - infDist q (F t) ≤ D at hgap
    have hrad : clearance P s.val.val ≤ clearance P t.val.val + dist s t :=
      infDist_le_infDist_add_dist
    have htsafe : q ∉ F t := by
      intro h
      have hz := infDist_le_dist_of_mem (x := q) h
      rw [dist_self] at hz
      linarith
    have h₁ := (hg s hs.2 t ht.2 q hq hsafe htsafe).2
    have h₂ := (hg t ht.2 s hs.2 q hq htsafe hsafe).2
    rw [dist_comm t s] at h₂
    change (M s - M t) * min _ _ ≤ _ at h₁
    change (M t - M s) * min _ _ ≤ _ at h₂
    have hst : R / 2 ≤ min (clearance P s.val.val) (infDist q (F t)) := le_min (by linarith) (by linarith)
    have hts : R / 2 ≤ min (clearance P t.val.val) (infDist q (F s)) := le_min (by linarith) (by linarith)
    dsimp [D]
    by_cases h : 0 ≤ M s - M t
    · rw [abs_of_nonneg h]
      nlinarith only [h₁, mul_le_mul_of_nonneg_left hst h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      nlinarith only [h₂, mul_le_mul_of_nonneg_left hts (show 0 ≤ M t - M s by linarith)]
  · have h₁ := rootFarArcSineMax_mem_unit hp hy hproper q s.val
    have h₂ := rootFarArcSineMax_mem_unit hp hy hproper q t.val
    have hab : |M s - M t| ≤ 1 := abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
    have hR : 0 ≤ R := le_min infDist_nonneg infDist_nonneg
    nlinarith only [mul_le_mul_of_nonneg_right hab hR, le_of_not_gt hsmall, hD]

/-- Local bounds with a common slope propagate on a real interval by
partitioning the traversal into subordinate subintervals. -/
theorem abs_sub_le_on_traversal {a b C : ℝ} (hab : a ≤ b) (f : Icc a b → ℝ)
    (hlocal : ∀ x, ∃ U ∈ 𝓝 x, ∀ s ∈ U, ∀ t ∈ U,
      |f s - f t| ≤ C * dist (s : Icc a b) t) (v : Icc a b) :
    |f ⟨a, le_rfl, hab⟩ - f v| ≤ C * (v.val - a) := by
  choose V hV hbound using hlocal
  let lift (s : Icc a v.val) : Icc a b := ⟨s.val, s.property.1, s.property.2.trans v.property.2⟩
  have hc : Continuous lift := continuous_subtype_val.subtype_mk _
  let U (x : Icc a b) := lift ⁻¹' interior (V x)
  obtain ⟨t, ht, hmono, ⟨m, hm⟩, hcover⟩ := exists_monotone_Icc_subset_open_cover_Icc
    v.property.1 (c := U) (fun x => isOpen_interior.preimage hc)
    (fun z _ => mem_iUnion.mpr ⟨lift z, mem_interior_iff_mem_nhds.mpr (hV _)⟩)
  have hf (i : ℕ) : |f (lift (t 0)) - f (lift (t i))| ≤ C * ((t i).val - (t 0).val) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨j, hj⟩ := hcover i
      have hi := hmono (Nat.le_succ i)
      have h := hbound j _ (interior_subset (hj (left_mem_Icc.mpr hi))) _
        (interior_subset (hj (right_mem_Icc.mpr hi)))
      change _ ≤ C * dist (t i).val (t (i+1)).val at h
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (t i).val ≤ (t (i+1)).val from hi))] at h
      have htri := dist_triangle (f (lift (t 0))) (f (lift (t i))) (f (lift (t (i+1))))
      simp only [Real.dist_eq] at htri
      linarith only [ih, h, htri]
  have hzero : lift (t 0) = ⟨a, le_rfl, hab⟩ := Subtype.ext ht
  have hend : lift (t m) = v := Subtype.ext (hm m le_rfl)
  simpa only [hzero, hend, ht, hm m le_rfl] using hf m

/-- Over a whole Lipschitz traversal of a two-contact family, the angle
change controls length in units of the starting scale. The open cover
and the number of chart changes do not enter the constant. -/
theorem traversal_angle_gap_at_start_scale {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) {a b : T → Plane}
    (ha : LipschitzWith 1 a) (hb : LipschitzWith 1 b)
    (hcontacts : ∀ t : T, medialContacts P t.val.val = {a t, b t})
    (hne : ∀ t : T, b t ≠ a t) {u v : ℝ} (huv : u ≤ v)
    {γ : Icc u v → T} {K : ℝ≥0} (hγ : LipschitzWith K γ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F (t : Icc u v) := e '' rootMedialFarArc hp hy hproper (γ t).val
    let start : Icc u v := ⟨u, le_rfl, huv⟩
    let stop : Icc u v := ⟨v, huv, le_rfl⟩
    ∀ q : ℂ, q ≠ e y → q ∉ F start →
      let R := min (clearance P (γ start).val.val) (infDist q (F start))
      let M (t : Icc u v) := rootFarArcSineMax hp hy hproper q (γ t).val
      |M start - M stop| * R ≤ 64 * (3 + 2 * Real.pi) * K * (v-u) := by
  intro e F start stop q hq hsafe R M
  let L := 3 + 2 * Real.pi
  let B := L * K
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.pi_pos]
  have hB : 0 ≤ B := mul_nonneg (zero_le_one.trans hL) K.coe_nonneg
  have hBK : (K:ℝ) ≤ B := by simpa [B] using mul_le_mul_of_nonneg_right hL K.coe_nonneg
  have len : 0 ≤ v-u := sub_nonneg.mpr huv
  have hR : 0 ≤ R := le_min infDist_nonneg infDist_nonneg
  change _ ≤ 64 * L * K * (v-u)
  by_cases hshort : 2 * B * (v-u) < R
  · have hpos : 0 < R := lt_of_le_of_lt (by positivity) hshort
    have gap (t : Icc u v) : |infDist q (F start) - infDist q (F t)| ≤ B * (t.val-u) := by
      apply abs_sub_le_on_traversal huv (fun j => infDist q (F j)) _ t
      intro x
      obtain ⟨U, hU, h⟩ := local_farArc_infDist_variation hp hy hproper T (γ x) ha hb hcontacts hne
      refine ⟨γ ⁻¹' U, hγ.continuous.continuousAt hU, fun s hs t ht => ?_⟩
      exact (h _ hs _ ht q).trans (by dsimp [B]; rw [mul_assoc]; gcongr; exact hγ.dist_le_mul s t)
    have scale (t : Icc u v) :
        R/2 ≤ min (clearance P (γ t).val.val) (infDist q (F t)) := by
      have h₁ : R ≤ clearance P (γ start).val.val := min_le_left _ _
      have h₂ : R ≤ infDist q (F start) := min_le_right _ _
      have hr : clearance P (γ start).val.val ≤ clearance P (γ t).val.val + dist (γ start) (γ t) :=
        infDist_le_infDist_add_dist
      have hd := hγ.dist_le_mul start t
      change _ ≤ (K:ℝ) * dist u t.val at hd
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.property.1)] at hd
      have hg := (abs_le.mp (gap t)).2
      have hlen := mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 u) hB
      have hK := mul_le_mul_of_nonneg_right hBK (sub_nonneg.mpr t.property.1)
      apply le_min <;> linarith
    have hg : |M start - M stop| ≤ (64 * B / R) * (v-u) := by
      apply abs_sub_le_on_traversal huv M _ stop
      intro x
      obtain ⟨U, hU, h⟩ := local_abs_angle_gap_at_source_scale hp hy hproper T (γ x) ha hb hcontacts hne
      refine ⟨γ ⁻¹' U, hγ.continuous.continuousAt hU, fun s hs t ht => ?_⟩
      have hqs : q ∉ F s := by
        intro hm
        have hz := infDist_le_dist_of_mem (x := q) hm
        rw [dist_self] at hz
        linarith [(scale s).trans (min_le_right _ _)]
      have hloc := h _ hs _ ht q hq hqs
      have hscaled := mul_le_mul_of_nonneg_left (scale s) (abs_nonneg (M s - M t))
      change |M s - M t| * _ ≤ 32 * L * dist (γ s) (γ t) at hloc
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      have hd := mul_le_mul_of_nonneg_left (hγ.dist_le_mul s t) (show 0 ≤ 32*L by positivity)
      dsimp [B]
      nlinarith only [hscaled, hloc, hd]
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos] at hg
    simpa only [B, mul_assoc] using hg
  · have hs := rootFarArcSineMax_mem_unit hp hy hproper q (γ start).val
    have ht := rootFarArcSineMax_mem_unit hp hy hproper q (γ stop).val
    have hab : |M start - M stop| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    have hlarge := le_of_not_gt hshort
    have hlen := mul_nonneg hB len
    dsimp [B] at hlarge hlen
    nlinarith only [mul_le_mul_of_nonneg_right hab hR, hlarge, hlen]

/-- For fixed contact edges, the far-arc matching theorem supplies the
displacement bound in the explicit one-sided growth estimate. -/
theorem exists_local_rootFarArcSineMax_growth_of_fixed_edges {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (t₀ : T) (a₁ a₂ b₁ b₂ : Plane)
    (hcontacts : ∀ t : T, medialContacts P t.val.val =
      {closestOnEdge t.val.val a₁ a₂, closestOnEdge t.val.val b₁ b₂})
    (hne : ∀ t : T, closestOnEdge t.val.val b₁ b₂ ≠ closestOnEdge t.val.val a₁ a₂) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let L := 3 + 2 * Real.pi
    ∃ V ∈ 𝓝 t₀, ∀ s ∈ V, ∀ t ∈ V, ∀ q : ℂ,
      q ≠ e y → q ∉ e '' rootMedialFarArc hp hy hproper s.val →
      ∀ δ > (0 : ℝ), δ ≤ dist q (e t.val.val) - clearance P t.val.val →
      L * dist s t ≤ δ →
      rootFarArcSineMax hp hy hproper q s.val - rootFarArcSineMax hp hy hproper q t.val ≤
        (2 * ((L+1) + 3 * (L/δ) * clearance P t.val.val) / clearance P s.val.val) *
          dist s t := by
  intro e L
  let c (t : T) : Plane := t.val.val
  have hc : LipschitzWith 1 c := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    change dist s t ≤ (1 : ℝ) * dist s t
    simp
  obtain ⟨V, hV, hm⟩ := local_rootFarArc_matching_uniform hp hy hproper T t₀
    (by simpa only [one_mul, Function.comp_def, c] using (lipschitzWith_closestOnEdge a₁ a₂).comp hc)
    (by simpa only [one_mul, Function.comp_def, c] using (lipschitzWith_closestOnEdge b₁ b₂).comp hc)
    hcontacts hne
  refine ⟨V, hV, ?_⟩
  intro s hs t ht q hq havoid δ hδ hgap hshort
  apply (rootFarArcSineMax_sub_le_of_matching hp hy hproper s.val t.val hδ hshort
    hq havoid hgap (hm s hs t ht)).trans
  change 2 * (L * dist s t + dist s t + 3 * (L * dist s t / δ) * _) / _ ≤ _
  exact le_of_eq (by ring)

set_option maxHeartbeats 500000 in
/-- On a fixed two-edge contact family the maximum angle sine is locally
Lipschitz in the center, provided the pole lies strictly outside the
closed support disk at the base center. -/
theorem exists_locally_lipschitz_rootFarArcSineMax_of_fixed_edges {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (t₀ : T) (a₁ a₂ b₁ b₂ : Plane)
    (hcontacts : ∀ t : T, medialContacts P t.val.val =
      {closestOnEdge t.val.val a₁ a₂, closestOnEdge t.val.val b₁ b₂})
    (hne : ∀ t : T, closestOnEdge t.val.val b₁ b₂ ≠ closestOnEdge t.val.val a₁ a₂)
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (hq₀ : clearance P t₀.val.val < dist q (Complex.orthonormalBasisOneI.repr.symm t₀.val.val)) :
    ∃ L : ℝ≥0, ∃ V ∈ 𝓝 t₀, LipschitzOnWith L
      (fun t : T => rootFarArcSineMax hp hy hproper q t.val) V := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let c (t : T) : Plane := t.val.val
  let r (t : T) := clearance P (c t)
  let F (t : T) := rootMedialFarArc hp hy hproper t.val
  let g (t : T) (w : Plane) := bishopTangentSine (e y) q (e w) (Complex.I * (e w - e (c t)))
  let M (t : T) := rootFarArcSineMax hp hy hproper q t.val
  obtain ⟨L, hL, V, hV, hmatch⟩ := exists_locally_lipschitz_rootFarArc_matching_of_fixed_edges
    hp hy hproper T t₀ a₁ a₂ b₁ b₂ hcontacts hne
  have hr (t : T) : 0 < r t := clearance_pos hp.1 hproper t.val.property.1.1
  let δ := min (r t₀) (dist q (e (c t₀)) - r t₀) / 2
  have hδ : 0 < δ := half_pos (lt_min (hr t₀) (sub_pos.mpr hq₀))
  have hδr : δ < r t₀ := (half_lt_self (lt_min (hr t₀) (sub_pos.mpr hq₀))).trans_le
    (min_le_left _ _)
  have hδq : δ < dist q (e (c t₀)) - r t₀ :=
    (half_lt_self (lt_min (hr t₀) (sub_pos.mpr hq₀))).trans_le (min_le_right _ _)
  have hc : Continuous c := continuous_subtype_val.comp continuous_subtype_val
  have hrc : Continuous r := (continuous_infDist_pt Pᶜ).comp hc
  have hrad : ∀ᶠ t in 𝓝 t₀, δ < r t := hrc.continuousAt (Ioi_mem_nhds hδr)
  have hgap : ∀ᶠ t in 𝓝 t₀, δ < dist q (e (c t)) - r t :=
    ((continuous_const.dist (e.continuous.comp hc)).sub hrc).continuousAt (Ioi_mem_nhds hδq)
  let U := V ∩ {t | δ < r t ∧ δ < dist q (e (c t)) - r t}
  have hU : U ∈ 𝓝 t₀ := by
    have hV' : ∀ᶠ t in 𝓝 t₀, t ∈ V := hV
    exact hV'.and (hrad.and hgap)
  have hqgap {t : T} (ht : t ∈ U) {w : Plane} (hw : w ∈ F t) : δ < dist (e w) q := by
    have htri := dist_triangle q (e w) (e (c t))
    rw [e.isometry.dist_eq, mem_sphere.mp hw.1, dist_comm q (e w)] at htri
    linarith [ht.2.2]
  let C := e '' closure P
  let K : Set (ℂ × ℂ) := (C ×ˢ C) ∩
    {p | δ ≤ dist p.2 q ∧ δ ≤ dist p.2 p.1}
  have hC : IsCompact C := hp.2.1.isCompact_closure.image e.continuous
  have hK : IsCompact K := (hC.prod hC).inter_right
    ((isClosed_le continuous_const (continuous_snd.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_snd.dist continuous_fst)))
  have hKavoid (p : ℂ × ℂ) (ht : p ∈ K) : p.2 ≠ q ∧ p.2 ≠ p.1 := by
    exact ⟨dist_pos.mp (hδ.trans_le ht.2.1), dist_pos.mp (hδ.trans_le ht.2.2)⟩
  obtain ⟨C₁, hC₁⟩ := exists_lipschitzOnWith_circularTangentSine hqu hK hKavoid
  have hKmem {t : T} (ht : t ∈ U) {w : Plane} (hw : w ∈ F t) : (e (c t), e w) ∈ K := by
    have hwP : w ∈ closure P := by
      apply closure_mono (ball_clearance_subset P (c t))
      rw [closure_ball _ (hr t).ne']
      exact sphere_subset_closedBall hw.1
    refine ⟨⟨mem_image_of_mem e (subset_closure t.val.property.1.1), mem_image_of_mem e hwP⟩,
      (hqgap ht hw).le, ?_⟩
    rw [e.isometry.dist_eq, mem_sphere.mp hw.1]
    exact ht.2.1.le
  have hmax {t : T} (ht : t ∈ U) : ∃ w ∈ F t, M t = g t w ∧ ∀ w' ∈ F t, g t w' ≤ M t := by
    have hy' : y ∈ medialAxis P \ {c t} := ⟨hy, fun h => t.val.property.2 h.symm⟩
    have hqno : q ∉ e '' F t := by
      rintro ⟨w, hw, he⟩
      have hd := hqgap ht hw
      rw [he, dist_self] at hd
      exact hδ.not_gt hd
    obtain ⟨w, hw, hwmax⟩ := exists_isMaxOn_bishopFarArcSine
      hp t.val.property.1 hy' hproper hqu hqno
    have he : IsGreatest (g t '' F t) (g t w) := by
      refine ⟨mem_image_of_mem _ hw, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact hwmax hv
    refine ⟨w, hw, he.csSup_eq, fun v hv => ?_⟩
    change g t v ≤ sSup (g t '' F t)
    rw [he.csSup_eq]
    exact hwmax hv
  let D : ℝ≥0 := C₁ * ⟨max 1 L, (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)⟩
  have hstep {s t : T} (hs : s ∈ U) (ht : t ∈ U) : M s ≤ M t + (D : ℝ) * dist s t := by
    obtain ⟨w, hw, he, _⟩ := hmax hs
    obtain ⟨_, _, _, htmax⟩ := hmax ht
    obtain ⟨_, ⟨w', hw', rfl⟩, hdist⟩ :=
      hmatch s hs.1 t ht.1 (e w) (mem_image_of_mem e hw)
    have hb := hC₁.dist_le_mul (e (c s), e w) (hKmem hs hw)
      (e (c t), e w') (hKmem ht hw')
    change dist (g s w) (g t w') ≤ (C₁ : ℝ) *
      max (dist (e (c s)) (e (c t))) (dist (e w) (e w')) at hb
    rw [e.isometry.dist_eq] at hb
    have hpair : max (dist (c s) (c t)) (dist (e w) (e w')) ≤ max 1 L * dist s t := by
      apply max_le
      · change dist s t ≤ _
        exact (one_mul (dist s t)).symm.le.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      · exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    have hcD : (C₁ : ℝ) * (max 1 L * dist s t) = (D : ℝ) * dist s t := by
      change (C₁ : ℝ) * (max 1 L * dist s t) = ((C₁ : ℝ) * max 1 L) * dist s t
      ring
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hpair C₁.coe_nonneg)
    rw [hcD, Real.dist_eq] at hb'
    linarith [le_abs_self (g s w - g t w'), htmax w' hw']
  refine ⟨D, U, hU, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro s hs t ht
  change dist (M s) (M t) ≤ _
  rw [Real.dist_eq, abs_le]
  have hst := hstep hs ht
  have hts := hstep ht hs
  rw [dist_comm t s] at hts
  constructor <;> linarith


/-- A running maximum on a compact interval retains the Lipschitz
constant of the instantaneous angle. -/
theorem lipschitzOnWith_runningAngleMax {g : ℝ → ℝ} {a b : ℝ} {L : ℝ≥0}
    (hg : LipschitzOnWith L g (Icc a b)) :
    LipschitzOnWith L (fun t => sSup (g '' Icc a t)) (Icc a b) := by
  let A (t : ℝ) := sSup (g '' Icc a t)
  have hmax {t : ℝ} (ht : t ∈ Icc a b) : ∃ p ∈ Icc a t,
      A t = g p ∧ ∀ p' ∈ Icc a t, g p' ≤ A t := by
    obtain ⟨p, hp, h⟩ := isCompact_Icc.exists_isMaxOn
      ⟨t, right_mem_Icc.mpr ht.1⟩
      (hg.continuousOn.mono (Icc_subset_Icc le_rfl ht.2))
    have he : IsGreatest (g '' Icc a t) (g p) := by
      refine ⟨mem_image_of_mem _ hp, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact h hw
    refine ⟨p, hp, he.csSup_eq, fun p' hp' => ?_⟩
    change g p' ≤ sSup (g '' Icc a t)
    rw [he.csSup_eq]
    exact h hp'
  have hmono {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      A s ≤ A t := by
    obtain ⟨p, hp, h, _⟩ := hmax hs
    obtain ⟨_, _, _, hm⟩ := hmax ht
    rw [h]
    exact hm p ⟨hp.1, hp.2.trans hst⟩
  have hstep {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      A t ≤ A s + (L : ℝ) * (t - s) := by
    obtain ⟨p, hp, h, _⟩ := hmax ht
    obtain ⟨_, _, _, hm⟩ := hmax hs
    rw [h]
    rcases le_total p s with hps | hsp
    · exact (hm p ⟨hp.1, hps⟩).trans (le_add_of_nonneg_right
        (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hst)))
    · have hdist := hg.dist_le_mul p ⟨hp.1, hp.2.trans ht.2⟩ s hs
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsp)] at hdist
      have hle := mul_le_mul_of_nonneg_left (sub_le_sub_right hp.2 s) L.coe_nonneg
      have hgs := hm s (right_mem_Icc.mpr hs.1)
      linarith [le_abs_self (g p - g s)]
  refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
  intro s hs t ht
  change dist (A s) (A t) ≤ _
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (hmono hs ht h))]
    nlinarith only [hstep hs ht h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (hmono ht hs h))]
    nlinarith only [hstep ht hs h]

/-- A first stopping threshold on a Lipschitz angle segment cannot be
reached before the corresponding angle gap has been traversed. -/
theorem exists_first_angle_threshold_with_growth {g : ℝ → ℝ} {a b κ : ℝ} {L : ℝ≥0}
    (hab : a ≤ b) (hg : LipschitzOnWith L g (Icc a b))
    (ha : g a < κ) (hb : κ ≤ g b) :
    ∃ t ∈ Ioc a b, g t = κ ∧ (∀ s ∈ Ico a t, g s < κ) ∧
      IsGreatest (g '' Icc a t) κ ∧ κ - g a ≤ (L : ℝ) * (t - a) := by
  obtain ⟨t, ht, h, hbefore, hmax⟩ := exists_first_angle_threshold hab hg.continuousOn ha hb
  have hd := hg.dist_le_mul t ⟨ht.1.le, ht.2⟩ a (left_mem_Icc.mpr hab)
  rw [Real.dist_eq, Real.dist_eq, h, abs_of_pos (sub_pos.mpr ha),
    abs_of_pos (sub_pos.mpr ht.1)] at hd
  exact ⟨t, ht, h, hbefore, hmax, hd⟩


/-- On a compact two-edge family whose closed disks avoid the pole,
one Lipschitz constant controls the actual far-arc angle maxima. -/
theorem exists_lipschitzWith_rootFarArcSineMax_of_compact_fixed_edges {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (hT : IsCompact T) (a₁ a₂ b₁ b₂ : Plane)
    (hcontacts : ∀ t : T, medialContacts P t.val.val =
      {closestOnEdge t.val.val a₁ a₂, closestOnEdge t.val.val b₁ b₂})
    (hne : ∀ t : T, closestOnEdge t.val.val b₁ b₂ ≠ closestOnEdge t.val.val a₁ a₂)
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (hq : ∀ t : T, clearance P t.val.val <
      dist q (Complex.orthonormalBasisOneI.repr.symm t.val.val)) :
    ∃ L : ℝ≥0, LipschitzWith L (fun t : T => rootFarArcSineMax hp hy hproper q t.val) := by
  let := isCompact_iff_compactSpace.mp hT
  have hloc : LocallyLipschitz (fun t : T => rootFarArcSineMax hp hy hproper q t.val) :=
    fun t => exists_locally_lipschitz_rootFarArcSineMax_of_fixed_edges hp hy hproper
      T t a₁ a₂ b₁ b₂ hcontacts hne hqu (hq t)
  obtain ⟨L, hL⟩ := (locallyLipschitzOn_univ.mpr hloc).exists_lipschitzOnWith_of_compact
    (isCompact_univ : IsCompact (univ : Set T))
  exact ⟨L, lipschitzOnWith_univ.mp hL⟩

/-- A threshold for the actual far-arc maximum on a Lipschitz path in a
compact two-edge family has a first hit with a positive travel bound. -/
theorem exists_first_rootFarArcSineMax_threshold_of_compact_fixed_edges {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (hT : IsCompact T) (a₁ a₂ b₁ b₂ : Plane)
    (hcontacts : ∀ t : T, medialContacts P t.val.val =
      {closestOnEdge t.val.val a₁ a₂, closestOnEdge t.val.val b₁ b₂})
    (hne : ∀ t : T, closestOnEdge t.val.val b₁ b₂ ≠ closestOnEdge t.val.val a₁ a₂)
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (hq : ∀ t : T, clearance P t.val.val <
      dist q (Complex.orthonormalBasisOneI.repr.symm t.val.val))
    {a b κ : ℝ} (hab : a ≤ b) {γ : ℝ → T} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc a b))
    (ha : rootFarArcSineMax hp hy hproper q (γ a).val < κ)
    (hb : κ ≤ rootFarArcSineMax hp hy hproper q (γ b).val) :
    let g (t : ℝ) := rootFarArcSineMax hp hy hproper q (γ t).val
    ∃ L : ℝ≥0, ∃ t ∈ Ioc a b, g t = κ ∧
      (∀ s ∈ Ico a t, g s < κ) ∧ IsGreatest (g '' Icc a t) κ ∧
      κ - g a ≤ (L : ℝ) * (t - a) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_rootFarArcSineMax_of_compact_fixed_edges
    hp hy hproper T hT a₁ a₂ b₁ b₂ hcontacts hne hqu hq
  let g (t : ℝ) := rootFarArcSineMax hp hy hproper q (γ t).val
  have hg : LipschitzOnWith (L * K) g (Icc a b) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs t ht
    have h := (hL.dist_le_mul (γ s) (γ t)).trans
      (mul_le_mul_of_nonneg_left (hγ.dist_le_mul s hs t ht) L.coe_nonneg)
    simpa only [NNReal.coe_mul, mul_assoc] using h
  exact ⟨L * K, exists_first_angle_threshold_with_growth hab hg ha hb⟩


/-- The pole constructed in the active component gives the required
disk clearance on every compact fixed-edge subfamily of that component. -/
theorem JordanPolygon.exists_lipschitzWith_rootFarArcSineMax_on_compact_fixed_edges
    {P : Set Plane} (hp : JordanPolygon P) {y x q : Plane} (hy : y ∈ medialAxis P)
    (hx : x ∈ medialAxis P \ {y}) (hproper : P ≠ univ)
    (hqS : q ∈ sphere y (clearance P y)) (hqP : q ∈ P)
    (hqN : q ∉ medialNearArc hp hy hx hproper)
    (T : Set ↥(medialAxis P \ {y})) (hT : IsCompact T)
    (hbranch : ∀ t : T, t.val.val ∈ connectedComponentIn (medialAxis P \ {y}) x)
    (a₁ a₂ b₁ b₂ : Plane)
    (hcontacts : ∀ t : T, medialContacts P t.val.val =
      {closestOnEdge t.val.val a₁ a₂, closestOnEdge t.val.val b₁ b₂})
    (hne : ∀ t : T, closestOnEdge t.val.val b₁ b₂ ≠ closestOnEdge t.val.val a₁ a₂) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ L : ℝ≥0, LipschitzWith L (fun t : T => rootFarArcSineMax hp hy hproper (e q) t.val) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hqu : e q ≠ e y := by
    intro h
    have hd := mem_sphere.mp hqS
    rw [e.injective h, dist_self] at hd
    exact (clearance_pos hp.1 hproper hy.1).ne' hd.symm
  refine exists_lipschitzWith_rootFarArcSineMax_of_compact_fixed_edges hp hy hproper
    T hT a₁ a₂ b₁ b₂ hcontacts hne hqu ?_
  intro t
  rw [e.isometry.dist_eq]
  exact lt_of_not_ge (fun h => hp.pole_avoids_closedDisks_in_medialComponent
    hy hx hproper hqS hqP hqN (hbranch t) (mem_closedBall.mpr h))

end

end Mo510489
