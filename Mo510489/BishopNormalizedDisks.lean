import Mo510489.BishopBentCrosscuts

/-! # Support disks in Bishop's half-plane coordinates -/

namespace Mo510489

open Set Metric Complex
open scoped ComplexConjugate

noncomputable section

/-- The squared power of the normalization pole with respect to a disk. -/
def diskPolePower (q y : ℂ) (r : ℝ) : ℝ := ‖y - q‖ ^ 2 - r ^ 2

/-- The transformed center when the pole lies outside the closed disk. -/
def bishopDiskCenter (x q y : ℂ) (r : ℝ) : ℂ :=
  -Complex.I - (2 * Complex.I * (q - x)) * (conj (y - q) / (diskPolePower q y r : ℂ))

/-- The transformed radius when the pole lies outside the closed disk. -/
def bishopDiskRadius (x q y : ℂ) (r : ℝ) : ℝ :=
  (2 * ‖q - x‖) * r / diskPolePower q y r

private theorem inv_circle_power {A u : ℂ} {r : ℝ}
    (hu : u ≠ 0) (hΔ : ‖A‖ ^ 2 - r ^ 2 ≠ 0) :
    ‖u - A‖ ^ 2 - r ^ 2 =
      (‖A‖ ^ 2 - r ^ 2) * ‖u‖ ^ 2 *
        (‖u⁻¹ - conj A / ((‖A‖ ^ 2 - r ^ 2 : ℝ) : ℂ)‖ ^ 2 -
          (r / (‖A‖ ^ 2 - r ^ 2)) ^ 2) := by
  let Δ := ‖A‖ ^ 2 - r ^ 2
  have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ
  have hnorm : ‖((Δ : ℂ) - u * conj A)‖ ^ 2 - r ^ 2 * ‖u‖ ^ 2 =
      Δ * (‖u - A‖ ^ 2 - r ^ 2) := by
    dsimp [Δ]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have he : u⁻¹ - conj A / (Δ : ℂ) = ((Δ : ℂ) - u * conj A) / ((Δ : ℂ) * u) := by
    field_simp [hΔc, hu]
  change ‖u - A‖ ^ 2 - r ^ 2 = Δ * ‖u‖ ^ 2 * (‖u⁻¹ - conj A / (Δ : ℂ)‖ ^ 2 - (r / Δ) ^ 2)
  rw [he, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, sq_abs, div_pow]
  have hf : Δ * ‖u‖ ^ 2 * (‖((Δ : ℂ) - u * conj A)‖ ^ 2 / (Δ ^ 2 * ‖u‖ ^ 2) - r ^ 2 / Δ ^ 2) =
      (‖((Δ : ℂ) - u * conj A)‖ ^ 2 - r ^ 2 * ‖u‖ ^ 2) / Δ := by
    field_simp [show Δ ≠ 0 from hΔ, norm_ne_zero_iff.mpr hu]
  rw [hf, hnorm, mul_div_cancel_left₀ _ (show Δ ≠ 0 from hΔ)]

private theorem bishopMobius_sub_diskCenter {x q y z : ℂ} {r : ℝ} (hz : z ≠ q) :
    bishopMobius x q z - bishopDiskCenter x q y r =
      -(2 * Complex.I * (q - x)) *
        ((z - q)⁻¹ - conj (y - q) / (diskPolePower q y r : ℂ)) := by
  rw [bishopMobius_eq_inv hz, bishopDiskCenter]
  ring

private theorem bishopDiskRadius_pos {x q y : ℂ} {r : ℝ}
    (hq : q ≠ x) (hr : 0 < r) (hΔ : 0 < diskPolePower q y r) :
    0 < bishopDiskRadius x q y r := by
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  unfold bishopDiskRadius
  positivity

private theorem bishopMobius_mem_ball_iff {x q y z : ℂ} {r : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hr : 0 < r) (hΔ : 0 < diskPolePower q y r) :
    bishopMobius x q z ∈ ball (bishopDiskCenter x q y r) (bishopDiskRadius x q y r) ↔
      z ∈ ball y r := by
  let A := y - q
  let u := z - q
  let Δ := diskPolePower q y r
  let C := 2 * ‖q - x‖
  have hC : 0 < C := mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hq))
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hCnorm : ‖2 * Complex.I * (q - x)‖ = C := by
    unfold C
    rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
  have hzsub : z - y = u - A := by dsimp [u, A]; ring
  have hpow := inv_circle_power (A := A) (u := u) (r := r) (sub_ne_zero.mpr hz) hΔ.ne'
  change ‖u - A‖ ^ 2 - r ^ 2 =
    Δ * ‖u‖ ^ 2 * (‖u⁻¹ - conj A / (Δ : ℂ)‖ ^ 2 - (r / Δ) ^ 2) at hpow
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, bishopMobius_sub_diskCenter hz,
    norm_mul, norm_neg, hCnorm, bishopDiskRadius, mul_div_assoc]
  change C * ‖u⁻¹ - conj A / (Δ : ℂ)‖ < C * (r / Δ) ↔ ‖z - y‖ < r
  rw [mul_lt_mul_iff_of_pos_left hC, hzsub, ← sq_lt_sq₀ (norm_nonneg _) (div_nonneg hr.le hΔ.le),
    ← sq_lt_sq₀ (norm_nonneg _) hr.le]
  constructor
  · intro h
    exact sub_neg.mp (hpow.symm ▸ mul_neg_of_pos_of_neg (mul_pos hΔ (sq_pos_of_pos hu)) (sub_neg.mpr h))
  · intro h
    have hh : Δ * ‖u‖ ^ 2 * (‖u⁻¹ - conj A / (Δ : ℂ)‖ ^ 2 - (r / Δ) ^ 2) < 0 :=
      hpow ▸ sub_neg.mpr h
    exact sub_neg.mp ((mul_lt_mul_iff_of_pos_left (mul_pos hΔ (sq_pos_of_pos hu))).mp (by simpa using hh))

/-- With the pole outside the closed disk, the Möbius image of the open
disk is exactly the open disk with the explicitly transformed data. -/
theorem bishopMobius_image_disk {x q y : ℂ} {r : ℝ}
    (hq : q ≠ x) (hr : 0 < r) (hΔ : 0 < diskPolePower q y r) :
    bishopMobius x q '' ball y r = ball (bishopDiskCenter x q y r) (bishopDiskRadius x q y r) := by
  have hgap : r < ‖y - q‖ := (sq_lt_sq₀ hr.le (norm_nonneg _)).mp (sub_pos.mp hΔ)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hn : z ≠ q := by
      intro he
      rw [he, mem_ball, dist_comm, dist_eq_norm] at hz
      exact hgap.not_ge hz.le
    exact (bishopMobius_mem_ball_iff hq hn hr hΔ).mpr hz
  · intro hw
    have hne : w ≠ -Complex.I := by
      intro he
      rw [he, mem_ball, dist_eq_norm, bishopDiskCenter,
        show -Complex.I - (-Complex.I - (2 * Complex.I * (q - x)) * (conj (y - q) / (diskPolePower q y r : ℂ))) =
          (2 * Complex.I * (q - x)) * (conj (y - q) / (diskPolePower q y r : ℂ)) by ring,
        norm_mul, norm_div,
        norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ, norm_mul, norm_mul, Complex.norm_two,
        Complex.norm_I, mul_one, bishopDiskRadius, mul_div_assoc] at hw
      have hC : 0 < 2 * ‖q - x‖ := mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hq))
      exact hgap.not_ge ((div_lt_div_iff_of_pos_right hΔ).mp ((mul_lt_mul_iff_of_pos_left hC).mp hw)).le
    let z := bishopMobiusInverse x q w
    have he : bishopMobius x q z = w := bishopMobius_bishopMobiusInverse hq hne
    exact ⟨z, (bishopMobius_mem_ball_iff hq (bishopMobiusInverse_ne_pole hq hne) hr hΔ).mp (he.symm ▸ hw), he⟩

/-- The affine functional determining the image of a disk whose
circumference passes through the normalization pole. -/
def bishopPoleDiskFunctional (x q y w : ℂ) : ℝ :=
    2 * ((-(y - q) / (2 * Complex.I * (q - x))) * (w + Complex.I)).re

private theorem bishopMobius_halfPlane_iff {x q y z : ℂ} {r : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hr : 0 < r) (hΔ : diskPolePower q y r = 0) :
    1 < bishopPoleDiskFunctional x q y (bishopMobius x q z) ↔ z ∈ ball y r := by
  let A := y - q
  let u := z - q
  let C : ℂ := 2 * Complex.I * (q - x)
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hq)
  have hu : u ≠ 0 := sub_ne_zero.mpr hz
  have hN : 0 < normSq u := Complex.normSq_pos.mpr hu
  have he : (-A / C) * (bishopMobius x q z + Complex.I) = A / u := by
    rw [bishopMobius_eq_inv hz]
    change (-A / C) * (-Complex.I - C * u⁻¹ + Complex.I) = A / u
    field_simp [hC, hu]
    ring
  have hnorm : ‖A‖ ^ 2 = r ^ 2 := sub_eq_zero.mp hΔ
  have hzy : z - y = u - A := by dsimp [u, A]; ring
  unfold bishopPoleDiskFunctional
  change 1 < 2 * ((-A / C) * (bishopMobius x q z + Complex.I)).re ↔ z ∈ ball y r
  rw [he, Complex.div_re, ← add_div, ← mul_div_assoc, lt_div_iff₀ hN, one_mul,
    mem_ball, dist_eq_norm, hzy, ← sq_lt_sq₀ (norm_nonneg _) hr.le]
  rw [Complex.sq_norm] at hnorm
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hnorm ⊢
  constructor <;> intro h <;> nlinarith only [hnorm, h]

/-- A disk touching the normalization pole maps to an open half-plane. -/
theorem bishopMobius_image_disk_of_pole_on_sphere {x q y : ℂ} {r : ℝ}
    (hq : q ≠ x) (hr : 0 < r) (hΔ : diskPolePower q y r = 0) :
    bishopMobius x q '' ball y r = {w | 1 < bishopPoleDiskFunctional x q y w} := by
  have hnorm : ‖y - q‖ = r :=
    (sq_eq_sq₀ (norm_nonneg _) hr.le).mp (sub_eq_zero.mp hΔ)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hn : z ≠ q := by
      intro he
      rw [he, mem_ball, dist_comm, dist_eq_norm, hnorm] at hz
      exact (lt_irrefl _ hz)
    exact (bishopMobius_halfPlane_iff hq hn hr hΔ).mpr hz
  · intro hw
    have hn : w ≠ -Complex.I := by
      rintro rfl
      change 1 < bishopPoleDiskFunctional x q y (-Complex.I) at hw
      norm_num [bishopPoleDiskFunctional] at hw
    let z := bishopMobiusInverse x q w
    have he : bishopMobius x q z = w := bishopMobius_bishopMobiusInverse hq hn
    exact ⟨z, (bishopMobius_halfPlane_iff hq (bishopMobiusInverse_ne_pole hq hn) hr hΔ).mp
      (he.symm ▸ hw), he⟩

/-- The image of a point on the support circle lies on the explicitly
transformed circle when the pole is outside. -/
theorem bishopMobius_mem_transformed_sphere {x q y z : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hΔ : 0 < diskPolePower q y r) (hz : z ∈ sphere y r) :
    bishopMobius x q z ∈ sphere (bishopDiskCenter x q y r) (bishopDiskRadius x q y r) := by
  have hgap : r < ‖y - q‖ := (sq_lt_sq₀ hr (norm_nonneg _)).mp (sub_pos.mp hΔ)
  have hne : z ≠ q := by
    intro he
    rw [he, mem_sphere, dist_comm, dist_eq_norm] at hz
    exact hgap.ne hz.symm
  have hnorm : ‖(z - q) - (y - q)‖ = r := by
    rw [show z - q - (y - q) = z - y by ring, ← dist_eq_norm]
    exact mem_sphere.mp hz
  have h := norm_inv_sub_circleCenter hr (sub_ne_zero.mpr hne) hnorm hΔ.ne'
  change ‖(z - q)⁻¹ - conj (y - q) / (diskPolePower q y r : ℂ)‖ =
    r / |diskPolePower q y r| at h
  rw [mem_sphere, dist_eq_norm, bishopMobius_sub_diskCenter hne, norm_mul, norm_neg, h, abs_of_pos hΔ,
    norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, bishopDiskRadius, mul_div_assoc]

/-- A chart whose pole is outside the disk preserves its positively
oriented circle tangent, with the displayed positive scale factor. -/
theorem bishopMobius_tangent_on_transformed_sphere {x q y z : ℂ} {r : ℝ}
    (hΔ : 0 < diskPolePower q y r) (hz : z ∈ sphere y r) (hne : z ≠ q) :
    bishopMobiusDeriv x q z * (Complex.I * (z - y)) =
      ((diskPolePower q y r / normSq (z - q) : ℝ) : ℂ) * Complex.I *
        (bishopMobius x q z - bishopDiskCenter x q y r) := by
  let u := z - q
  let A := y - q
  let C : ℂ := 2 * Complex.I * (q - x)
  let Δ := diskPolePower q y r
  have hu : u ≠ 0 := sub_ne_zero.mpr hne
  have hDc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hzsub : z - y = u - A := by dsimp [u, A]; ring
  have hn : ‖u - A‖ = r := by
    rw [← hzsub, ← dist_eq_norm]
    exact mem_sphere.mp hz
  have hsq : (u - A) * conj (u - A) = ((r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hn]
  have hdelta : (Δ : ℂ) - u * conj A = (A - u) * conj u := by
    change ((‖A‖ ^ 2 - r ^ 2 : ℝ) : ℂ) - u * conj A = _
    rw [Complex.ofReal_sub, Complex.sq_norm, ← Complex.mul_conj]
    rw [map_sub] at hsq
    linear_combination hsq
  have hradial : bishopMobius x q z - bishopDiskCenter x q y r =
      (C / (Δ : ℂ)) * (u - A) * (conj u / u) := by
    rw [bishopMobius_sub_diskCenter hne]
    calc
      _ = -C * (((Δ : ℂ) - u * conj A) / ((Δ : ℂ) * u)) := by
        change -C * (u⁻¹ - conj A / (Δ : ℂ)) = _
        field_simp [hu, hDc]
      _ = _ := by
        rw [hdelta]
        field_simp [hu, hDc]
        ring
  rw [hradial, hzsub]
  change C / u ^ 2 * (Complex.I * (u - A)) =
    ((Δ / normSq u : ℝ) : ℂ) * Complex.I * (C / (Δ : ℂ) * (u - A) * (conj u / u))
  rw [Complex.ofReal_div, ← Complex.mul_conj]
  field_simp [hu, hDc, show conj u ≠ 0 from (map_ne_zero (starRingEnd ℂ)).mpr hu]

/-- The sine of the normalized tangent angle is the horizontal radius
component divided by the transformed radius. -/
theorem bishopTangentSine_of_transformed_circle {x q y z : ℂ} {r : ℝ}
    (hr : 0 < r) (hΔ : 0 < diskPolePower q y r) (hz : z ∈ sphere y r) :
    bishopTangentSine x q z (Complex.I * (z - y)) =
      |(bishopMobius x q z - bishopDiskCenter x q y r).re| / bishopDiskRadius x q y r := by
  have hgap : r < ‖y - q‖ := (sq_lt_sq₀ hr.le (norm_nonneg _)).mp (sub_pos.mp hΔ)
  have hne : z ≠ q := by
    intro he
    rw [he, mem_sphere, dist_comm, dist_eq_norm] at hz
    exact hgap.ne hz.symm
  let d := diskPolePower q y r / normSq (z - q)
  have hd : 0 < d := div_pos hΔ (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne))
  let W := bishopMobius x q z - bishopDiskCenter x q y r
  have hW : ‖W‖ = bishopDiskRadius x q y r := by
    rw [← dist_eq_norm]
    exact mem_sphere.mp (bishopMobius_mem_transformed_sphere hr.le hΔ hz)
  unfold bishopTangentSine
  rw [bishopMobius_tangent_on_transformed_sphere hΔ hz hne]
  change |((d : ℂ) * Complex.I * W).im| / ‖(d : ℂ) * Complex.I * W‖ = |W.re| / _
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero, zero_add,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, Complex.norm_I, abs_mul, hW]
  exact mul_div_mul_left _ _ hd.ne'

/-- A change of normalized circular data controls the change of the
tangent sine, as long as the reference radius stays positive. -/
theorem normalizedCircleSine_stability {c c' z z' : ℂ} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hz' : z' ∈ sphere c' r') :
    |(|(z - c).re| / r - |(z' - c').re| / r')| ≤
      (dist z z' + dist c c' + |r - r'|) / r := by
  let a := |(z - c).re|
  let b := |(z' - c').re|
  have hb : b ≤ r' := (Complex.abs_re_le_norm _).trans_eq ((dist_eq_norm _ _).symm.trans (mem_sphere.mp hz'))
  have hdiff : |a - b| ≤ dist z z' + dist c c' := by
    have h₁ : |a - b| ≤ |(z - c).re - (z' - c').re| := by
      simpa only [a, b, Real.norm_eq_abs] using abs_norm_sub_norm_le (z - c).re (z' - c').re
    have h₂ : (z - c).re - (z' - c').re = ((z - z') - (c - c')).re := by
      rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.sub_re]
      ring
    rw [h₂] at h₁
    rw [dist_eq_norm, dist_eq_norm]
    exact h₁.trans ((Complex.abs_re_le_norm _).trans (norm_sub_le _ _))
  change |a / r - b / r'| ≤ _
  have heq : a / r - b / r' = (a - b) / r + (b / r') * ((r' - r) / r) := by
    field_simp [hr.ne', hr'.ne']
    ring
  rw [heq]
  calc
    _ ≤ |(a - b) / r| + |(b / r') * ((r' - r) / r)| := abs_add_le _ _
    _ = |a - b| / r + (b / r') * (|r - r'| / r) := by
      simp only [abs_mul, abs_div, abs_of_pos hr, abs_of_pos hr', show |b| = b from abs_abs _, abs_sub_comm r' r]
    _ ≤ (dist z z' + dist c c') / r + |r - r'| / r := by
      exact add_le_add (div_le_div_of_nonneg_right hdiff hr.le)
        (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hr.le) ((div_le_one hr').mpr hb))
    _ = _ := by ring

/-- A disk disjoint from the one being normalized lies in the lower
half-plane in those coordinates. -/
theorem bishopMobius_image_disjoint_disk_im_nonpos {x q y : ℂ} {r : ℝ}
    (hdis : Disjoint (ball x ‖q - x‖) (ball y r)) :
    bishopMobius x q '' ball y r ⊆ {w | w.im ≤ 0} := by
  rintro _ ⟨z, hz, rfl⟩
  by_contra! h
  have hp : 0 < (bishopMobius x q z).im := lt_of_not_ge h
  have hz' : z ≠ q := by
    intro heq
    have hzero : bishopMobius x q q = 0 := by simp [bishopMobius]
    rw [heq, hzero, Complex.zero_im] at hp
    exact (lt_irrefl _ hp)
  exact disjoint_left.mp hdis (mem_ball.mpr (by rw [dist_eq_norm]; exact (bishopMobius_im_pos_iff hz').mp hp)) hz

/-- The top of a normalized disk disjoint from the support disk is at or
below the real line. -/
theorem bishopDiskCenter_im_add_radius_nonpos {x q y : ℂ} {r : ℝ}
    (hq : q ≠ x) (hr : 0 < r) (hΔ : 0 < diskPolePower q y r)
    (hdis : Disjoint (ball x ‖q - x‖) (ball y r)) :
    (bishopDiskCenter x q y r).im + bishopDiskRadius x q y r ≤ 0 := by
  let c := bishopDiskCenter x q y r
  let R := bishopDiskRadius x q y r
  have hR : 0 < R := bishopDiskRadius_pos hq hr hΔ
  have hsub := bishopMobius_image_disjoint_disk_im_nonpos hdis
  rw [bishopMobius_image_disk hq hr hΔ] at hsub
  have hc : c.im ≤ 0 := hsub (mem_ball_self hR)
  change c.im + R ≤ 0
  by_contra! h
  let t : ℝ := (R - c.im) / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have htR : t < R := by dsimp [t]; linarith
  have hct : c + t * Complex.I ∈ ball c R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, Complex.norm_I, mul_one]
    exact htR
  have hp : (c + t * Complex.I).im ≤ 0 := hsub hct
  rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_one, add_zero] at hp
  dsimp [t] at hp
  linarith

/-- As long as the pole stays outside the closed disk, the transformed
center and radius vary continuously with the original disk data. -/
theorem continuousOn_bishopDiskData (x q : ℂ) :
    ContinuousOn (fun p : ℂ × ℝ => (bishopDiskCenter x q p.1 p.2, bishopDiskRadius x q p.1 p.2))
      {p : ℂ × ℝ | 0 < diskPolePower q p.1 p.2} := by
  let S : Set (ℂ × ℝ) := {p : ℂ × ℝ | 0 < diskPolePower q p.1 p.2}
  have hΔ : Continuous (fun p : ℂ × ℝ => diskPolePower q p.1 p.2) := by
    unfold diskPolePower
    fun_prop
  have hconj : Continuous (fun p : ℂ × ℝ => conj (p.1 - q)) :=
    Complex.continuous_conj.comp (continuous_fst.sub continuous_const)
  have hc : ContinuousOn (fun p : ℂ × ℝ => bishopDiskCenter x q p.1 p.2) S := by
    unfold bishopDiskCenter
    exact continuousOn_const.sub (continuousOn_const.mul (hconj.continuousOn.div
      ((Complex.continuous_ofReal.comp hΔ).continuousOn)
      (fun p hp => Complex.ofReal_ne_zero.mpr (ne_of_gt hp))))
  have hr : ContinuousOn (fun p : ℂ × ℝ => bishopDiskRadius x q p.1 p.2) S := by
    unfold bishopDiskRadius
    exact (continuous_const.mul continuous_snd).continuousOn.div hΔ.continuousOn (fun p hp => ne_of_gt hp)
  exact hc.prodMk hr

end

end Mo510489
