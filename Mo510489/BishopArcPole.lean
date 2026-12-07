import Mo510489.BishopNearArcSeparation

/-! # Midpoint and Möbius pole of a medial near arc -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 (Plane)

noncomputable section

/-- Each medial near arc of a polygon has two contact endpoints and an
angular midpoint. Its opposite point is outside the closed angular arc. -/
theorem exists_medialNearArc_rotation {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ m ∈ sphere (e x) (clearance P x), ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-δ) δ ∧
      f (-δ) ∈ e '' medialContacts P x ∧ f δ ∈ e '' medialContacts P x ∧
      f (-δ) ≠ f δ ∧ e x - (m - e x) ∉ f '' Icc (-δ) δ := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let C := medialContacts P x
  let S := sphere x (clearance P x) \ C
  let T := sphere (e x) (clearance P x) \ e '' C
  have heS : e '' S = T := by
    change e '' (sphere x (clearance P x) \ C) = T
    rw [image_sdiff e.injective, e.image_sphere]
  have heT : e.symm '' T = S := by rw [← heS, ← image_comp]; simp
  obtain ⟨k, v, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  have hfin : C.Finite := (medialContacts_finite_of_indexed_frontier hp.1 hF x).1
  have hC : e '' C ⊆ sphere (e x) (clearance P x) := by
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_sphere, e.isometry.dist_eq]
    exact mem_sphere.mp ha.2
  obtain ⟨a, ha, b, hb, hab⟩ := hx.2
  have htwo : ∃ a ∈ e '' C, ∃ b ∈ e '' C, b ≠ a :=
    ⟨e a, mem_image_of_mem _ ha, e b, mem_image_of_mem _ hb, fun h => hab (e.injective h).symm⟩
  obtain ⟨z, _, hz⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨p, hpS, he⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx z
  have hpT : e p ∈ T := heS ▸ mem_image_of_mem e hpS
  have heK : e '' connectedComponentIn S p = connectedComponentIn T (e p) := by
    apply subset_antisymm
    · rw [← heS]
      exact e.continuous.continuousOn.image_connectedComponentIn_subset hpS
    · intro w hw
      have h := e.symm.continuous.continuousOn.image_connectedComponentIn_subset hpT
        (mem_image_of_mem e.symm hw)
      rw [heT, e.symm_apply_apply] at h
      exact ⟨e.symm w, h, e.apply_symm_apply w⟩
  obtain ⟨m, hm, δ, hδ, hgap, hl, hu, hne, hq⟩ := circleGap_exists_centered_rotation
    (clearance_pos hp.1 hproper hx.1) hC (hfin.image e) htwo hpT
  refine ⟨m, hm, δ, hδ, ?_, hl, hu, hne, hq⟩
  rw [← hz, he]
  exact heK.trans hgap

/-- The midpoint's opposite point is on the support circle, and is
disjoint from the closed angular arc used for the normalization. -/
theorem antipodal_mem_supportCircle {x m : ℂ} {r : ℝ} (hm : m ∈ sphere x r) :
    x - (m - x) ∈ sphere x r := by
  rw [mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, ← dist_eq_norm]
  exact mem_sphere.mp hm


/-- The opposite-pole Möbius map sends the rotated support circle to the
real coordinate tan(t/2). -/
theorem bishopMobius_supportCircleRotation {x m : ℂ} (hm : m ≠ x) {t : ℝ}
    (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    bishopMobius x (x - (m - x)) (supportCircleRotation x m t) =
      (Real.tan (t / 2) : ℂ) := by
  let d := m - x
  let h : ℂ := ((t / 2 : ℝ) : ℂ) * Complex.I
  let B := Complex.exp h
  let E := Complex.exp ((t : ℂ) * Complex.I)
  let c : ℂ := Real.cos (t / 2)
  let s : ℂ := Real.sin (t / 2)
  have hd : d ≠ 0 := sub_ne_zero.mpr hm
  have hB : B ≠ 0 := Complex.exp_ne_zero _
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have hE : B * B = E := by
    change Complex.exp h * Complex.exp h = _
    rw [← Complex.exp_add]
    change Complex.exp (h + h) = Complex.exp ((t : ℂ) * Complex.I)
    congr 1
    unfold h
    push_cast
    ring
  have hBJ : B * Complex.exp (-h) = 1 := by
    change Complex.exp h * _ = _
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hBform : B = c + s * Complex.I := by
    change Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) = _
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hJform : Complex.exp (-h) = c - s * Complex.I := by
    unfold h
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    change c + (-s) * Complex.I = c - s * Complex.I
    ring
  have hminus : E - 1 = B * (2 * s * Complex.I) := calc
    E - 1 = B * (B - Complex.exp (-h)) := by rw [mul_sub, hE, hBJ]
    _ = _ := by rw [show B - Complex.exp (-h) = 2 * s * Complex.I by rw [hBform, hJform]; ring]
  have hplus : E + 1 = B * (2 * c) := calc
    E + 1 = B * (B + Complex.exp (-h)) := by rw [mul_add, hE, hBJ]
    _ = _ := by rw [show B + Complex.exp (-h) = 2 * c by rw [hBform, hJform]; ring]
  rw [bishopMobius, supportCircleRotation_apply, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  change -Complex.I * (((x + d * E - x) + (x - d - x)) / (x + d * E - (x - d))) = s / c
  rw [show (x + d * E - x) + (x - d - x) = d * (E - 1) by ring,
    show x + d * E - (x - d) = d * (E + 1) by ring, hminus, hplus]
  have he : d * (B * (2 * s * Complex.I)) / (d * (B * (2 * c))) = s * Complex.I / c := by
    field_simp [hd, hB, hc]
  rw [he, ← mul_div_assoc, mul_comm (-Complex.I) (s * Complex.I), mul_assoc, mul_neg,
    Complex.I_mul_I, neg_neg, mul_one]

/-- The real coordinates of the near arc form a symmetric bounded
interval. A positive real scaling sends this interval onto (-1,1). -/
theorem bishopMobius_image_supportCircleRotation {x m : ℂ} (hm : m ≠ x)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    bishopMobius x (x - (m - x)) '' (supportCircleRotation x m '' Ioo (-δ) δ) =
      Complex.ofReal '' Ioo (-Real.tan (δ / 2)) (Real.tan (δ / 2)) := by
  let T := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hδsub : Icc (-δ / 2) (δ / 2) ⊆ T := by
    intro t ht
    exact ⟨by linarith [ht.1, hδ.2], by linarith [ht.2, hδ.2]⟩
  have hle : -δ / 2 ≤ δ / 2 := by linarith [hδ.1]
  have haT := hδsub (left_mem_Icc.mpr hle)
  have hbT := hδsub (right_mem_Icc.mpr hle)
  have htan : Real.tan (-δ / 2) = -Real.tan (δ / 2) := by rw [neg_div, Real.tan_neg]
  apply subset_antisymm
  · rintro w ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have htT := hδsub (show t / 2 ∈ Icc (-δ / 2) (δ / 2) from
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have htπ : t ∈ Ioo (-Real.pi) Real.pi :=
      ⟨(neg_lt_neg hδ.2).trans ht.1, ht.2.trans hδ.2⟩
    refine ⟨Real.tan (t / 2), ⟨?_, ?_⟩, (bishopMobius_supportCircleRotation hm htπ).symm⟩
    · rw [← htan]
      exact Real.strictMonoOn_tan haT htT (by linarith [ht.1])
    · exact Real.strictMonoOn_tan htT hbT (by linarith [ht.2])
  · rintro w ⟨s, hs, rfl⟩
    have hc : ContinuousOn Real.tan (Icc (-δ / 2) (δ / 2)) :=
      Real.continuousOn_tan.mono (fun t ht => (Real.cos_pos_of_mem_Ioo (hδsub ht)).ne')
    obtain ⟨v, hv, he⟩ := intermediate_value_Icc hle hc
      (show s ∈ Icc (Real.tan (-δ / 2)) (Real.tan (δ / 2)) from
        ⟨htan.symm ▸ hs.1.le, hs.2.le⟩)
    have hv₁ := lt_of_le_of_ne hv.1 (fun he' => hs.1.ne (by rw [← he, ← he', htan]))
    have hv₂ := lt_of_le_of_ne hv.2 (fun he' => hs.2.ne (by rw [← he, he']))
    have h2v : 2 * v ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    have h2vπ : 2 * v ∈ Ioo (-Real.pi) Real.pi :=
      ⟨(neg_lt_neg hδ.2).trans h2v.1, h2v.2.trans hδ.2⟩
    refine ⟨_, mem_image_of_mem _ h2v, ?_⟩
    rw [bishopMobius_supportCircleRotation hm h2vπ, mul_div_cancel_left₀ _ two_ne_zero, he]


private theorem ofReal_image_symmetric_interval_div {k : ℝ} (hk : 0 < k) :
    (fun z : ℂ => z / (k : ℂ)) '' (Complex.ofReal '' Ioo (-k) k) =
      Complex.ofReal '' Ioo (-1) 1 := by
  apply subset_antisymm
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t / k, ⟨?_, ?_⟩, Complex.ofReal_div _ _⟩
    · apply (lt_div_iff₀ hk).mpr
      simpa using ht.1
    · apply (div_lt_iff₀ hk).mpr
      simpa using ht.2
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t * k ∈ Ioo (-k) k :=
      ⟨by simpa using mul_lt_mul_of_pos_right ht.1 hk,
        by simpa using mul_lt_mul_of_pos_right ht.2 hk⟩
    refine ⟨(↑(t * k) : ℂ), mem_image_of_mem Complex.ofReal ht', ?_⟩
    change (↑(t * k) : ℂ) / (k : ℂ) = (t : ℂ)
    rw [Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hk.ne')]

/-- Bishop's near-arc normalization for a polygon. The pole is antipodal
to its angular midpoint, avoids the closure of the near arc, and the
positively scaled Möbius map sends the near arc onto (-1,1). -/
theorem exists_medialNearArc_mobius_normalization {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let N := e '' medialNearArc hp hx hy hproper
    ∃ q ∈ sphere (e x) (clearance P x), ∃ k : ℝ, 0 < k ∧ q ∉ closure N ∧
      (fun z => bishopMobius (e x) q z / (k : ℂ)) '' N = Complex.ofReal '' Ioo (-1) 1 := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨m, hm, δ, hδ, hN, _, _, _, hq⟩ := exists_medialNearArc_rotation hp hx hy hproper
  let q := e x - (m - e x)
  let k := Real.tan (δ / 2)
  have hk : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hδ.1])
    (by linarith [hδ.2])
  have hmc : m ≠ e x := by
    intro h
    have hd := mem_sphere.mp hm
    rw [h, dist_self] at hd
    exact (clearance_pos hp.1 hproper hx.1).ne' hd.symm
  have hcont : Continuous (fun t : ℝ => supportCircleRotation (e x) m t) := by
    simp only [supportCircleRotation_apply]
    fun_prop
  refine ⟨q, antipodal_mem_supportCircle hm, k, hk, ?_, ?_⟩
  · rw [hN]
    exact fun h => hq (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image hcont).isClosed h)
  · change ((fun z : ℂ => z / (k : ℂ)) ∘ bishopMobius (e x) q) ''
      (e '' medialNearArc hp hx hy hproper) = _
    rw [image_comp, hN, bishopMobius_image_supportCircleRotation hmc hδ]
    exact ofReal_image_symmetric_interval_div hk


/-- A pole on the support circle that is in the domain and outside the
near arc also avoids the closed target disk when the disks are disjoint. -/
theorem supportCirclePole_avoids_disjoint_medialDisk {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdis : Disjoint (ball x (clearance P x)) (ball y (clearance P y))) {q : ℂ}
    (hqS : q ∈ sphere (Complex.orthonormalBasisOneI.repr.symm x) (clearance P x))
    (hqP : q ∈ Complex.orthonormalBasisOneI.repr.symm '' P)
    (hq : q ∉ Complex.orthonormalBasisOneI.repr.symm '' medialNearArc hp hx hy hproper) :
    q ∉ Complex.orthonormalBasisOneI.repr.symm '' closedBall y (clearance P y) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  rintro ⟨w, hw, rfl⟩
  obtain ⟨z, hz, he⟩ := hqP
  have hwP : w ∈ P := e.injective he ▸ hz
  have hwS : w ∈ sphere x (clearance P x) := by
    rw [mem_sphere, ← e.isometry.dist_eq]
    exact mem_sphere.mp hqS
  exact hq (mem_image_of_mem e
    (mem_medialNearArc_of_disjoint_of_mem_closedBall hp hx hy hproper hdis hwP hwS hw))


/-- For disjoint disks, a pole in the domain and opposite the root near
arc gives a well-defined maximum on the target far arc. -/
theorem exists_isMaxOn_bishopFarArcSine_of_disjoint {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdis : Disjoint (ball x (clearance P x)) (ball y (clearance P y))) {q : ℂ}
    (hqS : q ∈ sphere (Complex.orthonormalBasisOneI.repr.symm x) (clearance P x))
    (hqP : q ∈ Complex.orthonormalBasisOneI.repr.symm '' P)
    (hq : q ∉ Complex.orthonormalBasisOneI.repr.symm '' medialNearArc hp hx hy hproper)
    (hx' : x ∈ medialAxis P \ {y}) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ z ∈ medialFarArc hp hy.1 hx' hproper,
      IsMaxOn (fun w => bishopTangentSine (e x) q (e w) (Complex.I * (e w - e y)))
        (medialFarArc hp hy.1 hx' hproper) z := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hne : q ≠ e x := by
    intro h
    have hd := mem_sphere.mp hqS
    rw [h, dist_self] at hd
    exact (clearance_pos hp.1 hproper hx.1).ne' hd.symm
  have havoid := supportCirclePole_avoids_disjoint_medialDisk hp hx hy hproper hdis hqS hqP hq
  apply exists_isMaxOn_bishopFarArcSine hp hy.1 hx' hproper hne
  rintro ⟨w, hw, rfl⟩
  exact havoid ⟨w, sphere_subset_closedBall hw.1, rfl⟩

end

end Mo510489
