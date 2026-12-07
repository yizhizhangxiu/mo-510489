import Mo510489.BishopFarArcOrientation
import Mo510489.BishopRegularSubtreeGeometry
import Mo510489.BishopRegularStops

/-! # Chord and endpoint angles on the upper or lower part of a stopped disk -/

namespace Mo510489

open Set Metric Complex

noncomputable section

/-- The two contact angles are the signed arcsines of normalized
horizontal position on the lower part of the transformed disk. -/
theorem lower_contact_angle {C w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : w ∈ sphere C r) (him : (w-C).im ≤ 0) {ε : ℝ}
    (he : 0 ≤ ε) (heπ : ε ≤ Real.pi/2) (hs : |(w-C).re| ≤ r*Real.sin ε) :
    let t := Real.arcsin ((w-C).re/r)
    t ∈ Icc (-ε) ε ∧ w = C + (r:ℂ) * (-I) * exp ((t:ℂ)*I) := by
  intro t
  have hrel : |(w-C).re/r| ≤ Real.sin ε := by
    rw [abs_div,abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr (by simpa [mul_comm] using hs)
  have hsin := (abs_le.mp hrel)
  have ht₀ : -ε ≤ t := by
    have h := Real.arcsin_le_arcsin hsin.1
    rwa [← Real.sin_neg,Real.arcsin_sin (by linarith) (by linarith [Real.pi_pos])] at h
  have ht₁ : t ≤ ε := by
    have h := Real.arcsin_le_arcsin hsin.2
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) heπ] at h
  have htSin : Real.sin t = (w-C).re/r := by
    apply Real.sin_arcsin
    · linarith [Real.sin_le_one ε]
    · exact hsin.2.trans (Real.sin_le_one ε)
  have htCos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith,by linarith⟩
  have hwR := mem_sphere.mp hw
  rw [dist_eq_norm] at hwR
  have heq := congrArg (fun q : ℝ => q^2) hwR
  rw [Complex.sq_norm,Complex.normSq_apply] at heq
  have hRe : (w-C).re = r*Real.sin t := by rw [htSin]; field_simp
  have hIm : (w-C).im = -(r*Real.cos t) := by
    have heq' : ((w-C).im)^2 = (r*Real.cos t)^2 := by
      have hs := congrArg (fun x : ℝ => r^2*x) (Real.sin_sq_add_cos_sq t)
      rw [hRe] at heq
      nlinarith only [heq,hs]
    have h := (sq_eq_sq_iff_abs_eq_abs ..).mp heq'
    rw [abs_of_nonpos him,abs_of_nonneg (mul_nonneg hr.le htCos)] at h
    linarith
  refine ⟨⟨ht₀,ht₁⟩,?_⟩
  have heq' : w-C = (r:ℂ)*(-I)*exp ((t:ℂ)*I) := by
    apply Complex.ext <;>
      simp [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im,hRe,hIm]
  linear_combination heq'

/-- The lower half's left-to-right contact chord. When its endpoint
directions are a and b, the midpoint direction and half opening are their
average and half difference. -/
theorem lower_angle_chord (C : ℂ) (r a b : ℝ) :
    let A := C + (r:ℂ)*(-I)*exp ((a:ℂ)*I)
    let B := C + (r:ℂ)*(-I)*exp ((b:ℂ)*I)
    let φ := (a+b)/2
    let δ := (b-a)/2
    let h := r*Real.sin δ
    let m := C + (r:ℂ)*(-I)*exp ((φ:ℂ)*I)*Real.cos δ
    A = m - (h:ℂ)*exp ((φ:ℂ)*I) ∧ B = m + (h:ℂ)*exp ((φ:ℂ)*I) := by
  intro A B φ δ h m
  have hA : a = φ-δ := by dsimp only [φ,δ]; ring
  have hB : b = φ+δ := by dsimp only [φ,δ]; ring
  constructor
  · change C+(r:ℂ)*(-I)*exp ((a:ℂ)*I) = _
    rw [hA]
    apply Complex.ext <;> simp only [m,h,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      Real.sin_sub,Real.cos_sub] <;> ring
  · change C+(r:ℂ)*(-I)*exp ((b:ℂ)*I) = _
    rw [hB]
    apply Complex.ext <;> simp only [m,h,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      Real.sin_add,Real.cos_add] <;> ring

/-- The extreme endpoint angle is exactly the sum of the half opening and
the absolute slope angle. -/
theorem contact_angle_max_eq {a b : ℝ} (h : a ≤ b) :
    (b-a)/2 + |(a+b)/2| = max |a| |b| := by
  rcases le_total 0 (a+b) with h₁|h₁
  · have hb : 0 ≤ b := by linarith
    rw [abs_of_nonneg (show 0 ≤ (a+b)/2 by linarith),abs_of_nonneg hb,
      max_eq_right (abs_le.mpr ⟨by linarith,h⟩)]
    ring
  · have ha : a ≤ 0 := by linarith
    rw [abs_of_nonpos (show (a+b)/2 ≤ 0 by linarith),abs_of_nonpos ha,
      max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring


/-- On a regular first stop the two absolute contact angles have maximum
exactly the angular threshold, measured in the fixed parent chart. -/
theorem RegularMedialStoppingTree.child_contact_angle_max {P : Set OMA.S_mo_510489.Plane}
    {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hhi : hi ≤ 1/2)
    (x : medialAxis P) (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    {a b : OMA.S_mo_510489.Plane} (hpair : medialContacts P y.val = {a,b}) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let q := T.pole x (medialBranchOf y)
    let F := fun z => bishopMobius (e x.val) (e q) (e z)
    let C := bishopDiskCenter (e x.val) (e q) (e y.val) (clearance P y.val)
    let R := bishopDiskRadius (e x.val) (e q) (e y.val) (clearance P y.val)
    let f := fun z => Real.arcsin ((F z-C).re/R)
    Real.arcsin (T.threshold x) = max |f a| |f b| := by
  intro e q F C R f
  obtain ⟨hθ,_⟩ := T.controlled_child_endpoint hhi x y hy
  have hθ0 := (rootFarArcSineMax_mem_unit hp x.property hproper (e q) y).1.trans hθ.le
  have hθ1 : T.threshold x < 1 := by linarith [(T.threshold_bounds x).2]
  have hq := T.pole_spec x (medialBranchOf y)
  have hqs := hq.1.1
  have hqne : q ≠ x.val := by
    have hr := clearance_pos hp.1 hproper x.property.1
    exact dist_pos.mp (hr.trans_eq (mem_sphere.mp hqs).symm)
  have hsafe := hq.2 y (mem_connectedComponentIn y.property)
  let K := clearance P y.val
  have hK : 0 < K := clearance_pos hp.1 hproper y.property.1.1
  have hD : 0 < diskPolePower (e q) (e y.val) K := by
    have hd := lt_of_not_ge (fun h => hsafe (mem_closedBall.mpr h))
    rw [← e.isometry.dist_eq,dist_comm (e q),dist_eq_norm] at hd
    exact sub_pos.mpr ((sq_lt_sq₀ hK.le (norm_nonneg _)).mpr hd)
  have hR : 0 < R := by
    change 0 < (2*‖e q-e x.val‖)*K / diskPolePower (e q) (e y.val) K
    exact div_pos (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr (e.injective.ne hqne)))) hK) hD
  let S z := bishopTangentSine (e x.val) (e q) (e z) (I*(e z-e y.val))
  have hS (z : OMA.S_mo_510489.Plane) (hz : z ∈ medialContacts P y.val) :
      S z = |(F z-C).re/R| := by
    have hz' : e z ∈ sphere (e y.val) K := by
      rw [mem_sphere,e.isometry.dist_eq]
      exact mem_sphere.mp hz.2
    rw [abs_div,abs_of_pos hR]
    exact bishopTangentSine_of_transformed_circle hK hD hz'
  have hB z (hz : z ∈ medialContacts P y.val) : |(F z-C).re/R| ≤ T.threshold x := by
    rw [← hS z hz,← hθ]
    exact farArc_tangent_le_max hp x.property hproper (e q) y (contact_mem_rootMedialFarArc hp x.property hproper y hz)
  obtain ⟨z,hz,_,hmax⟩ := hp.farArcSineMax_attained_at_contact x.property hproper y q hqne hsafe (hθ.symm ▸ hθ1)
  have hm : |(F z-C).re/R| = T.threshold x := (hS z hz).symm.trans (hmax.trans hθ)
  have hA : a ∈ medialContacts P y.val := hpair ▸ mem_insert _ _
  have hB' : b ∈ medialContacts P y.val := hpair ▸ mem_insert_of_mem _ rfl
  have hsign (w : OMA.S_mo_510489.Plane) (hw : w ∈ medialContacts P y.val) :
      |f w| = Real.arcsin |(F w-C).re/R| := by
    let u := (F w-C).re/R
    change |Real.arcsin u| = Real.arcsin |u|
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu,abs_of_nonneg (Real.arcsin_nonneg.mpr hu)]
    · rw [abs_of_nonpos hu,Real.arcsin_neg,abs_of_nonpos (Real.arcsin_nonpos.mpr hu)]
  have hA' : |f a| ≤ Real.arcsin (T.threshold x) := hsign a hA ▸ Real.arcsin_le_arcsin (hB a hA)
  have hB'' : |f b| ≤ Real.arcsin (T.threshold x) := hsign b hB' ▸ Real.arcsin_le_arcsin (hB b hB')
  have hZ : |f z| = Real.arcsin (T.threshold x) := (hsign z hz).trans (congrArg Real.arcsin hm)
  apply le_antisymm _ (max_le hA' hB'')
  rw [← hZ]
  rw [hpair,mem_insert_iff,mem_singleton_iff] at hz
  exact hz.elim (fun h => h ▸ le_max_left _ _) (fun h => h ▸ le_max_right _ _)



/-- A rotation by zero or π places either semicircle in the lower position.
The contact chord is then oriented by increasing real part in that chart. -/
theorem RegularMedialStoppingTree.signed_child_chord {P : Set OMA.S_mo_510489.Plane}
    {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hhi : hi ≤ 1/2)
    (x : medialAxis P) (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    (u : ℝ) (hu : u = 1 ∨ u = -1) {a b : OMA.S_mo_510489.Plane} (hpair : medialContacts P y.val = {a,b}) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let q := T.pole x (medialBranchOf y)
    let F := fun z => (u:ℂ)*bishopMobius (e x.val) (e q) (e z)
    let C := (u:ℂ)*bishopDiskCenter (e x.val) (e q) (e y.val) (clearance P y.val)
    let R := bishopDiskRadius (e x.val) (e q) (e y.val) (clearance P y.val)
    let ε := Real.arcsin (T.threshold x)
    (F a-C).im ≤ 0 → (F b-C).im ≤ 0 → (F a).re < (F b).re →
    ∃ δ φ : ℝ, 0 < δ ∧ ε = δ+|φ| ∧
      let k := (R:ℂ)*(-I)*exp ((φ:ℂ)*I)
      let m := C+k*Real.cos δ
      let h := R*Real.sin δ
      F a = m - (h:ℂ)*exp ((φ:ℂ)*I) ∧ F b = m + (h:ℂ)*exp ((φ:ℂ)*I) ∧
      F a = C + k*exp ((-δ:ℂ)*I) ∧ F b = C + k*exp ((δ:ℂ)*I) := by
  intro e q F C R ε haB hbB hab
  obtain ⟨hθ,_⟩ := T.controlled_child_endpoint hhi x y hy
  have hθ0 := (rootFarArcSineMax_mem_unit hp x.property hproper (e q) y).1.trans hθ.le
  have hθ1 : T.threshold x ≤ 1 := by linarith [(T.threshold_bounds x).2]
  have hε0 : 0 ≤ ε := Real.arcsin_nonneg.mpr hθ0
  have hεπ : ε ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
  have hsε : Real.sin ε = T.threshold x := Real.sin_arcsin (by linarith) hθ1
  have hq := T.pole_spec x (medialBranchOf y)
  obtain ⟨hr,_,hG⟩ := normalized_closed_disk_bound hp x.property hproper hq.1.1 y
    (hq.2 y (mem_connectedComponentIn y.property)) hθ.le
  let G := fun z => bishopMobius (e x.val) (e q) (e z)
  let D := bishopDiskCenter (e x.val) (e q) (e y.val) (clearance P y.val)
  have hsign (z : OMA.S_mo_510489.Plane) :
      |(F z-C).re| = |(G z-D).re| := by
    have h : F z-C = (u:ℂ)*(G z-D) := by dsimp only [F,C,G,D]; ring
    rw [h]
    rcases hu with he|he
    · simp only [he,Complex.ofReal_one,one_mul]
    · rw [he,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,Complex.neg_re,abs_neg]
  have hdata (z : OMA.S_mo_510489.Plane) (hz : z ∈ medialContacts P y.val) :
      F z ∈ sphere C R ∧ |(F z-C).re| ≤ T.threshold x*R := by
    have h := hG z (contact_mem_rootMedialFarArc hp x.property hproper y hz)
    change G z ∈ sphere D R ∧ |(G z-D).re| ≤ T.threshold x*R at h
    refine ⟨?_,hsign z ▸ h.2⟩
    rw [mem_sphere,dist_eq_norm] at h ⊢
    rw [show F z-C = (u:ℂ)*(G z-D) by dsimp only [F,C,G,D]; ring,norm_mul,h.1]
    rcases hu with he|he <;> simp [he]
  have hga := hdata a (hpair ▸ mem_insert _ _)
  have hgb := hdata b (hpair ▸ mem_insert_of_mem _ rfl)
  change 0 < R at hr
  have hala : |(F a-C).re| ≤ R*Real.sin ε := by rw [hsε,mul_comm]; exact hga.2
  have halb : |(F b-C).re| ≤ R*Real.sin ε := by rw [hsε,mul_comm]; exact hgb.2
  let s := Real.arcsin ((F a-C).re/R)
  let t := Real.arcsin ((F b-C).re/R)
  obtain ⟨_,ha⟩ := lower_contact_angle hr hga.1 haB hε0 hεπ hala
  obtain ⟨_,hb⟩ := lower_contact_angle hr hgb.1 hbB hε0 hεπ halb
  have hst : s < t := by
    apply Real.arcsin_lt_arcsin
    · have hs : |(F a-C).re/R| ≤ T.threshold x := by
        rw [abs_div,abs_of_pos hr]
        exact (div_le_iff₀ hr).mpr hga.2
      linarith [(abs_le.mp hs).1]
    · exact (div_lt_div_iff_of_pos_right hr).mpr (by simp only [Complex.sub_re]; linarith)
    · have hs : |(F b-C).re/R| ≤ T.threshold x := by
        rw [abs_div,abs_of_pos hr]
        exact (div_le_iff₀ hr).mpr hgb.2
      exact (abs_le.mp hs).2.trans hθ1
  change F a = C + (R:ℂ)*(-I)*exp ((s:ℂ)*I) at ha
  change F b = C + (R:ℂ)*(-I)*exp ((t:ℂ)*I) at hb
  let δ := (t-s)/2
  let φ := (s+t)/2
  let k := (R:ℂ)*(-I)*exp ((φ:ℂ)*I)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have he (z : OMA.S_mo_510489.Plane) : |Real.arcsin ((F z-C).re/R)| =
      |Real.arcsin ((G z-D).re/R)| := by
    have h : F z-C = (u:ℂ)*(G z-D) := by dsimp only [F,C,G,D]; ring
    rw [h]
    rcases hu with he|he
    · simp only [he,Complex.ofReal_one,one_mul]
    · rw [he,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,Complex.neg_re,neg_div,
        Real.arcsin_neg,abs_neg]
  have hm := T.child_contact_angle_max hhi x y hy hpair
  have hε' : ε = max |s| |t| := by
    change ε = max |Real.arcsin ((G a-D).re/R)| |Real.arcsin ((G b-D).re/R)| at hm
    rw [← he a,← he b] at hm
    exact hm
  have hε : ε = δ+|φ| := hε'.trans (contact_angle_max_eq hst.le).symm
  obtain ⟨hA,hB⟩ := lower_angle_chord C R s t
  refine ⟨δ,φ,hδ,hε,ha.trans hA,hb.trans hB,?_,?_⟩
  · rw [ha]
    have hs : (s:ℂ)*I = (φ:ℂ)*I + (-δ:ℂ)*I := by
      have he : s = φ-δ := by dsimp only [φ,δ]; ring
      nth_rw 1 [he]
      push_cast
      ring
    rw [hs,Complex.exp_add]
    ring
  · rw [hb]
    have ht : (t:ℂ)*I = (φ:ℂ)*I + (δ:ℂ)*I := by
      have he : t = φ+δ := by dsimp only [φ,δ]; ring
      nth_rw 1 [he]
      push_cast
      ring
    rw [ht,Complex.exp_add]
    ring


/-- A regular stopped child's contacts on the lower semicircle have an
actual tilted chord with the exact relation ε = δ + |φ|. The midpoint
formula fixes the orientation needed for the physical child cut. -/
theorem RegularMedialStoppingTree.lower_child_chord {P : Set OMA.S_mo_510489.Plane}
    {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hhi : hi ≤ 1/2)
    (x : medialAxis P) (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    {a b : OMA.S_mo_510489.Plane} (hpair : medialContacts P y.val = {a,b}) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let q := T.pole x (medialBranchOf y)
    let F := fun z => bishopMobius (e x.val) (e q) (e z)
    let C := bishopDiskCenter (e x.val) (e q) (e y.val) (clearance P y.val)
    let R := bishopDiskRadius (e x.val) (e q) (e y.val) (clearance P y.val)
    let ε := Real.arcsin (T.threshold x)
    (F a-C).im ≤ 0 → (F b-C).im ≤ 0 → (F a).re < (F b).re →
    ∃ δ φ : ℝ, 0 < δ ∧ ε = δ+|φ| ∧
      let k := (R:ℂ)*(-I)*exp ((φ:ℂ)*I)
      let m := C+k*Real.cos δ
      let h := R*Real.sin δ
      F a = m - (h:ℂ)*exp ((φ:ℂ)*I) ∧ F b = m + (h:ℂ)*exp ((φ:ℂ)*I) ∧
      F a = C + k*exp ((-δ:ℂ)*I) ∧ F b = C + k*exp ((δ:ℂ)*I) := by
  intro e q F C R ε hA hB hab
  simpa only [Complex.ofReal_one,one_mul] using
    T.signed_child_chord hhi x y hy 1 (Or.inl rfl) hpair
      (by simpa only [Complex.ofReal_one,one_mul] using hA)
      (by simpa only [Complex.ofReal_one,one_mul] using hB)
      (by simpa only [Complex.ofReal_one,one_mul] using hab)

end
end Mo510489
