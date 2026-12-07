import Mo510489.PolygonWinding
import Mo510489.MedialSpokes
import Mo510489.MedialAxisNearProjection
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap

/-! # Separating the gaps between boundary contacts -/

namespace Mo510489

open Set Metric Complex
open scoped Topology
open OMA.S_mo_510489

noncomputable section

private def spokeLog (x a : ℂ) (L : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.log ((z - x) / (z - a)) + L z

private theorem continuousOn_spokeLog {U : Set ℂ} {x a : ℂ} {L : ℂ → ℂ}
    (hL : ContinuousOn L U) (ha : a ∉ U) :
    ContinuousOn (spokeLog x a L) (U \ segment ℝ x a) := by
  unfold spokeLog
  apply ContinuousOn.add _ (hL.mono sdiff_subset)
  apply ContinuousOn.clog
  · exact (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn
      (fun z hz => sub_ne_zero.mpr (fun he => ha (he ▸ hz.1)))
  · intro z hz
    have h := edgeQuotient_mem_slitPlane (p := z) (a := a) (b := x) (t := 1)
      (by rw [segment_symm]; exact hz.2) ⟨zero_le_one, le_rfl⟩
    rw [AffineMap.lineMap_apply_one,
      show (x - z) / (a - z) = (z - x) / (z - a) from by
        rw [show x - z = -(z - x) by ring, show a - z = -(z - a) by ring, neg_div_neg_eq]] at h
    exact h

private theorem exp_spokeLog {U : Set ℂ} {x a : ℂ} {L : ℂ → ℂ} (ha : a ∉ U)
    (hL : ∀ z ∈ U, Complex.exp (L z) = z - a) {z : ℂ} (hz : z ∈ U \ segment ℝ x a) :
    Complex.exp (spokeLog x a L z) = z - x := by
  have hza : z - a ≠ 0 := sub_ne_zero.mpr (fun he => ha (he ▸ hz.1))
  have hzx : z - x ≠ 0 := sub_ne_zero.mpr (fun he => hz.2 (he.symm ▸ left_mem_segment ℝ x a))
  rw [spokeLog, Complex.exp_add, Complex.exp_log (div_ne_zero hzx hza), hL z hz.1, div_mul_cancel₀ _ hza]

private theorem abs_arg_lt_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |Complex.arg z| < Real.pi / 2 := by
  exact abs_lt.mpr ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz),
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)⟩

private theorem log_mul_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.log z + Complex.log w = Complex.log (z * w) := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hm : w ≠ 0 := by intro h; simp [h] at hw
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_of_re_pos hz)
  have h' := abs_lt.mp (abs_arg_lt_pi_div_two_of_re_pos hw)
  have he : Complex.exp (Complex.log z + Complex.log w) = z * w := by
    rw [Complex.exp_add, Complex.exp_log hn, Complex.exp_log hm]
  rw [← he, Complex.log_exp]
  · rw [Complex.add_im, Complex.log_im, Complex.log_im]
    linarith [h.1, h'.1]
  · rw [Complex.add_im, Complex.log_im, Complex.log_im]
    linarith [h.2, h'.2]

/-- The angle measured in the chart with a slit through contact a. -/
def contactAngle (x a z : ℂ) : ℝ :=
  Complex.arg ((z - x) / (x - a))

private theorem circle_contact_ratios_re_pos {x a z : ℂ} {r : ℝ}
    (ha : a ∈ sphere x r) (hz : z ∈ sphere x r) (hne : z ≠ a) :
    0 < ((z - x) / (z - a)).re ∧ 0 < ((z - a) / (x - a)).re := by
  let u := z - x
  let v := a - x
  have he : ‖u‖ = ‖v‖ := by
    change ‖z - x‖ = ‖a - x‖
    rw [← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hz, mem_sphere.mp ha]
  have hne' : u ≠ v := fun h => hne (by dsimp [u, v] at h; linear_combination h)
  have hv : v ≠ 0 := by
    intro h
    have hu := norm_eq_zero.mp (he.trans (norm_eq_zero.mpr h))
    exact hne' (hu.trans h.symm)
  have huv : u - v ≠ 0 := sub_ne_zero.mpr hne'
  have h₁ : (u / (u - v)).re = 1 / 2 := by
    have hn := (Complex.normSq_pos.mpr huv).ne'
    rw [Complex.div_re, ← add_div, div_eq_iff hn]
    have hsq := congrArg (fun s : ℝ => s ^ 2) he
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq ⊢
    nlinarith only [hsq]
  have h₂ : (u / v).re < 1 := by
    have hnorm : ‖u / v‖ = 1 := by rw [norm_div, he, div_self (norm_ne_zero_iff.mpr hv)]
    have hone : u / v ≠ 1 := fun h => hne' ((div_eq_iff hv).mp h |>.trans (one_mul v))
    refine lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq hnorm) ?_
    intro heq
    apply hone
    have him := Complex.sq_norm_sub_sq_re (u / v)
    rw [hnorm, heq] at him
    have hzero : (u / v).im = 0 := by nlinarith
    exact Complex.ext heq hzero
  have hsub : z - a = u - v := by dsimp [u, v]; ring
  have hneg : x - a = -v := by dsimp [v]; ring
  rw [hsub, hneg]
  have hcalc : (u - v) / -v = 1 - u / v := by field_simp [hv]; ring
  rw [h₁, hcalc, Complex.sub_re, Complex.one_re]
  exact ⟨by norm_num, sub_pos.mpr h₂⟩

private theorem spokeLog_im_on_circle {U : Set ℂ} {x a z : ℂ} {r : ℝ} {L : ℂ → ℂ}
    (ha : a ∈ sphere x r) (hz : z ∈ sphere x r) (hne : z ≠ a)
    (hseg : segment ℝ x z ⊆ U) (hL : ContinuousOn L U)
    (hexp : ∀ w ∈ U, Complex.exp (L w) = w - a) :
    (spokeLog x a L z).im = contactAngle x a z + (L x).im := by
  have hamiss : a ∉ U := by
    intro h
    exact Complex.exp_ne_zero (L a) (by rw [hexp a h, sub_self])
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hne
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr (fun h => hamiss (h ▸ hseg (left_mem_segment ℝ _ _)))
  have hinc := edgeLog_eq_sub_of_continuous_log hL hexp hamiss hseg
  have heq : L z = Complex.log ((z - a) / (x - a)) + L x := by
    unfold edgeLog at hinc
    exact eq_add_of_sub_eq hinc.symm
  obtain ⟨h₁, h₂⟩ := circle_contact_ratios_re_pos ha hz hne
  have hp : ((z - x) / (z - a)) * ((z - a) / (x - a)) = (z - x) / (x - a) := by
    field_simp [hza, hxa]
  rw [spokeLog, heq, ← add_assoc, log_mul_of_re_pos h₁ h₂, hp, Complex.add_im, Complex.log_im]
  rfl


private theorem spokeLog_sub_eq_of_preconnected {U T : Set ℂ} {x a b p q : ℂ}
    {L M : ℂ → ℂ} (hT : IsPreconnected T)
    (hTa : T ⊆ U \ segment ℝ x a) (hTb : T ⊆ U \ segment ℝ x b)
    (ha : a ∉ U) (hb : b ∉ U) (hL : ContinuousOn L U) (hM : ContinuousOn M U)
    (heL : ∀ z ∈ U, Complex.exp (L z) = z - a)
    (heM : ∀ z ∈ U, Complex.exp (M z) = z - b) (hp : p ∈ T) (hq : q ∈ T) :
    spokeLog x a L q - spokeLog x b M q = spokeLog x a L p - spokeLog x b M p := by
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
  let lift (z : T) := spokeLog x a L z.val - spokeLog x b M z.val
  let exp (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have hc : Continuous lift :=
    (((continuousOn_spokeLog hL ha).mono hTa).sub
      ((continuousOn_spokeLog hM hb).mono hTb)).domRestrict
  have he (z : T) : Complex.exp (lift z) = 1 := by
    have hne : z.val - x ≠ 0 := sub_ne_zero.mpr
      (fun h => (hTa z.property).2 (h.symm ▸ left_mem_segment ℝ x a))
    dsimp only [lift]
    rw [Complex.exp_sub, exp_spokeLog ha heL (hTa z.property),
      exp_spokeLog hb heM (hTb z.property), div_self hne]
  have heq : exp ∘ lift = exp ∘ (fun _ : T => lift ⟨p, hp⟩) := by
    funext z
    exact Subtype.ext ((he z).trans (he ⟨p, hp⟩).symm)
  have h := Complex.isCoveringMap_exp.eq_of_comp_eq hc continuous_const heq ⟨p, hp⟩ rfl
  exact congrFun h ⟨q, hq⟩

/-- The angular parametrization with the contact a at both ends. -/
def anglePoint (x a : ℂ) (θ : ℝ) : ℂ :=
  x + (x - a) * Complex.exp ((θ : ℂ) * Complex.I)

/-- Applying the angle recovered from a point returns that point on the circle. -/
theorem anglePoint_contactAngle {x a z : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : a ∈ sphere x r) (hz : z ∈ sphere x r) :
    anglePoint x a (contactAngle x a z) = z := by
  have hxa : ‖x - a‖ = r := by rw [← dist_eq_norm, dist_comm, mem_sphere.mp ha]
  have hzx : ‖z - x‖ = r := by rw [← dist_eq_norm, mem_sphere.mp hz]
  have hn : x - a ≠ 0 := norm_ne_zero_iff.mp (hxa ▸ hr.ne')
  have hu : ‖(z - x) / (x - a)‖ = 1 := by rw [norm_div, hxa, hzx, div_self hr.ne']
  have he := Complex.norm_mul_exp_arg_mul_I ((z - x) / (x - a))
  rw [hu, Complex.ofReal_one, one_mul] at he
  rw [anglePoint, contactAngle, he, mul_comm (x - a), div_mul_cancel₀ _ hn]
  ring

/-- A support-circle point distinct from the slit lies strictly inside the angle chart. -/
theorem contactAngle_mem_Ioo {x a z : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : a ∈ sphere x r) (hz : z ∈ sphere x r) (hne : z ≠ a) :
    contactAngle x a z ∈ Ioo (-Real.pi) Real.pi := by
  refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) ?_⟩
  intro he
  change contactAngle x a z = Real.pi at he
  have h := anglePoint_contactAngle hr ha hz
  rw [he, anglePoint, Complex.exp_pi_mul_I] at h
  exact hne (by linear_combination -h)

private theorem arg_exp_angle {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  have hi : (((θ : ℂ) * Complex.I)).im = θ := by simp [Complex.mul_im]
  have hl := Complex.log_exp (x := (θ : ℂ) * Complex.I) (by rw [hi]; exact hθ.1) (by
    rw [hi]; exact hθ.2.le)
  simpa only [Complex.log_im, hi] using congrArg Complex.im hl

private theorem anglePoint_mem_sphere {x a : ℂ} {r θ : ℝ} (ha : a ∈ sphere x r) :
    anglePoint x a θ ∈ sphere x r := by
  rw [mem_sphere, dist_eq_norm, anglePoint, add_sub_cancel_left, norm_mul,
    Complex.norm_exp, show (((θ : ℂ) * Complex.I)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero, mul_one, ← dist_eq_norm, dist_comm, mem_sphere.mp ha]

private theorem contactAngle_anglePoint {x a : ℂ} {θ : ℝ} (hxa : x ≠ a)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) : contactAngle x a (anglePoint x a θ) = θ := by
  rw [contactAngle, anglePoint, add_sub_cancel_left, mul_comm (x - a),
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxa), arg_exp_angle hθ]

private theorem contactAngle_sub {x a b z : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (hz : z ∈ sphere x r)
    (hba : b ≠ a) (hza : z ≠ a) :
    let θ := contactAngle x a z
    let β := contactAngle x a b
    (θ < β → θ - contactAngle x b z = β - Real.pi) ∧
      (β < θ → θ - contactAngle x b z = β + Real.pi) := by
  let θ := contactAngle x a z
  let β := contactAngle x a b
  change (θ < β → θ - contactAngle x b z = β - Real.pi) ∧
    (β < θ → θ - contactAngle x b z = β + Real.pi)
  have hθ := contactAngle_mem_Ioo hr ha hz hza
  have hβ := contactAngle_mem_Ioo hr ha hb hba
  change -Real.pi < θ ∧ θ < Real.pi at hθ
  change -Real.pi < β ∧ β < Real.pi at hβ
  have hxa : x - a ≠ 0 := by
    intro he
    have hd := mem_sphere.mp ha
    rw [← dist_comm, dist_eq_norm, he, norm_zero] at hd
    linarith
  have he : (z - x) / (x - b) = -Complex.exp (((θ - β : ℝ) : ℂ) * Complex.I) := by
    conv_lhs =>
      rw [← anglePoint_contactAngle hr ha hz, ← anglePoint_contactAngle hr ha hb]
    change (anglePoint x a θ - x) / (x - anglePoint x a β) = _
    simp only [anglePoint, add_sub_cancel_left, sub_add_eq_sub_sub, sub_self, zero_sub]
    rw [Complex.ofReal_sub, sub_mul (↑θ : ℂ) (↑β : ℂ) I, Complex.exp_sub, div_neg]
    field_simp [hxa, Complex.exp_ne_zero]
  have hminus : Complex.exp ((-(Real.pi : ℂ)) * I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  constructor
  · intro h
    have hbound : θ - β + Real.pi ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hθ.1, hβ.2], by linarith⟩
    have he' : (z - x) / (x - b) = Complex.exp (((θ - β + Real.pi : ℝ) : ℂ) * I) := by
      rw [he, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
        mul_neg_one]
    rw [contactAngle, he', arg_exp_angle hbound]
    ring
  · intro h
    have hbound : θ - β - Real.pi ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith, by linarith [hθ.2, hβ.1]⟩
    have he' : (z - x) / (x - b) = Complex.exp (((θ - β - Real.pi : ℝ) : ℂ) * I) := by
      rw [he, Complex.ofReal_sub (θ - β) Real.pi, sub_mul (↑(θ - β) : ℂ) (↑Real.pi : ℂ) I,
        sub_eq_add_neg (↑(θ - β) * I) (↑Real.pi * I), Complex.exp_add,
        ← neg_mul, hminus, mul_neg_one]
    rw [contactAngle, he', arg_exp_angle hbound]
    ring


private theorem segment_subset_of_ball_subset {U : Set ℂ} {x z : ℂ} {r : ℝ}
    (hr : 0 < r) (hball : ball x r ⊆ U) (hz : z ∈ sphere x r) (hzU : z ∈ U) :
    segment ℝ x z ⊆ U := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · apply hball
    rw [mem_ball, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_comm,
      mem_sphere.mp hz]
    exact mul_lt_of_lt_one_left hr hlt
  · simpa using hzU

/-- In a simply connected open set, distinct gaps of an inscribed circle
cannot be joined after removing all segments from its center to its contacts. -/
theorem circleGap_mem_connectedComponentIn_of_preconnected {U C T : Set ℂ}
    {x p q : ℂ} {r : ℝ} (hU : IsSimplyConnected U) (ho : IsOpen U) (hr : 0 < r)
    (hball : ball x r ⊆ U) (hC : C ⊆ sphere x r \ U) (hne : C.Nonempty)
    (hT : IsPreconnected T) (hsub : T ⊆ U \ ⋃ a ∈ C, segment ℝ x a)
    (hp : p ∈ T) (hq : q ∈ T) (hps : p ∈ sphere x r) (hqs : q ∈ sphere x r) :
    q ∈ connectedComponentIn (sphere x r \ C) p := by
  have hqU := (hsub hq).1
  have hqC : q ∉ C := fun h => (hC h).2 hqU
  obtain ⟨a, ha⟩ := hne
  have has := (hC ha).1
  have haU := (hC ha).2
  have hxa : x ≠ a := fun h => haU (h ▸ hball (mem_ball_self hr))
  obtain ⟨L, hL, heL⟩ := Complex.exists_continuousOn_eqOn_exp_comp hU ho
    (g := fun z : ℂ => z - a) (continuous_id.sub continuous_const).continuousOn (by
      rintro ⟨z, hz, he⟩
      exact haU (sub_eq_zero.mp he ▸ hz))
  have hsub' {a' : ℂ} (ha' : a' ∈ C) : T ⊆ U \ segment ℝ x a' :=
    fun z hz => ⟨(hsub hz).1, fun hz' => (hsub hz).2 (mem_iUnion₂.mpr ⟨a', ha', hz'⟩)⟩
  let θ := contactAngle x a p
  let φ := contactAngle x a q
  have hordered {p' q' : ℂ} (hp'T : p' ∈ T) (hq'T : q' ∈ T)
      (hp's : p' ∈ sphere x r) (hq's : q' ∈ sphere x r)
      (hle : contactAngle x a p' ≤ contactAngle x a q') :
      q' ∈ connectedComponentIn (sphere x r \ C) p' := by
    let θ' := contactAngle x a p'
    let φ' := contactAngle x a q'
    have hp'U := (hsub hp'T).1
    have hq'U := (hsub hq'T).1
    have hp'C : p' ∉ C := fun h => (hC h).2 hp'U
    have hq'C : q' ∉ C := fun h => (hC h).2 hq'U
    have hp'ne : p' ≠ a := fun h => hp'C (h.symm ▸ ha)
    have hq'ne : q' ≠ a := fun h => hq'C (h.symm ▸ ha)
    have hθ' := contactAngle_mem_Ioo hr has hp's hp'ne
    have hφ' := contactAngle_mem_Ioo hr has hq's hq'ne
    have hsθ : anglePoint x a θ' = p' := anglePoint_contactAngle hr has hp's
    have hsφ : anglePoint x a φ' = q' := anglePoint_contactAngle hr has hq's
    let S := anglePoint x a '' Icc θ' φ'
    have hS : IsPreconnected S := isPreconnected_Icc.image _ (by
      unfold anglePoint
      fun_prop)
    have hSsub : S ⊆ sphere x r \ C := by
      rintro z ⟨t, ht, rfl⟩
      refine ⟨anglePoint_mem_sphere has, ?_⟩
      intro hb
      let b := anglePoint x a t
      have hti : t ∈ Ioo (-Real.pi) Real.pi :=
        ⟨hθ'.1.trans_le ht.1, ht.2.trans_lt hφ'.2⟩
      have hβ : contactAngle x a b = t := contactAngle_anglePoint hxa hti
      have hba : b ≠ a := by
        intro he
        rw [he, contactAngle, show (a - x) / (x - a) = -1 by
          rw [show a - x = -(x - a) by ring, neg_div, div_self (sub_ne_zero.mpr hxa)],
          Complex.arg_neg_one] at hβ
        exact hti.2.ne hβ.symm
      have hltθ : θ' < t := lt_of_le_of_ne ht.1 (fun he => hp'C (by
        change anglePoint x a t ∈ C at hb
        rwa [← he, hsθ] at hb))
      have hltφ : t < φ' := lt_of_le_of_ne ht.2 (fun he => hq'C (by
        change anglePoint x a t ∈ C at hb
        rwa [he, hsφ] at hb))
      have hbs := (hC hb).1
      have hbU := (hC hb).2
      obtain ⟨M, hM, heM⟩ := Complex.exists_continuousOn_eqOn_exp_comp hU ho
        (g := fun z : ℂ => z - b) (continuous_id.sub continuous_const).continuousOn (by
          rintro ⟨z, hz, he⟩
          apply hbU
          simpa only [sub_eq_zero.mp he] using hz)
      have hd := spokeLog_sub_eq_of_preconnected hT (hsub' ha) (hsub' hb)
        haU hbU hL hM heL heM hp'T hq'T
      have hi := congrArg Complex.im hd
      have hsegp := segment_subset_of_ball_subset hr hball hp's hp'U
      have hsegq := segment_subset_of_ball_subset hr hball hq's hq'U
      rw [Complex.sub_im, Complex.sub_im,
        spokeLog_im_on_circle has hq's hq'ne hsegq hL heL,
        spokeLog_im_on_circle hbs hq's (fun h => hq'C (h.symm ▸ hb)) hsegq hM heM,
        spokeLog_im_on_circle has hp's hp'ne hsegp hL heL,
        spokeLog_im_on_circle hbs hp's (fun h => hp'C (h.symm ▸ hb)) hsegp hM heM] at hi
      have hbefore := (contactAngle_sub hr has hbs hp's hba hp'ne).1 (by
        change θ' < contactAngle x a b
        rwa [hβ])
      have hafter := (contactAngle_sub hr has hbs hq's hba hq'ne).2 (by
        change contactAngle x a b < φ'
        rwa [hβ])
      linarith [Real.pi_pos]
    exact hS.subset_connectedComponentIn ⟨θ', left_mem_Icc.mpr hle, hsθ⟩ hSsub
      ⟨φ', right_mem_Icc.mpr hle, hsφ⟩
  rcases le_total θ φ with h | h
  · exact hordered hp hq hps hqs h
  · have hh := hordered hq hp hqs hps h
    rw [← connectedComponentIn_eq hh]
    exact mem_connectedComponentIn ⟨hqs, hqC⟩


/-- The contact-free support circle embeds into the slit polygon without
merging its connected components. -/
theorem JordanPolygon.supportCircle_component_iff_spokeComplement {P : Set Plane}
    (hp : JordanPolygon P) {x p q : Plane} (hx : x ∈ medialAxis P)
    (hpS : p ∈ sphere x (clearance P x) \ medialContacts P x)
    (hqS : q ∈ sphere x (clearance P x) \ medialContacts P x) :
    q ∈ connectedComponentIn (sphere x (clearance P x) \ medialContacts P x) p ↔
      q ∈ connectedComponentIn (P \ medialSpokes P x) p := by
  let r := clearance P x
  let C := medialContacts P x
  let S := sphere x r \ C
  let W := P \ medialSpokes P x
  have hproper : P ≠ univ := fun h =>
    hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
  have hr := clearance_pos hp.1 hproper hx.1
  have hSW : S ⊆ W := by
    intro z hz
    have hzP : z ∈ P := by
      change z ∈ sphere x (clearance P x) \ medialContacts P x at hz
      rw [← sphere_inter_eq_sdiff_medialContacts hp.1 hr] at hz
      exact hz.2
    refine ⟨hzP, ?_⟩
    intro h
    obtain ⟨a, ha, hseg⟩ := mem_iUnion₂.mp h
    rw [segment_eq_image_lineMap] at hseg
    obtain ⟨t, ht, rfl⟩ := hseg
    have hati : dist a x = r := mem_sphere.mp ha.2
    have hdist := mem_sphere.mp hz.1
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_comm x a, hati] at hdist
    have h1 : t = 1 := (mul_left_inj' hr.ne').mp (by simpa using hdist)
    exact hz.2 (by simpa [h1] using ha)
  change q ∈ connectedComponentIn S p ↔ q ∈ connectedComponentIn W p
  refine ⟨fun h => connectedComponentIn_mono p hSW h, ?_⟩
  intro h
  let T := connectedComponentIn W p
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hpW := hSW hpS
  have hpT : p ∈ T := mem_connectedComponentIn hpW
  have hqT : q ∈ T := h
  have hT : T ⊆ W := connectedComponentIn_subset W p
  have hs (a b : Plane) : e '' segment ℝ a b = segment ℝ (e a) (e b) :=
    image_segment ℝ e.toLinearEquiv.toAffineEquiv.toAffineMap a b
  have hC : e '' C ⊆ sphere (e x) r \ e '' P := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_sphere, e.isometry.dist_eq]
      exact mem_sphere.mp ha.2
    · rintro ⟨b, hb, he⟩
      exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) ha.1)
        (e.injective he ▸ hb)
  have hslit : e '' T ⊆ e '' P \ ⋃ a ∈ e '' C, segment ℝ (e x) a := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨z, (hT hz).1, rfl⟩, ?_⟩
    rintro hsp
    obtain ⟨_, ⟨a, ha, rfl⟩, hza⟩ := mem_iUnion₂.mp hsp
    rw [← hs] at hza
    obtain ⟨w, hw, he⟩ := hza
    exact (hT hz).2 (mem_iUnion₂.mpr ⟨a, ha, e.injective he ▸ hw⟩)
  have hgap := circleGap_mem_connectedComponentIn_of_preconnected
    ((e.toHomeomorph.isSimplyConnected_image (s := P)).mpr (simplyConnected_of_registered hp.2.2.1))
    (e.toHomeomorph.isOpenMap P hp.1) hr
    (by rw [← e.image_ball]; exact image_mono (ball_clearance_subset P x))
    hC ((medialContacts_nonempty hproper hx.1).image e)
    (isPreconnected_connectedComponentIn.image e e.continuous.continuousOn) hslit
    (mem_image_of_mem e hpT) (mem_image_of_mem e hqT)
    (by rw [mem_sphere, e.isometry.dist_eq]; exact mem_sphere.mp hpS.1)
    (by rw [mem_sphere, e.isometry.dist_eq]; exact mem_sphere.mp hqS.1)
  let K := connectedComponentIn (sphere (e x) r \ e '' C) (e p)
  have hKS : e.symm '' K ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    have hzs := connectedComponentIn_subset _ _ hz
    refine ⟨?_, ?_⟩
    · rw [mem_sphere, ← e.isometry.dist_eq, e.apply_symm_apply]
      exact mem_sphere.mp hzs.1
    · intro hzC
      exact hzs.2 ⟨e.symm z, hzC, e.apply_symm_apply z⟩
  have hpK : e p ∈ K := mem_connectedComponentIn
    ⟨by rw [mem_sphere, e.isometry.dist_eq]; exact mem_sphere.mp hpS.1,
      fun ⟨a, ha, he⟩ => hpS.2 (e.injective he ▸ ha)⟩
  have hcomp : IsPreconnected (e.symm '' K) :=
    isPreconnected_connectedComponentIn.image e.symm e.symm.continuous.continuousOn
  exact hcomp.subset_connectedComponentIn ⟨e p, hpK, e.symm_apply_apply p⟩ hKS
    ⟨e q, hgap, e.symm_apply_apply q⟩


/-- An overlapping disk and a representative of its near arc lie in the
same component of the domain cut along the contact segments. -/
theorem JordanPolygon.overlapNearArc_realized_in_spokeComponent {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : overlappingMedialCenters P x) :
    let S := sphere x (clearance P x) \ medialContacts P x
    let W := P \ medialSpokes P x
    ∃ z ∈ S, overlapNearArc hp.1 hproper hx y = connectedComponentIn S z ∧
      z ∈ connectedComponentIn W y.val := by
  let S := sphere x (clearance P x) \ medialContacts P x
  let W := P \ medialSpokes P x
  let M := medialAxis P \ {x}
  have hMW : M ⊆ W := by
    intro y hy
    refine ⟨hy.1.1, fun h => hy.2 ?_⟩
    exact (medialAxis_ball_maximal hp.1 hproper hy.1
      (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x)).1.symm
  have hM (z : overlappingMedialCenters P x) : z.val ∈ M :=
    ⟨z.property.1, z.property.2.1.symm⟩
  obtain ⟨_, f, _, _, hf⟩ := hp.exists_nearArc_projection hx
  obtain ⟨g, _, hg⟩ := hp.exists_continuous_medialProjection
  have hr := clearance_pos hp.1 hproper hx.1
  obtain ⟨⟨p, hpS, he⟩, z, hzy, hzb⟩ := overlapNearArc_spec hp.1 hproper hx y
  have hzS : z ∈ S := connectedComponentIn_subset _ _ (he ▸ hzy)
  have hze := he.trans (connectedComponentIn_eq (he ▸ hzy))
  have hzP : z ∈ P := by
    change z ∈ sphere x (clearance P x) \ medialContacts P x at hzS
    rw [← sphere_inter_eq_sdiff_medialContacts hp.1 hr] at hzS
    exact hzS.2
  let pz : P := ⟨z, hzP⟩
  have hzb' : z ∈ ball (g pz).val (clearance P (g pz).val) :=
    hg pz (mem_ball_self (clearance_pos hp.1 hproper hzP))
  have hzx : dist x z = clearance P x := (dist_comm _ _).trans (mem_sphere.mp hzS.1)
  have hgx : x ≠ (g pz).val := by
    intro heq
    rw [← heq, mem_ball, dist_comm, hzx] at hzb'
    exact (lt_irrefl _) hzb'
  have hgd : dist x (g pz).val < clearance P x + clearance P (g pz).val :=
    (dist_triangle x z (g pz).val).trans_lt
      (by rw [hzx]; exact add_lt_add_right (mem_ball.mp hzb') _)
  let gz : overlappingMedialCenters P x := ⟨(g pz).val, (g pz).property, hgx, hgd⟩
  have hj : Joined y gz := (hf y ⟨z, hzS⟩ hzb).trans (hf gz ⟨z, hzS⟩ hzb').symm
  let γ : Path y gz := hj.somePath
  let A := range (fun t => (γ t).val)
  have hA : IsPreconnected A := isPreconnected_range (continuous_subtype_val.comp γ.continuous)
  have hAW : A ⊆ W := by
    rintro _ ⟨t, rfl⟩
    exact hMW (hM (γ t))
  have hyA : y.val ∈ A := ⟨0, congrArg Subtype.val γ.source⟩
  have hgA : (g pz).val ∈ A := ⟨1, congrArg Subtype.val γ.target⟩
  have hzsp : z ∉ medialSpokes P x := by
    intro hsp
    have hzx' := ball_clearance_subset_of_mem_medialSpokes hp.1 hsp
      (mem_ball_self (clearance_pos hp.1 hproper hzP))
    exact (mem_ball.mp hzx').not_ge (mem_sphere.mp hzS.1).ge
  let B := segment ℝ (g pz).val z
  have hBW : B ⊆ W := hp.segment_medialProjection_subset_spokeComplement hx hg pz hzsp
  have hAB : IsPreconnected (A ∪ B) := hA.union (g pz).val hgA
    (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
  exact ⟨z, hzS, hze, hAB.subset_connectedComponentIn (Or.inl hyA)
    (union_subset hAW hBW) (Or.inr (right_mem_segment ℝ _ _))⟩

/-- The near arcs of overlapping disks distinguish their components even
in the full punctured medial axis. -/
theorem JordanPolygon.overlapNearArc_eq_iff_puncturedMedialComponent {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y₁ y₂ : overlappingMedialCenters P x) :
    overlapNearArc hp.1 hproper hx y₁ = overlapNearArc hp.1 hproper hx y₂ ↔
      y₂.val ∈ connectedComponentIn (medialAxis P \ {x}) y₁.val := by
  let S := sphere x (clearance P x) \ medialContacts P x
  let W := P \ medialSpokes P x
  let M := medialAxis P \ {x}
  have hMW : M ⊆ W := by
    intro y hy
    refine ⟨hy.1.1, fun h => hy.2 ?_⟩
    exact (medialAxis_ball_maximal hp.1 hproper hy.1
      (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x)).1.symm
  have hM (y : overlappingMedialCenters P x) : y.val ∈ M :=
    ⟨y.property.1, y.property.2.1.symm⟩
  constructor
  · intro hn
    obtain ⟨_, hcomp⟩ := hp.overlapNearArc_eq_iff_connectedComponent hx
    have he := (hcomp y₁ y₂).mp hn
    have hs : Subtype.val '' (univ : Set (overlappingMedialCenters P x)) ⊆ M := by
      rintro _ ⟨y, _, rfl⟩
      exact hM y
    refine (isPreconnected_connectedComponent.image Subtype.val
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨y₁, mem_connectedComponent, rfl⟩ ?_ ⟨y₂, he ▸ mem_connectedComponent, rfl⟩
    exact (image_mono (subset_univ _)).trans hs
  · intro h
    obtain ⟨p, hpS, he₁, hpW⟩ := hp.overlapNearArc_realized_in_spokeComponent hx hproper y₁
    obtain ⟨q, hqS, he₂, hqW⟩ := hp.overlapNearArc_realized_in_spokeComponent hx hproper y₂
    have hW := connectedComponentIn_mono y₁.val hMW h
    have hqp : q ∈ connectedComponentIn W p := by
      rw [← connectedComponentIn_eq hpW, connectedComponentIn_eq hW]
      exact hqW
    have hS := (hp.supportCircle_component_iff_spokeComplement hx hpS hqS).mpr hqp
    exact he₁.trans ((connectedComponentIn_eq hS).trans he₂.symm)


/-- A path starting at the support center and then remaining in the
punctured medial axis determines a unique near arc at its starting center,
even when the endpoint's disk does not overlap the support disk. -/
theorem JordanPolygon.existsUnique_nearArc_of_puncturedMedialPath {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    {f : ℝ → Plane} (hf : Continuous f) (hzero : f 0 = x)
    (hpath : MapsTo f (Ioc 0 1) (medialAxis P \ {x})) :
    ∃! C : Set Plane, ∃ y : overlappingMedialCenters P x,
      y.val ∈ connectedComponentIn (medialAxis P \ {x}) (f 1) ∧
      overlapNearArc hp.1 hproper hx y = C := by
  let r := clearance P x
  have hr := clearance_pos hp.1 hproper hx.1
  have ho : IsOpen {t : ℝ | dist x (f t) < r + clearance P (f t)} :=
    isOpen_lt (continuous_const.dist hf)
      (continuous_const.add ((continuous_infDist_pt Pᶜ).comp hf))
  have hzero' : (0 : ℝ) ∈ {t : ℝ | dist x (f t) < r + clearance P (f t)} := by
    change dist x (f 0) < r + clearance P (f 0)
    rw [hzero, dist_self]
    exact add_pos hr hr
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hzero')
  let t := min δ 1 / 2
  have htpos : 0 < t := half_pos (lt_min hδ zero_lt_one)
  have htδ : t < δ := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
  have ht1 : t ≤ 1 := (half_lt_self (lt_min hδ zero_lt_one)).le.trans (min_le_right _ _)
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨htpos, ht1⟩
  have htball : t ∈ ball (0 : ℝ) δ := by
    simpa [Real.dist_eq, abs_of_pos htpos] using htδ
  let y : overlappingMedialCenters P x :=
    ⟨f t, (hpath ht).1, (fun h => (hpath ht).2 h.symm), hd htball⟩
  have hy : y.val ∈ connectedComponentIn (medialAxis P \ {x}) (f 1) :=
    (isPreconnected_Ioc.image f hf.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f ⟨zero_lt_one, le_rfl⟩)
      (by rintro _ ⟨s, hs, rfl⟩; exact hpath hs) (mem_image_of_mem f ht)
  refine ⟨overlapNearArc hp.1 hproper hx y, ⟨y, hy, rfl⟩, ?_⟩
  rintro C ⟨z, hz, rfl⟩
  apply (hp.overlapNearArc_eq_iff_puncturedMedialComponent hx hproper z y).mpr
  rw [← connectedComponentIn_eq hz]
  exact hy


/-- The component through an interior point of a support circle is
relatively open on that circle. -/
theorem isOpen_preimage_circleGap_component {U : Set ℂ} (ho : IsOpen U)
    {x a p : ℂ} {r : ℝ} (hr : 0 < r) (ha : a ∈ sphere x r) (haU : a ∉ U) :
    IsOpen ((Subtype.val : sphere x r → ℂ) ⁻¹' connectedComponentIn (sphere x r ∩ U) p) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hqU := (connectedComponentIn_subset _ _ hq).2
  have hqa : q.val ≠ a := fun h => haU (h ▸ hqU)
  have hxa : x - a ≠ 0 := by
    intro h
    have hd := mem_sphere.mp ha
    rw [dist_comm a x, dist_eq_norm, h, norm_zero] at hd
    exact hr.ne' hd.symm
  have hqx : q.val - x ≠ 0 := by
    intro h
    have hd := mem_sphere.mp q.property
    rw [dist_eq_norm, h, norm_zero] at hd
    exact hr.ne' hd.symm
  let θ := contactAngle x a q.val
  have hθ := contactAngle_mem_Ioo hr ha q.property hqa
  have hθq : anglePoint x a θ = q.val := anglePoint_contactAngle hr ha q.property
  have hc : Continuous (anglePoint x a) := by unfold anglePoint; fun_prop
  have hV : IsOpen (anglePoint x a ⁻¹' U) := ho.preimage hc
  have hθV : θ ∈ anglePoint x a ⁻¹' U := by
    change anglePoint x a θ ∈ U
    rwa [hθq]
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hθV)
  let B := anglePoint x a '' ball θ ε
  have hB : IsPreconnected B :=
    (convex_ball _ _).isPreconnected.image _ hc.continuousOn
  have hBS : B ⊆ sphere x r ∩ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨anglePoint_mem_sphere ha, hsub ht⟩
  have hqB : q.val ∈ B := ⟨θ, mem_ball_self hε, hθq⟩
  have hca : ContinuousAt (contactAngle x a) q.val := by
    unfold contactAngle
    apply (Complex.continuousAt_arg _).comp
      (((continuous_id.sub continuous_const).div_const _).continuousAt)
    exact Complex.mem_slitPlane_iff_arg.mpr ⟨hθ.2.ne, div_ne_zero hqx hxa⟩
  have hnear : ∀ᶠ w : sphere x r in 𝓝 q, contactAngle x a w.val ∈ ball θ ε :=
    (hca.comp continuousAt_subtype_val) (isOpen_ball.mem_nhds (mem_ball_self hε))
  filter_upwards [hnear] with w hw
  change w.val ∈ connectedComponentIn (sphere x r ∩ U) p
  rw [connectedComponentIn_eq hq]
  exact hB.subset_connectedComponentIn hqB hBS
    ⟨contactAngle x a w.val, hw, anglePoint_contactAngle hr ha w.property⟩

/-- The complement of a contact-free support-circle component is compact;
this is the domain over which the far-arc angle is maximized. -/
theorem JordanPolygon.isCompact_supportCircle_sdiff_component {P : Set Plane}
    (hp : JordanPolygon P) {x p : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hpS : p ∈ sphere x (clearance P x) \ medialContacts P x) :
    IsCompact (sphere x (clearance P x) \
      connectedComponentIn (sphere x (clearance P x) \ medialContacts P x) p) := by
  let r := clearance P x
  let e := Complex.orthonormalBasisOneI.repr.symm
  let S := sphere x r ∩ P
  let T := sphere (e x) r ∩ e '' P
  have hr := clearance_pos hp.1 hproper hx.1
  have hS : sphere x r \ medialContacts P x = S := (sphere_inter_eq_sdiff_medialContacts hp.1 hr).symm
  have hST : e '' S = T := by
    change e '' (sphere x r ∩ P) = T
    rw [image_inter e.injective, e.image_sphere]
  have he₁ : e '' connectedComponentIn S p ⊆ connectedComponentIn T (e p) := by
    rw [← hST]
    exact e.continuous.continuousOn.image_connectedComponentIn_subset (hS ▸ hpS)
  have he₂ : e.symm '' connectedComponentIn T (e p) ⊆ connectedComponentIn S p := by
    have hTS : e.symm '' T = S := by rw [← hST, ← image_comp]; simp
    have hep : e p ∈ T := hST ▸ mem_image_of_mem e (hS ▸ hpS)
    simpa only [hTS, e.symm_apply_apply] using
      e.symm.continuous.continuousOn.image_connectedComponentIn_subset hep
  obtain ⟨a, ha⟩ := medialContacts_nonempty hproper hx.1
  have haU : e a ∉ e '' P := by
    rintro ⟨b, hb, he⟩
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) ha.1 (e.injective he ▸ hb)
  have hopen := isOpen_preimage_circleGap_component (p := e p)
    (e.toHomeomorph.isOpenMap P hp.1) hr
    (by rw [mem_sphere, e.isometry.dist_eq]; exact mem_sphere.mp ha.2) haU
  let E (z : sphere x r) : sphere (e x) r :=
    ⟨e z.val, by rw [mem_sphere, e.isometry.dist_eq]; exact mem_sphere.mp z.property⟩
  have hE : Continuous E := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hopen' : IsOpen ((Subtype.val : sphere x r → Plane) ⁻¹' connectedComponentIn S p) := by
    convert hopen.preimage hE using 1
    ext z
    change z.val ∈ connectedComponentIn S p ↔ e z.val ∈ connectedComponentIn T (e p)
    exact ⟨fun h => he₁ (mem_image_of_mem e h),
      fun h => he₂ ⟨e z.val, h, e.symm_apply_apply _⟩⟩
  have := isCompact_iff_compactSpace.mp (isCompact_sphere x r)
  have hcompact := hopen'.isClosed_compl.isCompact.image
    (continuous_subtype_val : Continuous (Subtype.val : sphere x r → Plane))
  convert hcompact using 1
  rw [hS]
  ext z
  exact ⟨fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact ⟨w.property, hw⟩⟩


private theorem contactAngle_continuousOn_circle_sdiff {x a : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : a ∈ sphere x r) :
    ContinuousOn (contactAngle x a) (sphere x r \ {a}) := by
  have hne (z : ℂ) (hz : z ∈ sphere x r) : z - x ≠ 0 := by
    intro h
    have hd := mem_sphere.mp hz
    rw [dist_eq_norm, h, norm_zero] at hd
    exact hr.ne' hd.symm
  intro z hz
  apply ContinuousAt.continuousWithinAt
  unfold contactAngle
  apply (Complex.continuousAt_arg _).comp
    (((continuous_id.sub continuous_const).div_const _).continuousAt)
  exact Complex.mem_slitPlane_iff_arg.mpr
    ⟨(contactAngle_mem_Ioo hr ha hz.1 hz.2).2.ne,
      div_ne_zero (hne z hz.1) (sub_ne_zero.mpr (sub_ne_zero.mp (hne a ha)).symm)⟩

private theorem anglePoint_pi (x a : ℂ) : anglePoint x a Real.pi = a := by
  rw [anglePoint, Complex.exp_pi_mul_I]
  ring

private theorem anglePoint_neg_pi (x a : ℂ) : anglePoint x a (-Real.pi) = a := by
  rw [anglePoint, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
    inv_neg, inv_one]
  ring

private theorem anglePoint_ne_anchor {x a : ℂ} (hxa : x ≠ a) {t : ℝ}
    (ht : t ∈ Ioo (-Real.pi) Real.pi) : anglePoint x a t ≠ a := by
  intro h
  have he := contactAngle_anglePoint hxa ht
  rw [h, contactAngle, show (a - x) / (x - a) = -1 by
    rw [show a - x = -(x - a) by ring, neg_div, div_self (sub_ne_zero.mpr hxa)],
    Complex.arg_neg_one] at he
  exact ht.2.ne he.symm

private theorem circleGap_eq_anglePoint_image {C : Set ℂ} {x a b p : ℂ} {r : ℝ}
    (hr : 0 < r) (hC : C ⊆ sphere x r) (hfin : C.Finite)
    (ha : a ∈ C) (hb : b ∈ C) (hba : b ≠ a)
    (hp : p ∈ sphere x r \ C) :
    ∃ l u : ℝ, -Real.pi ≤ l ∧ l < u ∧ u ≤ Real.pi ∧ u - l < 2 * Real.pi ∧
      anglePoint x a l ∈ C ∧ anglePoint x a u ∈ C ∧
      connectedComponentIn (sphere x r \ C) p = anglePoint x a '' Ioo l u := by
  let θ := contactAngle x a p
  let D := contactAngle x a '' (C \ {a}) ∪ ({-Real.pi, Real.pi} : Set ℝ)
  have hθ := contactAngle_mem_Ioo hr (hC ha) hp.1 (fun h => hp.2 (h.symm ▸ ha))
  have hθD : θ ∉ D := by
    rintro (⟨z, hz, he⟩ | ht)
    · have hpz := anglePoint_contactAngle hr (hC ha) (hC hz.1)
      change contactAngle x a z = θ at he
      rw [he] at hpz
      have he' : p = z := (anglePoint_contactAngle hr (hC ha) hp.1).symm.trans hpz
      exact hp.2 (he'.symm ▸ hz.1)
    · rcases (show θ = -Real.pi ∨ θ = Real.pi from by simpa using ht) with h | h
      · exact hθ.1.ne h.symm
      · exact hθ.2.ne h
  have hD : D.Finite := ((hfin.subset sdiff_subset).image _).union (by simp)
  have hleft : -Real.pi ∈ D := Or.inr (by simp)
  have hright : Real.pi ∈ D := Or.inr (by simp)
  obtain ⟨l, hl⟩ := (hD.inter_of_left (Iic θ)).isCompact.exists_isGreatest
    ⟨-Real.pi, hleft, hθ.1.le⟩
  obtain ⟨u, hu⟩ := (hD.inter_of_left (Ici θ)).isCompact.exists_isLeast
    ⟨Real.pi, hright, hθ.2.le⟩
  have hlθ : l < θ := lt_of_le_of_ne hl.1.2 (fun h => hθD (h ▸ hl.1.1))
  have hθu : θ < u := lt_of_le_of_ne hu.1.2 (fun h => hθD (h.symm ▸ hu.1.1))
  have hlπ : -Real.pi ≤ l := hl.2 ⟨hleft, hθ.1.le⟩
  have huπ : u ≤ Real.pi := hu.2 ⟨hright, hθ.2.le⟩
  have hgap : Disjoint (Ioo l u) D := by
    rw [disjoint_left]
    intro t ht htD
    rcases le_total t θ with htθ | hθt
    · exact ht.1.not_ge (hl.2 ⟨htD, htθ⟩)
    · exact ht.2.not_ge (hu.2 ⟨htD, hθt⟩)
  have hwidth : u - l < 2 * Real.pi := by
    by_contra! hn
    have hle : l = -Real.pi := by linarith
    have hue : u = Real.pi := by linarith
    have hb' : contactAngle x a b ∈ Ioo l u := by
      rw [hle, hue]
      exact contactAngle_mem_Ioo hr (hC ha) (hC hb) hba
    exact disjoint_left.mp hgap hb' (Or.inl ⟨b, ⟨hb, hba⟩, rfl⟩)
  have hD_C : ∀ t ∈ D, anglePoint x a t ∈ C := by
    rintro t (⟨z, hz, rfl⟩ | ht)
    · rw [anglePoint_contactAngle hr (hC ha) (hC hz.1)]
      exact hz.1
    · rcases (show t = -Real.pi ∨ t = Real.pi from by simpa using ht) with rfl | rfl
      · rwa [anglePoint_neg_pi]
      · rwa [anglePoint_pi]
  refine ⟨l, u, hlπ, hlθ.trans hθu, huπ, hwidth, hD_C l hl.1.1, hD_C u hu.1.1, ?_⟩
  let K := connectedComponentIn (sphere x r \ C) p
  have hpK : p ∈ K := mem_connectedComponentIn hp
  have hKC : K ⊆ sphere x r \ C := connectedComponentIn_subset _ _
  have hKang : IsPreconnected (contactAngle x a '' K) :=
    isPreconnected_connectedComponentIn.image _
      ((contactAngle_continuousOn_circle_sdiff hr (hC ha)).mono
        (fun z hz => ⟨(hKC hz).1, fun h => (hKC hz).2 (h ▸ ha)⟩))
  have hKdis : Disjoint (contactAngle x a '' K) D := by
    rw [disjoint_left]
    rintro t ⟨z, hz, rfl⟩ ht
    have hc := hD_C _ ht
    rw [anglePoint_contactAngle hr (hC ha) (hKC hz).1] at hc
    exact (hKC hz).2 hc
  apply subset_antisymm
  · intro z hz
    have hz' : contactAngle x a z ∈ contactAngle x a '' K := mem_image_of_mem _ hz
    have hp' : θ ∈ contactAngle x a '' K := mem_image_of_mem _ hpK
    have hzθ : contactAngle x a z ∈ Ioo l u := by
      constructor
      · by_contra! h
        exact disjoint_left.mp hKdis (hKang.Icc_subset hz' hp' ⟨h, hlθ.le⟩) hl.1.1
      · by_contra! h
        exact disjoint_left.mp hKdis (hKang.Icc_subset hp' hz' ⟨hθu.le, h⟩) hu.1.1
    exact ⟨_, hzθ, anglePoint_contactAngle hr (hC ha) (hKC hz).1⟩
  · have hc : Continuous (anglePoint x a) := by unfold anglePoint; fun_prop
    apply (isPreconnected_Ioo.image _ hc.continuousOn).subset_connectedComponentIn
      ⟨θ, ⟨hlθ, hθu⟩, anglePoint_contactAngle hr (hC ha) hp.1⟩
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨anglePoint_mem_sphere (hC ha), fun hz => ?_⟩
    have hxa : x ≠ a := by
      intro he
      have hd := mem_sphere.mp (hC ha)
      rw [he, dist_self] at hd
      exact hr.ne' hd.symm
    have htπ : t ∈ Ioo (-Real.pi) Real.pi := ⟨hlπ.trans_lt ht.1, ht.2.trans_le huπ⟩
    exact disjoint_left.mp hgap ht
      (Or.inl ⟨_, ⟨hz, anglePoint_ne_anchor hxa htπ⟩, contactAngle_anglePoint hxa htπ⟩)


/-- Rotate the support circle about its center, starting at m. -/
def supportCircleRotation (x m : ℂ) (t : ℝ) : ℂ := anglePoint x (x - (m - x)) t

theorem supportCircleRotation_apply (x m : ℂ) (t : ℝ) :
    supportCircleRotation x m t = x + (m - x) * Complex.exp ((t : ℂ) * Complex.I) := by
  rw [supportCircleRotation, anglePoint, sub_sub_cancel]

/-- A gap between finitely many contacts has a symmetric angular
parametrization of width strictly less than a full turn. Its endpoints
are contacts and its closed arc avoids the midpoint's antipodal point. -/
theorem circleGap_exists_centered_rotation {C : Set ℂ} {x p : ℂ} {r : ℝ}
    (hr : 0 < r) (hC : C ⊆ sphere x r) (hfin : C.Finite)
    (htwo : ∃ a ∈ C, ∃ b ∈ C, b ≠ a) (hp : p ∈ sphere x r \ C) :
    ∃ m ∈ sphere x r, ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation x m
      connectedComponentIn (sphere x r \ C) p = f '' Ioo (-δ) δ ∧
      f (-δ) ∈ C ∧ f δ ∈ C ∧ f (-δ) ≠ f δ ∧ x - (m - x) ∉ f '' Icc (-δ) δ := by
  obtain ⟨a, ha, b, hb, hba⟩ := htwo
  obtain ⟨l, u, _, hlu, _, hwidth, hl, hu, he⟩ :=
    circleGap_eq_anglePoint_image hr hC hfin ha hb hba hp
  let s := (l + u) / 2
  let δ := (u - l) / 2
  let m := anglePoint x a s
  let f := supportCircleRotation x m
  have hm : m ∈ sphere x r := anglePoint_mem_sphere (hC ha)
  have hx : x ≠ m := by
    intro h
    have hd := mem_sphere.mp hm
    rw [← h, dist_self] at hd
    exact hr.ne' hd.symm
  have hδ : δ ∈ Ioo 0 Real.pi := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hf (t : ℝ) : f t = anglePoint x a (s + t) := by
    change supportCircleRotation x m t = _
    rw [supportCircleRotation_apply]
    simp only [m, anglePoint, add_sub_cancel_left, Complex.ofReal_add, add_mul,
      Complex.exp_add, mul_assoc]
  have hfl : f (-δ) = anglePoint x a l := by rw [hf, show s + -δ = l by dsimp [s, δ]; ring]
  have hfu : f δ = anglePoint x a u := by rw [hf, show s + δ = u by dsimp [s, δ]; ring]
  have hinj : InjOn f (Ioo (-Real.pi) Real.pi) := by
    intro t ht v hv heq
    have hxm : x ≠ x - (m - x) := by
      intro h
      apply hx
      linear_combination -h
    have he₁ := contactAngle_anglePoint hxm ht
    have he₂ := contactAngle_anglePoint hxm hv
    change anglePoint x (x - (m - x)) t = anglePoint x (x - (m - x)) v at heq
    exact he₁.symm.trans ((congrArg (contactAngle x (x - (m - x))) heq).trans he₂)
  have hneg : -δ ∈ Ioo (-Real.pi) Real.pi := ⟨neg_lt_neg hδ.2, (neg_neg_of_pos hδ.1).trans Real.pi_pos⟩
  have hpos : δ ∈ Ioo (-Real.pi) Real.pi := ⟨(neg_lt_zero.mpr Real.pi_pos).trans hδ.1, hδ.2⟩
  have hlC : f (-δ) ∈ C := by rwa [hfl]
  have huC : f δ ∈ C := by rwa [hfu]
  refine ⟨m, hm, δ, hδ, ?_, hlC, huC, ?_, ?_⟩
  · rw [he]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t - s, ⟨by dsimp [s, δ]; linarith [ht.1], by dsimp [s, δ]; linarith [ht.2]⟩,
        by change f (t - s) = _; rw [hf, show s + (t - s) = t by ring]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨s + t, ⟨by dsimp [s] at *; dsimp [δ] at ht; linarith [ht.1],
        by dsimp [s] at *; dsimp [δ] at ht; linarith [ht.2]⟩, (hf t).symm⟩
  · exact fun h => ((neg_neg_of_pos hδ.1).trans hδ.1).ne (hinj hneg hpos h)
  · rintro ⟨t, ht, hpole⟩
    apply anglePoint_ne_anchor (t := t) (x := x) (a := x - (m - x)) _ _ hpole
    · intro h
      apply hx
      linear_combination -h
    · exact ⟨hneg.1.trans_le ht.1, ht.2.trans_lt hpos.2⟩


/-- Removing finitely many points leaves a dense subset of a circle of
positive radius. -/
theorem sphere_subset_closure_sdiff_finite {x : ℂ} {r : ℝ} {C : Set ℂ}
    (hr : 0 < r) (hC : C.Finite) : sphere x r ⊆ closure (sphere x r \ C) := by
  intro q hq
  let a := x - (q - x)
  let f := anglePoint x a
  have ha : a ∈ sphere x r := by
    change dist (x - (q - x)) x = r
    rw [dist_eq_norm, show x - (q - x) - x = -(q - x) by ring, norm_neg, ← dist_eq_norm]
    exact mem_sphere.mp hq
  have hxa : x ≠ a := by
    intro h
    have hd := mem_sphere.mp ha
    rw [← h, dist_self] at hd
    exact hr.ne' hd.symm
  have hf : Continuous f := by unfold f anglePoint; fun_prop
  have hf₀ : f 0 = q := by
    simp [f, anglePoint, a]
  rw [Metric.mem_closure_iff]
  intro ε hε
  let V := f ⁻¹' ball q ε
  have hV : IsOpen V := isOpen_ball.preimage hf
  have hzero : 0 ∈ V := by change f 0 ∈ ball q ε; rw [hf₀]; exact mem_ball_self hε
  obtain ⟨η, hη, hVη⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzero)
  let J := Ioo 0 (min η Real.pi)
  have hJπ : J ⊆ Ioo (-Real.pi) Real.pi :=
    fun _ h => ⟨(neg_lt_zero.mpr Real.pi_pos).trans h.1, h.2.trans_le (min_le_right _ _)⟩
  have hinj : InjOn f J := by
    intro t ht u hu h
    have h₁ := contactAngle_anglePoint hxa (hJπ ht)
    have h₂ := contactAngle_anglePoint hxa (hJπ hu)
    exact h₁.symm.trans ((congrArg (contactAngle x a) h).trans h₂)
  have hbad : (J ∩ f ⁻¹' C).Finite :=
    (hC.subset (by rintro _ ⟨t, ht, rfl⟩; exact ht.2)).of_finite_image (hinj.mono inter_subset_left)
  have hinf : J.Infinite := Ioo_infinite (lt_min hη Real.pi_pos)
  obtain ⟨t, ht, htbad⟩ := (hinf.sdiff hbad).nonempty
  have htV : t ∈ V := hVη (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_left _ _))
  refine ⟨f t, ⟨anglePoint_mem_sphere ha, fun h => htbad ⟨ht, h⟩⟩, ?_⟩
  rw [dist_comm]
  exact mem_ball.mp htV


/-- Relative to the slit through the first contact, the two contacts
divide the circle into two intervals. The complement of either open
gap is the opposite closed interval. -/
theorem circleFarArc_eq_anglePoint_image_of_two_contacts {x a b p : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (hba : b ≠ a)
    (hp : p ∈ sphere x r \ ({a, b} : Set ℂ)) :
    let β := contactAngle x a b
    let θ := contactAngle x a p
    let f := anglePoint x a
    let F := sphere x r \ connectedComponentIn (sphere x r \ ({a, b} : Set ℂ)) p
    (θ < β → F = f '' Icc β Real.pi) ∧ (β < θ → F = f '' Icc (-Real.pi) β) := by
  let C : Set ℂ := {a, b}
  let S := sphere x r \ C
  let K := connectedComponentIn S p
  let β := contactAngle x a b
  let θ := contactAngle x a p
  let f := anglePoint x a
  have hβ : β ∈ Ioo (-Real.pi) Real.pi := contactAngle_mem_Ioo hr ha hb hba
  have hpa : p ≠ a := fun h => hp.2 (by simp [h])
  have hθ : θ ∈ Ioo (-Real.pi) Real.pi := contactAngle_mem_Ioo hr ha hp.1 hpa
  have hfb : f β = b := anglePoint_contactAngle hr ha hb
  have hfp : f θ = p := anglePoint_contactAngle hr ha hp.1
  have hxa : x ≠ a := by
    intro h
    have hd := mem_sphere.mp ha
    rw [h, dist_self] at hd
    exact hr.ne' hd.symm
  have hK : K ⊆ S := connectedComponentIn_subset _ _
  have hpc : θ ∈ contactAngle x a '' K := mem_image_of_mem _ (mem_connectedComponentIn hp)
  have hA : IsPreconnected (contactAngle x a '' K) :=
    isPreconnected_connectedComponentIn.image _
      ((contactAngle_continuousOn_circle_sdiff hr ha).mono (fun z hz =>
        ⟨(hK hz).1, fun h => (hK hz).2 (show z ∈ ({a, b} : Set ℂ) from
          Or.inl (mem_singleton_iff.mp h))⟩))
  have hβK : β ∉ contactAngle x a '' K := by
    rintro ⟨z, hz, h⟩
    have he := anglePoint_contactAngle hr ha (hK hz).1
    rw [h] at he
    exact (hK hz).2 (by rw [← he]; change f β ∈ C; rw [hfb]; simp [C])
  have hpre (J : Set ℝ) (hJ : J ⊆ Ioo (-Real.pi) Real.pi)
      (hnot : β ∉ J) : f '' J ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨anglePoint_mem_sphere ha, ?_⟩
    intro hm
    rcases (show f t = a ∨ f t = b by simpa [C] using hm) with he | he
    · exact anglePoint_ne_anchor hxa (hJ ht) he
    · have hh := contactAngle_anglePoint hxa (hJ ht)
      change contactAngle x a (f t) = t at hh
      rw [he] at hh
      exact hnot (by change contactAngle x a b ∈ J; rwa [hh])
  have hc : Continuous f := by unfold f anglePoint; fun_prop
  change (θ < β → sphere x r \ K = f '' Icc β Real.pi) ∧
    (β < θ → sphere x r \ K = f '' Icc (-Real.pi) β)
  constructor
  · intro hθβ
    have hKsign {z : ℂ} (hz : z ∈ K) : contactAngle x a z < β := by
      by_contra! h
      exact hβK (hA.Icc_subset hpc (mem_image_of_mem _ hz) ⟨hθβ.le, h⟩)
    have hnear : f '' Ioo (-Real.pi) β ⊆ K :=
      (isPreconnected_Ioo.image f hc.continuousOn).subset_connectedComponentIn
        ⟨θ, ⟨hθ.1, hθβ⟩, hfp⟩
        (hpre _ (fun _ ht => ⟨ht.1, ht.2.trans hβ.2⟩) (fun h => lt_irrefl β h.2))
    apply subset_antisymm
    · intro z hz
      by_cases hza : z = a
      · exact ⟨Real.pi, ⟨hβ.2.le, le_rfl⟩, (anglePoint_pi x a).trans hza.symm⟩
      · have hza' := contactAngle_mem_Ioo hr ha hz.1 hza
        have he := anglePoint_contactAngle hr ha hz.1
        have hge : β ≤ contactAngle x a z := le_of_not_gt fun h =>
          hz.2 (hnear ⟨_, ⟨hza'.1, h⟩, he⟩)
        exact ⟨_, ⟨hge, hza'.2.le⟩, he⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨anglePoint_mem_sphere ha, fun hk => ?_⟩
      rcases lt_or_eq_of_le ht.2 with h | rfl
      · have hs : t ∈ Ioo (-Real.pi) Real.pi := ⟨hβ.1.trans_le ht.1, h⟩
        exact (hKsign hk).not_ge ((contactAngle_anglePoint hxa hs).symm ▸ ht.1)
      · have hz := hK hk
        exact hz.2 (by change anglePoint x a Real.pi ∈ C; rw [anglePoint_pi]; simp [C])
  · intro hβθ
    have hKsign {z : ℂ} (hz : z ∈ K) : β < contactAngle x a z := by
      by_contra! h
      exact hβK (hA.Icc_subset (mem_image_of_mem _ hz) hpc ⟨h, hβθ.le⟩)
    have hnear : f '' Ioo β Real.pi ⊆ K :=
      (isPreconnected_Ioo.image f hc.continuousOn).subset_connectedComponentIn
        ⟨θ, ⟨hβθ, hθ.2⟩, hfp⟩
        (hpre _ (fun _ ht => ⟨hβ.1.trans ht.1, ht.2⟩) (fun h => lt_irrefl β h.1))
    apply subset_antisymm
    · intro z hz
      by_cases hza : z = a
      · exact ⟨-Real.pi, ⟨le_rfl, hβ.1.le⟩, (anglePoint_neg_pi x a).trans hza.symm⟩
      · have hza' := contactAngle_mem_Ioo hr ha hz.1 hza
        have he := anglePoint_contactAngle hr ha hz.1
        have hle : contactAngle x a z ≤ β := le_of_not_gt fun h =>
          hz.2 (hnear ⟨_, ⟨h, hza'.2⟩, he⟩)
        exact ⟨_, ⟨hza'.1.le, hle⟩, he⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨anglePoint_mem_sphere ha, fun hk => ?_⟩
      rcases lt_or_eq_of_le ht.1 with h | h
      · have hs : t ∈ Ioo (-Real.pi) Real.pi := ⟨h, ht.2.trans_lt hβ.2⟩
        exact (hKsign hk).not_ge ((contactAngle_anglePoint hxa hs).symm ▸ ht.2)
      · subst t
        have hz := hK hk
        exact hz.2 (by change anglePoint x a (-Real.pi) ∈ C; rw [anglePoint_neg_pi]; simp [C])

/-- The argument chart is continuous at a triple consisting of a
positive-radius center and two different points on its circle. -/
theorem continuousAt_contactAngle_triple {x a b : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (hba : b ≠ a) :
    ContinuousAt (fun p : ℂ × ℂ × ℂ => contactAngle p.1 p.2.1 p.2.2) (x, a, b) := by
  have hne {z : ℂ} (hz : z ∈ sphere x r) : z - x ≠ 0 := by
    intro he
    have hd := mem_sphere.mp hz
    rw [dist_eq_norm, he, norm_zero] at hd
    exact hr.ne' hd.symm
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hne ha)).symm
  have hs : (b - x) / (x - a) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr
      ⟨(contactAngle_mem_Ioo hr ha hb hba).2.ne, div_ne_zero (hne hb) hxa⟩
  have hc : ContinuousAt (fun p : ℂ × ℂ × ℂ => (p.2.2 - p.1) / (p.1 - p.2.1))
      (x, a, b) :=
    (continuous_snd.snd.sub continuous_fst).continuousAt.div
      (continuous_fst.sub continuous_snd.fst).continuousAt hxa
  have hh : ContinuousAt (Complex.arg ∘
      (fun p : ℂ × ℂ × ℂ => (p.2.2 - p.1) / (p.1 - p.2.1))) (x, a, b) :=
    (Complex.continuousAt_arg hs).comp_of_eq hc rfl
  exact hh

end

end Mo510489









