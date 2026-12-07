import Mo510489.BishopMobiusConjugation
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Perfect

/-!
# The unit disk after inversion about an exterior pole

The image is an ordinary Euclidean disk. Changing its radius only changes
the forward and inverse constants by reciprocal factors.
-/

namespace Mo510489

open Set Metric
open scoped NNReal ComplexConjugate
open OMA.S_mo_510489

private theorem invertedDisk_algebra (p w : ℂ) :
    let d := ‖p‖^2 - 1
    ‖d • w + conj p‖^2 - 1 = d * (‖p*w+1‖^2 - ‖w‖^2) := by
  dsimp only
  simp only [Complex.sq_norm, Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.conj_re,Complex.conj_im,
    Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im]
  ring

private theorem inv_mem_disk_iff {p w : ℂ} (hp : 1 < ‖p‖) (hw : w ≠ 0) :
    ‖w⁻¹ + p‖ < 1 ↔ ‖(‖p‖^2-1) • w + conj p‖ < 1 := by
  have hd : 0 < ‖p‖^2 - 1 := by nlinarith
  have he : ‖w⁻¹+p‖ * ‖w‖ = ‖p*w+1‖ := by
    rw [← norm_mul,add_mul,inv_mul_cancel₀ hw,add_comm]
  have hnorm : ‖w⁻¹+p‖ < 1 ↔ ‖p*w+1‖ < ‖w‖ := by
    calc
      _ ↔ ‖w⁻¹+p‖ * ‖w‖ < 1 * ‖w‖ := (mul_lt_mul_iff_left₀ (norm_pos_iff.mpr hw)).symm
      _ ↔ _ := by rw [he,one_mul]
  rw [hnorm]
  have h := invertedDisk_algebra p w
  dsimp only at h
  have hs : ‖p*w+1‖ < ‖w‖ ↔ ‖p*w+1‖^2 - ‖w‖^2 < 0 := by
    rw [sub_neg]; exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  have hs' : ‖(‖p‖^2-1) • w + conj p‖ < 1 ↔ ‖(‖p‖^2-1) • w + conj p‖^2 - 1 < 0 := by
    rw [sub_neg]
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg ((‖p‖^2-1) • w + conj p)) zero_le_one).symm
  rw [hs,hs',h]
  constructor
  · exact mul_neg_of_pos_of_neg hd
  · intro hneg
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hd.le hn)) hneg

private theorem complex_inverted_disk {p : ℂ} (hp : 1 < ‖p‖) :
    let d := ‖p‖^2-1
    (fun z : ℂ => (z-p)⁻¹) '' ball 0 1 = ball ((-d⁻¹) • conj p) d⁻¹ := by
  let d := ‖p‖^2-1
  have hd : 0 < d := by dsimp [d]; nlinarith
  have hc (w : ℂ) : w ∈ ball ((-d⁻¹) • conj p) d⁻¹ ↔ ‖d • w + conj p‖ < 1 := by
    rw [mem_ball,dist_eq_norm]
    have he : d • (w - (-d⁻¹) • conj p) = d • w + conj p := by
      rw [smul_sub,smul_smul,mul_neg,mul_inv_cancel₀ hd.ne',neg_one_smul,sub_neg_eq_add]
    rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    change ‖w - (-d⁻¹) • conj p‖ < d⁻¹ ↔ _
    rw [← one_div,lt_div_iff₀ hd,mul_comm]
  ext w
  change (∃ z ∈ ball (0:ℂ) 1, (z-p)⁻¹ = w) ↔ w ∈ ball ((-d⁻¹) • conj p) d⁻¹
  rw [hc]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hne : z-p ≠ 0 := sub_ne_zero.mpr (fun h => by
      subst z
      exact (lt_asymm hp (mem_ball_zero_iff.mp hz)))
    apply (inv_mem_disk_iff hp (inv_ne_zero hne)).mp
    simpa using mem_ball_zero_iff.mp hz
  · intro h
    have hw : w ≠ 0 := by
      rintro rfl
      exact (not_lt_of_gt hp) (by simpa only [smul_zero,zero_add,Complex.norm_conj] using h)
    exact ⟨w⁻¹+p,mem_ball_zero_iff.mpr ((inv_mem_disk_iff hp hw).mpr h),by simp⟩

/-- For p outside the closed unit disk, inversion about p has center
minus the conjugate of p divided by (norm(p)^2-1), and reciprocal radius. -/
theorem poleInversion_unitDisk {p : Plane} (hp : 1 < ‖p‖) :
    let e := Complex.orthonormalBasisOneI.repr
    let d := ‖p‖^2 - 1
    poleInversion p '' ball 0 1 = ball (e ((-d⁻¹) • conj (e.symm p))) d⁻¹ := by
  let e := Complex.orthonormalBasisOneI.repr
  have hp' : 1 < ‖e.symm p‖ := by simpa only [e.symm.norm_map] using hp
  have hh := congrArg (fun S : Set ℂ => e '' S) (complex_inverted_disk hp')
  have heb (v : ℂ) (r : ℝ) : e '' ball v r = ball (e v) r := e.toIsometryEquiv.image_ball v r
  rw [e.symm.norm_map,heb] at hh
  change poleInversion p '' ball 0 1 = ball (e ((-(‖p‖^2-1)⁻¹) • conj (e.symm p))) (‖p‖^2-1)⁻¹
  rw [← hh,Set.image_image]
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨e.symm y,mem_ball_zero_iff.mpr (by simpa only [e.symm.norm_map] using mem_ball_zero_iff.mp hy),rfl⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨e u,mem_ball_zero_iff.mpr (by simpa only [e.norm_map] using mem_ball_zero_iff.mp hu),?_⟩
    change e ((e.symm (e u)-e.symm p)⁻¹) = _
    rw [e.symm_apply_apply]

/-- Boundedness of the inverse image in changed coordinates forces the
pole to be outside the closure of every nonempty open source it acts on.
At a point of the closure one finds arbitrarily large reciprocals. -/
theorem pole_notMem_closure_of_bounded_inversion {U : Set Plane} (hU : IsOpen U) (p : Plane)
    (hb : Bornology.IsBounded (poleInversion p '' U)) : p ∉ closure U := by
  intro hp
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  let m := |M| + 1
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨z,hz,hne,hd⟩ : ∃ z ∈ U, z ≠ p ∧ dist z p < m⁻¹ := by
    by_cases hu : p ∈ U
    · obtain ⟨z,⟨hball,hz⟩,hne⟩ := (accPt_iff_nhds.mp (hU.preperfect p hu))
        _ (ball_mem_nhds p (inv_pos.mpr hm))
      exact ⟨z,hz,hne,hball⟩
    · obtain ⟨z,hz,hball⟩ := Metric.mem_closure_iff.mp hp m⁻¹ (inv_pos.mpr hm)
      exact ⟨z,hz,fun he => hu (he ▸ hz),by simpa only [dist_comm p] using hball⟩
  have hdm := hM _ (mem_image_of_mem _ hz)
  have hval : ‖poleInversion p z‖ = (dist z p)⁻¹ := by
    let e := Complex.orthonormalBasisOneI.repr
    change ‖e ((e.symm z-e.symm p)⁻¹)‖ = _
    rw [e.norm_map,norm_inv,← dist_eq_norm,e.symm.isometry.dist_eq]
  rw [hval] at hdm
  have hd₀ := dist_pos.mpr hne
  have hgt : m < (dist z p)⁻¹ := by
    rw [← one_div,lt_div_iff₀ hd₀,mul_comm]
    exact (lt_div_iff₀ hm).mp (by simpa only [one_div] using hd)
  linarith [le_abs_self M]

/-- An ordinary similarity changes the radius of the unit disk by r. Its
two Lipschitz constants have product exactly one. -/
theorem exists_disk_similarity (c : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ S : Plane ≃ₜ Plane, LipschitzWith ⟨r,hr.le⟩ S ∧ LipschitzWith ⟨r⁻¹,(inv_pos.mpr hr).le⟩ S.symm ∧
      S '' ball 0 1 = ball c r := by
  let S := (Homeomorph.smulOfNeZero (α := Plane) r hr.ne').trans (Homeomorph.addLeft c)
  refine ⟨S,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (c+r • x) (c+r • y) ≤ r * dist x y
    rw [dist_add_left]
    exact (dist_smul_le ..).trans (by rw [Real.norm_eq_abs,abs_of_pos hr])
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (r⁻¹ • (-c+x)) (r⁻¹ • (-c+y)) ≤ r⁻¹ * dist x y
    exact (dist_smul_le ..).trans (by rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),dist_add_left])
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change dist (c+r • x) c < r
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hr
    · intro hz
      refine ⟨r⁻¹ • (z-c),?_,?_⟩
      · apply mem_ball_zero_iff.mpr
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul,div_lt_one hr,← dist_eq_norm]
        exact hz
      · change c + r • (r⁻¹ • (z-c)) = z
        rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]

/-- A bounded inversion image of a disk model again has a disk model,
with cubed distortion product. Boundedness supplies the exterior-pole
condition, even if the pole is arbitrarily close to the boundary. -/
theorem diskModel_of_bounded_poleInversion (F : Plane ≃ₜ Plane) (p : Plane) {L K : ℝ≥0}
    (hL : 0 < L) (hK : 0 < K) (hF : LipschitzWith L F) (hI : LipschitzWith K F.symm)
    (hb : Bornology.IsBounded (poleInversion (F p) '' (F '' ball 0 1))) :
    ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
      LipschitzWith k H.symm ∧ l*k = (L*K)^3 ∧
      H '' ball 0 1 = poleInversion (F p) '' (F '' ball 0 1) := by
  have hn := pole_notMem_closure_of_bounded_inversion (F.isOpenMap _ isOpen_ball) (F p) hb
  have hp : 1 < ‖p‖ := by
    by_contra! h
    apply hn
    rw [← F.image_closure]
    exact mem_image_of_mem F (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr h)
  let d := ‖p‖^2-1
  have hd : 0 < d := by dsimp [d]; nlinarith
  let r : ℝ≥0 := ⟨d⁻¹,(inv_pos.mpr hd).le⟩
  have hr : 0 < r := by exact_mod_cast inv_pos.mpr hd
  let e := Complex.orthonormalBasisOneI.repr
  let c := e ((-d⁻¹) • conj (e.symm p))
  obtain ⟨S,hS,hJ,hB⟩ := exists_disk_similarity c (inv_pos.mpr hd)
  obtain ⟨G,hG,hN,hpG⟩ := exists_bilipschitz_pole_conjugate F p hF hI
  refine ⟨S.trans G, (L*K^2)*r, r⁻¹*(K*L^2),by positivity,by positivity,?_,?_,?_,?_⟩
  · exact hG.comp hS
  · exact hJ.comp hN
  · calc
      _ = (r*r⁻¹) * (L*K)^3 := by ring
      _ = _ := by rw [mul_inv_cancel₀ hr.ne',one_mul]
  · have hB' : S '' ball 0 1 = poleInversion p '' ball 0 1 :=
      hB.trans (poleInversion_unitDisk hp).symm
    rw [show (S.trans G : Plane → Plane) = G ∘ S from rfl, Set.image_comp G S,hB',image_image,image_image]
    exact image_congr (fun z _ => hpG z)

end Mo510489