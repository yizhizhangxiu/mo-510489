import Mo510489.BishopBranchDiskSeparation

/-! # Separation of outward bent crosscuts from different support disks -/

namespace Mo510489

open Set Metric Complex
open OMA.S_mo_510489

noncomputable section

/-- A real quadratic nonnegative on a diameter stays nonnegative on its
closed half-disk when the squared coordinate is replaced by squared modulus. -/
private theorem quadratic_nonneg_on_halfDisk {a b u v A B C : ℝ} (hab : a < b)
    (hdisk : (u-(a+b)/2)^2 + v^2 ≤ ((b-a)/2)^2)
    (hreal : ∀ t ∈ Icc a b, 0 ≤ A*t^2+B*t+C) : 0 ≤ A*(u^2+v^2)+B*u+C := by
  have huv : v^2 ≤ (u-a)*(b-u) := by nlinarith
  have hn : 0 ≤ (u-a)*(b-u) := (sq_nonneg v).trans huv
  have hu : u ∈ Icc a b := by
    rcases mul_nonneg_iff.mp hn with h|h
    · exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · linarith [h.1,h.2]
  by_cases hA : 0 ≤ A
  · nlinarith only [hreal u hu,mul_nonneg hA (sq_nonneg v)]
  have hl := mul_nonneg (sub_nonneg.mpr hu.2) (hreal a (left_mem_Icc.mpr hab.le))
  have hr := mul_nonneg (sub_nonneg.mpr hu.1) (hreal b (right_mem_Icc.mpr hab.le))
  have hsec := mul_le_mul_of_nonpos_left huv (le_of_not_ge hA)
  have hbase : 0 ≤ A*((a+b)*u-a*b)+B*u+C := by
    apply nonneg_of_mul_nonneg_right (a := b-a) _ (sub_pos.mpr hab)
    nlinarith only [hl,hr]
  nlinarith only [hsec,hbase]

private def chartExterior (x q y w : ℂ) (S : ℝ) : ℝ :=
  ‖(q-y)*(w+I) - 2*I*(q-x)‖^2 - S^2 * ‖w+I‖^2

private theorem chartExterior_eq (x q y w : ℂ) (S : ℝ) (hw : w ≠ -I) :
    chartExterior x q y w S = (‖bishopMobiusInverse x q w-y‖^2-S^2)*‖w+I‖^2 := by
  have hne : w+I ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  have hmul : (bishopMobiusInverse x q w-y)*(w+I) = (q-y)*(w+I) - 2*I*(q-x) := by
    unfold bishopMobiusInverse
    field_simp
    ring
  rw [chartExterior,← hmul,norm_mul,mul_pow]
  ring

private theorem chartExterior_polynomial (x q y w : ℂ) (S : ℝ) :
    let A := ‖q-y‖^2-S^2
    let C := chartExterior x q y 0 S
    let B := chartExterior x q y 1 S - A - C
    chartExterior x q y w S + 2*(‖q-x‖^2+S^2-‖x-y‖^2)*w.im =
      A*(w.re^2+w.im^2)+B*w.re+C := by
  dsimp only
  simp only [chartExterior,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
    Complex.one_re,Complex.one_im,Complex.zero_re,Complex.zero_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

private theorem chart_source_depth (x q w : ℂ) (hw : w ≠ -I) :
    (‖q-x‖^2-‖bishopMobiusInverse x q w-x‖^2)*‖w+I‖^2 = 4*‖q-x‖^2*w.im := by
  have h := chartExterior_eq x q x w ‖q-x‖ hw
  have h' : chartExterior x q x w ‖q-x‖ = -(4*‖q-x‖^2*w.im) := by
    simp only [chartExterior,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
      Complex.re_ofNat,Complex.im_ofNat]
    ring
  linarith

/-- A point in a half-plane cap based on a gap facing away from a second
disk is deeper in its own support disk in the normalized squared-depth
ordering. The hypotheses on the real interval concern only boundary samples. -/
theorem normalized_disk_depth_lt_on_halfPlane_gap {x q y w : ℂ} {R S a b : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hq : ‖q-x‖ = R) (hab : a < b)
    (hproper : (R-S)^2 < ‖x-y‖^2)
    (hinterval : ∀ t ∈ Icc a b, S ≤ ‖bishopMobiusInverse x q (t : ℂ)-y‖)
    (hcap : w ∈ ball (((a+b)/2 : ℝ) : ℂ) ((b-a)/2)) (him : 0 < w.im) :
    (S^2-‖bishopMobiusInverse x q w-y‖^2)/S <
      (R^2-‖bishopMobiusInverse x q w-x‖^2)/R := by
  let A := ‖q-y‖^2-S^2
  let C := chartExterior x q y 0 S
  let B := chartExterior x q y 1 S - A - C
  have hquad (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ A*t^2+B*t+C := by
    have hn : (t : ℂ) ≠ -I := by intro he; simpa using congrArg Complex.im he
    have h := chartExterior_polynomial x q y (t : ℂ) S
    change chartExterior x q y _ S + _ = A*(_+_)+B*_+C at h
    simp only [Complex.ofReal_im,Complex.ofReal_re,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at h
    rw [← h,chartExterior_eq _ _ _ _ _ hn]
    exact mul_nonneg (sub_nonneg.mpr (sq_le_sq₀ hS.le (norm_nonneg _)|>.mpr (hinterval t ht)))
      (sq_nonneg _)
  have hw : w ≠ -I := by intro he; simp [he] at him; linarith
  have hden : 0 < ‖w+I‖^2 := sq_pos_of_pos (norm_pos_iff.mpr
    (fun he => hw (eq_neg_of_add_eq_zero_left he)))
  have hinside := (sq_lt_sq₀ (norm_nonneg _) (show 0 ≤ (b-a)/2 by linarith)).mpr
    (show ‖w-(((a+b)/2 : ℝ) : ℂ)‖ < (b-a)/2 by simpa only [dist_eq_norm] using mem_ball.mp hcap)
  rw [Complex.sq_norm,Complex.normSq_apply] at hinside
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hinside
  have hh := quadratic_nonneg_on_halfDisk hab (v := w.im) (u := w.re) (by nlinarith only [hinside]) hquad
  have hpoly := chartExterior_polynomial x q y w S
  change chartExterior _ _ _ _ _ + _ = A*(_+_)+B*_+C at hpoly
  rw [← hpoly,chartExterior_eq _ _ _ _ _ hw,hq] at hh
  have hcoef : 2*(R^2+S^2-‖x-y‖^2) < 4*R*S := by nlinarith only [hproper]
  have hstrict := mul_lt_mul_of_pos_right hcoef him
  have hgoal : (S^2-‖bishopMobiusInverse x q w-y‖^2)*‖w+I‖^2 < 4*R*S*w.im := by
    nlinarith only [hh,hstrict]
  have hroot := chart_source_depth x q w hw
  rw [hq] at hroot
  apply (div_lt_div_iff₀ hS hR).mpr
  apply (mul_lt_mul_iff_right₀ hden).mp
  nlinarith only [mul_lt_mul_of_pos_right hgoal hR,congrArg (fun t : ℝ => t*S) hroot]

private def diameterPower (x q z : ℂ) (a b : ℝ) : ℝ :=
  ‖-I*((z-x)+(q-x))-(((a+b)/2 : ℝ) : ℂ)*(z-q)‖^2 - ((b-a)/2)^2*‖z-q‖^2

private theorem diameterPower_eq {x q z : ℂ} {a b : ℝ} (hz : z ≠ q)
    (hreal : (bishopMobius x q z).im = 0) :
    diameterPower x q z a b =
      ((bishopMobius x q z).re-a)*((bishopMobius x q z).re-b)*‖z-q‖^2 := by
  let s := (bishopMobius x q z).re
  have he : (s : ℂ) = bishopMobius x q z := Complex.ext rfl (by simpa using hreal.symm)
  have hfac : -I*((z-x)+(q-x))-(((a+b)/2 : ℝ) : ℂ)*(z-q) =
      ((s - (a+b)/2 : ℝ) : ℂ) * (z-q) := by
    rw [Complex.ofReal_sub,he,bishopMobius]
    field_simp [sub_ne_zero.mpr hz]
  rw [diameterPower,hfac,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  dsimp only [s]
  ring

/-- In the real chart based at a pole in the near arc, a finite real
interval bracketed by two contacts cannot contain any real trace of the
other open support disk, provided the interval is a single contact gap. -/
theorem other_disk_excludes_real_gap {P : Set Plane} (hp : JordanPolygon P)
    {x y q : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hqN : q ∈ medialNearArc hp hx hy hproper)
    {g : ℝ × ℝ} (hg : g ∈ boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ t ∈ Icc g.1 g.2, clearance P y ≤ ‖bishopMobiusInverse (e x) (e q) (t : ℂ)-e y‖ := by
  intro e
  let N := medialNearArc hp hx hy hproper
  let S := sphere x (clearance P x) \ medialContacts P x
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨a,ha,hcomp⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx v
  have hNS : N = connectedComponentIn S a := hv.symm.trans hcomp
  have hNsub : N ⊆ S := hNS ▸ connectedComponentIn_subset _ _
  have hnc : IsPreconnected N := hNS ▸ isPreconnected_connectedComponentIn
  let F := fun u : Plane => diameterPower (e x) (e q) (e u) g.1 g.2
  have hF : Continuous F := by dsimp [F,diameterPower]; fun_prop
  have hqx : q ≠ x := by
    intro h
    have he := mem_sphere.mp (hNsub hqN).1
    rw [h,dist_self] at he
    exact (clearance_pos hp.1 hproper hx.1).ne' he.symm
  have hqx' := e.injective.ne hqx
  have hFq : 0 < F q := by
    have hnn : ‖-I*((e q-e x)+(e q-e x))‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      rw [← two_mul]
      exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hqx'))
    simpa [F,diameterPower] using sq_pos_of_ne_zero hnn
  have hR (u : Plane) (hu : u ∈ sphere x (clearance P x)) :
      ‖e u-e x‖ = clearance P x := by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hu
  have hreal (u : Plane) (hu : u ∈ sphere x (clearance P x)) (hne : u ≠ q) :
      ((diskPoleCoordinate x q u : ℝ) : ℂ) = bishopMobius (e x) (e q) (e u) :=
    Complex.ext rfl (by simpa using ((bishopMobius_im_eq_zero_iff (e.injective.ne hne)).mpr
      ((hR u hu).trans (hR q (hNsub hqN).1).symm)).symm)
  have hnot (u : Plane) (hu : u ∈ N) (hneq : u ≠ q) {c : ℝ}
      (hc : c ∈ diskPoleCoordinate x q '' medialContacts P x) : diskPoleCoordinate x q u ≠ c := by
    obtain ⟨b,hb,rfl⟩ := hc
    have hbq : b ≠ q := fun he => (hNsub hqN).2 (he ▸ hb)
    intro he
    have he' := (hreal u (hNsub hu).1 hneq).symm.trans ((congrArg Complex.ofReal he).trans
      (hreal b hb.2 hbq))
    have he'' := congrArg (bishopMobiusInverse (e x) (e q)) he'
    rw [bishopMobiusInverse_bishopMobius hqx' (e.injective.ne hneq),
      bishopMobiusInverse_bishopMobius hqx' (e.injective.ne hbq)] at he''
    exact (hNsub hu).2 (e.injective he'' ▸ hb)
  have hFn (u : Plane) (hu : u ∈ N) : F u ≠ 0 := by
    by_cases he : u = q
    · exact he ▸ hFq.ne'
    have hr := congrArg Complex.im (hreal u (hNsub hu).1 he).symm
    have hpow := diameterPower_eq (a := g.1) (b := g.2) (e.injective.ne he)
      (by simpa using hr)
    change diameterPower _ _ _ _ _ ≠ 0
    rw [hpow]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hnot u hu he hg.1))
      (sub_ne_zero.mpr (hnot u hu he hg.2.1)))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (e.injective.ne he))))
  have hFpos (u : Plane) (hu : u ∈ N) : 0 < F u := by
    by_contra! hn
    obtain ⟨v,hv,hz⟩ := hnc.intermediate_value hu hqN hF.continuousOn
      (show (0 : ℝ) ∈ Icc (F u) (F q) from ⟨hn,hFq.le⟩)
    exact hFn v hv hz
  intro t ht
  let k := bishopMobiusInverse (e x) (e q) (t : ℂ)
  let u := e.symm k
  have htreg : (t : ℂ) ≠ -I := by intro h; simpa using congrArg Complex.im h
  have hreg : e u ≠ e q := by
    rw [show e u = k from e.apply_symm_apply k]
    exact bishopMobiusInverse_ne_pole hqx' htreg
  have he : bishopMobius (e x) (e q) (e u) = (t : ℂ) := by
    rw [show e u = k from e.apply_symm_apply k]
    exact bishopMobius_bishopMobiusInverse hqx' htreg
  have hS : u ∈ sphere x (clearance P x) := by
    rw [mem_sphere,← e.isometry.dist_eq,dist_eq_norm,← hR q (hNsub hqN).1]
    exact (bishopMobius_im_eq_zero_iff hreg).mp (by rw [he]; rfl)
  by_contra! hlt
  have hD : u ∈ ball y (clearance P y) := by
    rw [mem_ball,← e.isometry.dist_eq,dist_eq_norm,show e u = k from e.apply_symm_apply k]
    exact hlt
  have hu := mem_medialNearArc_of_mem_closedBall hp hx hy hproper
    (ball_clearance_subset P y hD) hS (ball_subset_closedBall hD)
  have hf := hFpos u hu
  change 0 < diameterPower _ _ _ _ _ at hf
  rw [diameterPower_eq hreg (by rw [he]; rfl),he,Complex.ofReal_re] at hf
  exact hf.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (sub_nonpos.mpr ht.2)) (sq_nonneg _))

/-- At every point of an outward gap cap, normalized depth in its own medial
disk strictly exceeds normalized depth in the disk on the root-facing side. -/
theorem stopGapCap_disk_depth_order {P : Set Plane} (hp : JordanPolygon P)
    {x y q : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hqN : q ∈ medialNearArc hp hx hy hproper) {g : ℝ × ℝ}
    (hg : g ∈ boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x))
    {w : Plane} (hw : w ∈ stopGapCap x q g) :
    (clearance P y ^ 2 - dist w y ^ 2) / clearance P y <
      (clearance P x ^ 2 - dist w x ^ 2) / clearance P x := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let u := bishopMobius (e x) (e q) (e w)
  have hr := clearance_pos hp.1 hproper hx.1
  have hs := clearance_pos hp.1 hproper hy.1.1
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨a,_,hA⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx v
  rw [← hv,hA] at hqN
  have hqS := (connectedComponentIn_subset _ _ hqN).1
  have hqR : ‖e q-e x‖ = clearance P x := by
    rw [← dist_eq_norm,e.isometry.dist_eq]
    exact mem_sphere.mp hqS
  have hqx : e q ≠ e x := sub_ne_zero.mp (norm_pos_iff.mp (hqR ▸ hr))
  have hwq : e w ≠ e q := by
    intro he
    have hv' : 0 < (bishopMobius (e x) (e q) (e w)).im := hw.2
    rw [he] at hv'
    simp [bishopMobius] at hv'
  have hne : x ≠ y := fun he => hy.2 he.symm
  obtain ⟨hys,hxs⟩ := medialDisk_strict_radius_bounds hp.1 hproper hx hy.1 hne
  have hD : (clearance P x-clearance P y)^2 < ‖e x-e y‖^2 := by
    rw [← dist_eq_norm,e.isometry.dist_eq,← sq_abs (clearance P x-clearance P y)]
    exact (sq_lt_sq₀ (abs_nonneg _) dist_nonneg).mpr (abs_lt.mpr ⟨by linarith,by linarith⟩)
  rw [← hA,hv] at hqN
  have h := normalized_disk_depth_lt_on_halfPlane_gap hr hs hqR hg.2.2.1 hD
    (other_disk_excludes_real_gap hp hx hy hproper hqN hg) hw.1 hw.2
  change (_ - ‖bishopMobiusInverse (e x) (e q) u-e y‖^2)/_ <
    (_ - ‖bishopMobiusInverse (e x) (e q) u-e x‖^2)/_ at h
  dsimp only [u] at h
  rwa [bishopMobiusInverse_bishopMobius hqx hwq,← dist_eq_norm,← dist_eq_norm,
    e.isometry.dist_eq,e.isometry.dist_eq] at h

/-- All bounded gap caps facing away from each other are pairwise disjoint
even when their two supporting disks overlap. -/
theorem disjoint_stopGapCaps_of_mutual_nearArcs {P : Set Plane} (hp : JordanPolygon P)
    {x y q s : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P)
    (hne : x ≠ y) (hproper : P ≠ univ)
    (hq : q ∈ medialNearArc hp hx ⟨hy,hne.symm⟩ hproper)
    (hs : s ∈ medialNearArc hp hy ⟨hx,hne⟩ hproper) {g k : ℝ × ℝ}
    (hg : g ∈ boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x))
    (hk : k ∈ boundedContactGaps (diskPoleCoordinate y s '' medialContacts P y)) :
    Disjoint (stopGapCap x q g) (stopGapCap y s k) := by
  apply disjoint_left.mpr
  intro w hw hx'
  exact (stopGapCap_disk_depth_order hp hx ⟨hy,hne.symm⟩ hproper hq hg hw).asymm
    (stopGapCap_disk_depth_order hp hy ⟨hx,hne⟩ hproper hs hk hx')

/-- After two medial centers have separated at an ancestor, the ancestor and
one center still lie together when the other center is removed. Use the
part of a path after its last visit to the ancestor. -/
theorem JordanPolygon.opposite_branch_in_ancestor_component {P : Set Plane}
    (hp : JordanPolygon P) {x y z : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x})
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y) :
    z ∈ connectedComponentIn (medialAxis P \ {y}) x := by
  let M := medialAxis P
  let := hp.isSimplyConnected_medialAxis.simplyConnectedSpace
  let γ : Path (⟨x,hx⟩ : M) (⟨z,hz.1⟩ : M) := PathConnectedSpace.somePath _ _
  let f (t : ℝ) : Plane := (γ (projIcc 0 1 zero_le_one t)).val
  have hc : Continuous f := continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)
  have h₀ : f 0 = x := by simp [f,projIcc_left,γ.source]
  have h₁ : f 1 = z := by simp [f,projIcc_right,γ.target]
  let T := Icc (0 : ℝ) 1 ∩ f ⁻¹' {x}
  obtain ⟨s,hs,hmax⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage hc)).exists_isGreatest
    (show T.Nonempty from ⟨0,⟨le_rfl,zero_le_one⟩,h₀⟩)
  have hsx : f s = x := hs.2
  have hs1 : s < 1 := lt_of_le_of_ne hs.1.2 (fun he => hz.2 (h₁ ▸ (he ▸ hsx)))
  have hpun : f '' Ioc s 1 ⊆ M \ {x} := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(γ _).property,fun he => ht.1.not_ge
      (hmax (show t ∈ T from ⟨⟨hs.1.1.trans ht.1.le,ht.2⟩,he⟩))⟩
  have hzimg : z ∈ f '' Ioc s 1 := ⟨1,⟨hs1,le_rfl⟩,h₁⟩
  have hpiece : f '' Icc s 1 ⊆ M \ {y} := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨(γ _).property,?_⟩
    intro he
    rcases eq_or_lt_of_le ht.1 with heq | hlt
    · exact hy.2 (he.symm.trans (heq ▸ hsx))
    · exact hdiff ((isPreconnected_Ioc.image f hc.continuousOn).subset_connectedComponentIn
        (show y ∈ f '' Ioc s 1 from ⟨t,⟨hlt,ht.2⟩,he⟩) hpun hzimg)
  exact (isPreconnected_Icc.image f hc.continuousOn).subset_connectedComponentIn
    (show x ∈ f '' Icc s 1 from ⟨s,left_mem_Icc.mpr hs1.le,hsx⟩) hpiece
    ⟨1,right_mem_Icc.mpr hs1.le,h₁⟩

/-- Outgoing gaps at different child branches of the same ancestor give
disjoint caps, including when all three support disks overlap. -/
theorem JordanPolygon.disjoint_sibling_stopGapCaps {P : Set Plane} (hp : JordanPolygon P)
    {x y z q s : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y)
    (hq : q ∈ medialNearArc hp hy.1 ⟨hx,fun he => hy.2 he.symm⟩ hproper)
    (hs : s ∈ medialNearArc hp hz.1 ⟨hx,fun he => hz.2 he.symm⟩ hproper) {g k : ℝ × ℝ}
    (hg : g ∈ boundedContactGaps (diskPoleCoordinate y q '' medialContacts P y))
    (hk : k ∈ boundedContactGaps (diskPoleCoordinate z s '' medialContacts P z)) :
    Disjoint (stopGapCap y q g) (stopGapCap z s k) := by
  have hdiff' : y ∉ connectedComponentIn (medialAxis P \ {x}) z := by
    intro h
    apply hdiff
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn hz
  have hne : y ≠ z := fun he => hdiff (he ▸ mem_connectedComponentIn hy)
  have h₁ := (medialNearArc_eq_iff_puncturedMedialComponent hp hy.1 ⟨hx,fun he => hy.2 he.symm⟩
    ⟨hz.1,hne.symm⟩ hproper).mpr (hp.opposite_branch_in_ancestor_component hx hy hz hdiff)
  have h₂ := (medialNearArc_eq_iff_puncturedMedialComponent hp hz.1 ⟨hx,fun he => hz.2 he.symm⟩
    ⟨hy.1,hne⟩ hproper).mpr (hp.opposite_branch_in_ancestor_component hx hz hy hdiff')
  exact disjoint_stopGapCaps_of_mutual_nearArcs hp hy.1 hz.1 hne hproper (h₁ ▸ hq) (h₂ ▸ hs) hg hk

/-- The actual bent crosscuts contained in these outward sibling caps
have disjoint interiors. -/
theorem JordanPolygon.disjoint_sibling_stopCuts {P : Set Plane} (hp : JordanPolygon P)
    {x y z q s : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y)
    (hq : q ∈ medialNearArc hp hy.1 ⟨hx,fun he => hy.2 he.symm⟩ hproper)
    (hs : s ∈ medialNearArc hp hz.1 ⟨hx,fun he => hz.2 he.symm⟩ hproper) {g k : ℝ × ℝ}
    (hg : g ∈ boundedContactGaps (diskPoleCoordinate y q '' medialContacts P y))
    (hk : k ∈ boundedContactGaps (diskPoleCoordinate z s '' medialContacts P z))
    {σ τ : Curve} (hσ : cutInterior σ ⊆ stopGapCap y q g) (hτ : cutInterior τ ⊆ stopGapCap z s k) :
    Disjoint (cutInterior σ) (cutInterior τ) :=
  (hp.disjoint_sibling_stopGapCaps hx hy hz hproper hdiff hq hs hg hk).mono hσ hτ

end

end Mo510489
