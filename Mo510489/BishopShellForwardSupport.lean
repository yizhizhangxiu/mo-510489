import Mo510489.BishopShellRegularity

/-! Ordinary physical boundary points admit forward steps in the actual
shell. The statement does NOT assert backward exterior or a full graph. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₈ := Complex.orthonormalBasisOneI.repr

/-- The lower strip of a support circle has an inward cone of slope one.
This uses finite differences, not differentiation. -/
theorem lower_disk_forward₈ {C w d : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : w ∈ sphere C R) (hneg : (w-C).im < 0)
    (hstrip : |(w-C).re| ≤ R/2) (hd : |d.re| < d.im) :
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, w+(t:ℂ)*d ∈ ball C R := by
  let p := w-C
  have hp : p.re^2+p.im^2 = R^2 := by
    have h := congrArg (fun x : ℝ => x^2) (mem_sphere.mp hw)
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply] at h
    simpa [p,pow_two] using h
  have hmag : R/2 ≤ -p.im := by
    by_contra! hn
    have hx := (sq_le_sq₀ (abs_nonneg p.re) (half_pos hR).le).mpr hstrip
    rw [sq_abs] at hx
    have hy := (sq_lt_sq₀ (neg_pos.mpr hneg).le (half_pos hR).le).mpr hn
    nlinarith only [hp,hx,hy,sq_pos_of_pos hR]
  have hdi : 0 < d.im := (abs_nonneg _).trans_lt hd
  let D := p.re*d.re+p.im*d.im
  have hdprod : p.re*d.re ≤ (R/2)*|d.re| := calc
    _ ≤ |p.re*d.re| := le_abs_self _
    _ = |p.re| * |d.re| := abs_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_right hstrip (abs_nonneg _)
  have hdot : D < 0 := by
    dsimp [D]
    nlinarith only [hdprod,mul_le_mul_of_nonneg_right hmag hdi.le,
      mul_lt_mul_of_pos_left hd (half_pos hR)]
  have hdne : d ≠ 0 := fun h => by rw [h,Complex.zero_im] at hdi; exact hdi.false
  have hnorm : 0 < normSq d := Complex.normSq_pos.mpr hdne
  let δ := -D/normSq d
  refine ⟨δ,div_pos (neg_pos.mpr hdot) hnorm,?_⟩
  intro t ht
  have hstep : t*normSq d < -D := (lt_div_iff₀ hnorm).mp ht.2
  have he : normSq (w+(t:ℂ)*d-C) = R^2+2*t*D+t^2*normSq d := by
    have hp' : w-C=p := rfl
    rw [show w+(t:ℂ)*d-C=p+(t:ℂ)*d by linear_combination hp']
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,D]
    nlinarith only [hp]
  have hsq : normSq (w+(t:ℂ)*d-C) < R^2 := by
    rw [he]
    nlinarith only [mul_lt_mul_of_pos_left hstep ht.1,mul_neg_of_pos_of_neg ht.1 hdot]
  rw [mem_ball,dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hR.le).mp
  rwa [Complex.sq_norm]

/-- Local chart entry via an actual support disk, with the neighborhood
restriction supplied by R7. This lemma is independent of the stopping tree. -/
theorem chart_forward_from_disk₈ {P U Q D : Set Plane} {x s w : Plane} {C d : ℂ} {R : ℝ}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x)) (hws : w ≠ s)
    (hU : IsOpen U) (hwU : w ∈ U) (hD : s ∉ D)
    (himage : signedSupportChart x s '' D = ball C R) (hlocal : D ∩ U ⊆ Q)
    (hR : 0 < R) (hball : signedSupportChart x s w ∈ sphere C R)
    (hneg : (signedSupportChart x s w-C).im < 0)
    (hstrip : |(signedSupportChart x s w-C).re| ≤ R/2) (hd : |d.re| < d.im) :
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, signedSupportChart x s w+(t:ℂ)*d ∈ signedSupportChart x s '' Q := by
  let u := signedSupportChart x s w
  let g (t : ℝ) := u+(t:ℂ)*d
  let f (t : ℝ) := e₈ (bishopMobiusInverse (e₈.symm x) (e₈.symm s) (g t))
  have hu : u ≠ -I := by
    intro he
    have hh := chart_inverse₂ hr hs hws
    change e₈ (bishopMobiusInverse (e₈.symm x) (e₈.symm s) u) = w at hh
    rw [he] at hh
    have hzero : bishopMobiusInverse (e₈.symm x) (e₈.symm s) (-I) = e₈.symm s := by
      simp [bishopMobiusInverse]
    rw [hzero,e₈.apply_symm_apply] at hh
    exact hws hh.symm
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hg0 : g 0 = u := by simp [g]
  have hf0 : f 0 = w := by
    dsimp only [f]; rw [hg0]; exact chart_inverse₂ hr hs hws
  have hn : g 0+I ≠ 0 := by rw [hg0]; exact fun h => hu (eq_neg_of_add_eq_zero_left h)
  have hf : ContinuousAt f 0 := by
    apply e₈.continuous.continuousAt.comp
    unfold bishopMobiusInverse
    exact continuousAt_const.sub (continuousAt_const.div ((hg.add continuous_const).continuousAt) hn)
  have hnh : f ⁻¹' U ∈ 𝓝 (0:ℝ) := hf.preimage_mem_nhds (hU.mem_nhds (hf0.symm ▸ hwU))
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hnh
  obtain ⟨δ,hδ,hδD⟩ := lower_disk_forward₈ hR hball hneg hstrip hd
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  intro t ht
  have htD := hδD t ⟨ht.1,ht.2.trans_le (min_le_right ..)⟩
  obtain ⟨v,hv,he⟩ := himage.symm ▸ htD
  have hvs : v ≠ s := fun h => hD (h ▸ hv)
  have hfV : f t = v := by
    change signedSupportChart x s v = g t at he
    dsimp only [f]; rw [← he]; exact chart_inverse₂ hr hs hvs
  have htU : t ∈ f ⁻¹' U := hεU (by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_left ..))
  have hvU : v ∈ U := hfV ▸ htU
  exact ⟨v,hlocal ⟨hv,hvU⟩,he⟩

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- ACTUAL ordinary polygon boundary, with a finite exception set. Every
sufficiently small forward steep step belongs to the actual chart shell.
No assumption of a global graph or an exterior tangent is used. -/
theorem RegularMedialStoppingTree.shell_polygon_forward₈
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hlo : 0 < lo) (hhi : hi ≤ 1/2)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    ∃ E : Set Plane, E.Finite ∧ ∀ w ∈ closure (T.shell₅ hα hαπ hx), w ∈ frontier P → w ∉ E →
      ∀ d : ℂ, |d.re| < d.im → ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, J w+(t:ℂ)*d ∈ J '' T.shell₅ hα hαπ hx := by
  intro A J
  obtain ⟨E,hE,hctl⟩ := T.shell_boundary_controlled₇ hhi hα hαπ hx
  obtain ⟨F,hF,hExc⟩ := T.shell_boundary_finite_exceptions₇ x
  refine ⟨E∪F,hE.union hF,?_⟩
  intro w hw hwF hwEF d hd
  obtain ⟨_,hwx,hwy⟩ := hExc w hwF (fun h => hwEF (Or.inr h))
  obtain ⟨z,hz,_,hfar,hctrl,hneg,hlocal⟩ := hctl w hw hwF (fun h => hwEF (Or.inl h))
  let U := T.shellDiskExterior₇ x
  let C := bishopDiskCenter (e₈.symm x.val) (e₈.symm A.chart.pole) (e₈.symm z.val) (clearance P z.val)
  let R := bishopDiskRadius (e₈.symm x.val) (e₈.symm A.chart.pole) (e₈.symm z.val) (clearance P z.val)
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have hθ : 0 ≤ T.threshold X := (hlo.trans (T.threshold_bounds X).1).le
  have hκ : ((T.threshold X).toNNReal:ℝ) ≤ 1/2 := by
    rw [Real.coe_toNNReal _ hθ]; exact (T.threshold_bounds X).2.le.trans hhi
  have hwU : w ∈ U := by
    refine ⟨fun h => hwx (frontier_closedBall_contact₇ hp.1 hwF h),mem_iInter.mpr fun y h => ?_⟩
    exact hwy y.val y.property (frontier_closedBall_contact₇ hp.1 hwF h)
  have hsafe : A.chart.pole ∉ closedBall z.val (clearance P z.val) := by
    rw [A.pole_eq]
    exact (T.pole_spec X (medialBranchOf A.z)).2 z hz.2
  have hws : w ≠ A.chart.pole := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hwF (h.symm ▸ A.chart.pole_mem.2)
  have hctrl' : 0 < R ∧ J '' ball z.val (clearance P z.val) = ball C R ∧
      (∀ v ∈ rootMedialFarArc hp x.property.1 hproper z,
        J v ∈ sphere C R ∧ |(J v-C).re| < (T.threshold X).toNNReal*R) ∧
      MedialFarArcGraph hp x.property.1 hproper A.chart.pole (T.threshold X).toNNReal z := hctrl
  obtain ⟨hR,himage,hbound,_⟩ := hctrl'
  have hstrip : |(J w-C).re| ≤ R/2 := (hbound w hfar).2.le.trans (by
    linarith only [mul_le_mul_of_nonneg_right hκ hR.le])
  exact chart_forward_from_disk₈ (clearance_pos hp.1 hproper x.property.1.1) A.chart.pole_mem.1 hws
    (T.shellDiskExterior_open₇ x) hwU (fun h => hsafe (ball_subset_closedBall h))
    himage hlocal hR (hbound w hfar).1 hneg hstrip hd

end
end Mo510489
