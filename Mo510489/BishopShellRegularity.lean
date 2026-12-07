import Mo510489.BishopBoundaryGraphCriterion
import Mo510489.SchoenfliesBridge

/-! Round 8. Actual regular openness, including both sides of each cut.
Candidate; no local kernel run. -/
namespace Mo510489
open Set Metric Complex Filter
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₈ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- A Jordan polygon is regular open, by the already established ambient
plane homeomorphism. No new Jordan separation axiom is needed. -/
theorem JordanPolygon.regular_open₈ (hp : JordanPolygon P) : interior (closure P) = P := by
  obtain ⟨F,hF⟩ := hp.exists_planeHomeomorph_image_ball
  rw [← hF,← F.image_closure,← F.image_interior,closure_ball _ (by norm_num : (1:ℝ) ≠ 0),interior_closedBall]
  all_goals norm_num

/-- The cut is also approached from the OTHER side, not just from the
outward side in OpenCutSide₂.accumulates. Use a chart-vertical segment
above the cut, wholly in the parent open support disk. -/
theorem SignedGapChart₂.other_accumulates₈ {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {σ : Curve} (L : SignedGapChart₂ hp hproper hx hy α σ)
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    cutInterior σ ⊆ closure (L.toOpenCutSide hα hαπ).other := by
  intro w hw
  let s := L.pole
  let u := signedSupportChart x s w
  have hr := clearance_pos hp.1 hproper hx.1
  have hs := chart_pole_ne_center₂ hr L.pole_mem.1
  have hb := (L.cut_zero hα hαπ).1 hw
  have hui : 0 < u.im := chart_ball_im₂ L.pole_mem.1 hb
  have hws : w ≠ s := fun h => (mem_ball.mp hb).ne (h.symm ▸ mem_sphere.mp L.pole_mem.1)
  have hz := (L.cut_zero hα hαπ).2 w hb |>.mpr hw
  rw [chart_ball_polynomial₂ L.pole_mem.1 hb] at hz
  have hzero : orientedTopBarrier L.a L.b α u = 0 :=
    (mul_eq_zero.mp hz).resolve_left (Complex.normSq_pos.mpr (sub_ne_zero.mpr (e₈.symm.injective.ne hws))).ne'
  let q (t : ℝ) := u+(t:ℂ)*I
  let f (t : ℝ) := e₈ (bishopMobiusInverse (e₈.symm x) (e₈.symm s) (q t))
  have hqr (t : ℝ) : (q t).re = u.re := by simp [q,Complex.mul_re]
  have hqi (t : ℝ) : (q t).im = u.im+t := by simp [q,Complex.mul_im]
  have hqn (t : ℝ) (ht : 0 ≤ t) : q t ≠ -I := by
    intro he
    have hh := hqi t
    rw [he,Complex.neg_im,Complex.I_im] at hh
    linarith
  have hqc : Continuous q := by dsimp [q]; fun_prop
  have hfc : ContinuousOn f (Icc 0 1) := by
    apply e₈.continuous.comp_continuousOn
    unfold bishopMobiusInverse
    apply continuousOn_const.sub
    apply continuousOn_const.div ((hqc.add continuous_const).continuousOn)
    intro t ht he
    exact hqn t ht.1 (eq_neg_of_add_eq_zero_left he)
  have hJ (t : ℝ) (ht : 0 ≤ t) : signedSupportChart x s (f t) = q t := by
    unfold signedSupportChart f
    rw [e₈.symm_apply_apply,bishopMobius_bishopMobiusInverse hs (hqn t ht)]
  have hf0 : f 0 = w := by
    have hq0 : q 0 = u := by simp [q]
    dsimp only [f]
    rw [hq0]
    exact chart_inverse₂ hr L.pole_mem.1 hws
  have hmap : f '' Ioo (0:ℝ) 1 ⊆ (L.toOpenCutSide hα hαπ).other := by
    rintro _ ⟨t,ht,rfl⟩
    have hfs : f t ≠ s := by
      intro he
      apply bishopMobiusInverse_ne_pole hs (hqn t ht.1.le)
      exact e₈.injective (he.trans (e₈.apply_symm_apply s).symm)
    have hti : 0 < (q t).im := by rw [hqi]; linarith [ht.1]
    have hball : f t ∈ ball x (clearance P x) := by
      have him : 0 < (signedSupportChart x s (f t)).im := by rw [hJ t ht.1.le]; exact hti
      have h := (bishopMobius_im_pos_iff (e₈.symm.injective.ne hfs)).mp him
      rw [chart_norm_radius₂ L.pole_mem.1,← dist_eq_norm,e₈.symm.isometry.dist_eq] at h
      exact mem_ball.mpr h
    have hdec := vertical_barrier_decreases₂ (u := u.re) L.ab hα hαπ hui.le
      (show u.im < u.im+t by linarith [ht.1])
    have heU : (⟨u.re,u.im⟩:ℂ) = u := Complex.ext rfl rfl
    have heQ : (⟨u.re,u.im+t⟩:ℂ) = q t := Complex.ext (hqr t).symm (hqi t).symm
    rw [heQ,heU,hzero] at hdec
    change f t ∈ actualSignedOther P x y s L.a L.b α
    refine Or.inl ⟨⟨ball_clearance_subset P x hball,hball⟩,?_⟩
    dsimp only [s]
    simp only [Set.mem_setOf_eq]
    rw [chart_ball_polynomial₂ L.pole_mem.1 hball,hJ t ht.1.le]
    exact mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr (sub_ne_zero.mpr (e₈.symm.injective.ne hfs))) hdec
  have hfcl : ContinuousOn f (closure (Ioo (0:ℝ) 1)) := by
    rw [closure_Ioo zero_ne_one]; exact hfc
  have hm : w ∈ f '' closure (Ioo (0:ℝ) 1) := ⟨0,by rw [closure_Ioo zero_ne_one]; norm_num,hf0⟩
  exact closure_mono hmap (hfcl.image_closure hm)

/-- Open intersection of oriented sides has no interior-closure points on
an incident cut, as long as both sides approach the appropriate cut. -/
theorem OpenCutSide₂.shell_regular₈ {σ : Curve} {ι : Type*} {τ : ι → Curve}
    (A : OpenCutSide₂ P σ) (B : ∀ i, OpenCutSide₂ P (τ i))
    (hP : interior (closure P) = P) (hQ : IsOpen (A.shell₅ B))
    (hother : cutInterior σ ⊆ closure A.other) : interior (closure (A.shell₅ B)) = A.shell₅ B := by
  let Q := A.shell₅ B
  have hQA : Q ⊆ A.outward := sdiff_subset
  have hQP : Q ⊆ P := fun w hw => (show w ∈ P \ cutInterior σ from A.partition ▸ Or.inl (hQA hw)).1
  have hQB (i : ι) : Q ⊆ (B i).other := by
    intro w hw
    have hh : w ∈ A.outward ∩ ⋂ j, (B j).other := A.shell_eq_inter₅ B ▸ hw
    exact mem_iInter.mp hh.2 i
  apply Subset.antisymm
  · intro w hw
    have hwP : w ∈ P := hP ▸ interior_mono (closure_mono hQP) hw
    have hwcl : w ∈ closure Q := interior_subset hw
    have hmiss (O : Set Plane) (hO : IsOpen O) (hd : Disjoint Q O) : w ∉ closure O := by
      intro ho
      have hd' := disjoint_open_of_disjoint_closure_side hO hd
      have hd'' : Disjoint O (interior (closure Q)) := hd'.symm.mono_right interior_subset
      exact disjoint_left.mp (disjoint_open_of_disjoint_closure_side isOpen_interior hd'') ho hw
    apply A.closure_shell_mem₇ B hwcl hwP
    · exact fun h => hmiss A.other A.other_open (A.separated.mono_left hQA) (hother h)
    · intro i h
      exact hmiss (B i).outward (B i).outward_open ((B i).separated.symm.mono_left (hQB i)) ((B i).accumulates h)
  · calc Q = interior Q := hQ.interior_eq.symm
      _ ⊆ interior (closure Q) := interior_mono subset_closure

/-- The ACTUAL positive shell is regular open in the whole physical plane. -/
theorem RegularMedialStoppingTree.shell_regular_open₈
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    interior (closure (T.shell₅ hα hαπ hx)) = T.shell₅ hα hαπ hx := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let J := {y : T.StopNode // y.val ∈ T.child x.val}
  let B (y : J) := (T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)).chart.toOpenCutSide hα hαπ
  change interior (closure ((A.chart.toOpenCutSide hα hαπ).shell₅ B)) = _
  exact (A.chart.toOpenCutSide hα hαπ).shell_regular₈ B hp.regular_open₈
    (T.shell_open₆ hα hαπ hx) (A.chart.other_accumulates₈ hα hαπ)

end
end Mo510489
