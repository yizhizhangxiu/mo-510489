import Mo510489.BishopSignedLocalStep

/-! Physical compactified ray and removal of the spoke-component
separation hypothesis. Candidate proofs; no local Lean installation. -/
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1000000
private noncomputable abbrev e₃ := Complex.orthonormalBasisOneI.repr

/-- A ray from ANY nonpositive point, not only a point on a cut. Its only
point outside the open disk is the safe pole itself. -/
theorem signedPhysicalPoleAccess {P : Set Plane} {x s w : Plane} {a b α : ℝ}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hw : w ∈ ball x (clearance P x)) (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hF : orientedTopBarrier a b α (signedSupportChart x s w) ≤ 0) :
    ∃ C : Set Plane, IsPreconnected C ∧ w ∈ C ∧ s ∈ C ∧
      C ⊆ {p | p = s ∨ (p ∈ ball x (clearance P x) ∧
        orientedTopBarrier a b α (signedSupportChart x s p) ≤ 0)} := by
  let u := signedSupportChart x s w
  let f : ℝ → Plane := fun t => e₃ (signedPoleRay (e₃.symm x) (e₃.symm s) u t)
  have hui : 0 < u.im := chart_ball_im₂ hs hw
  have hsx := chart_pole_ne_center₂ hr hs
  have hws : w ≠ s := by
    intro he
    exact (mem_ball.mp hw).ne (he.symm ▸ mem_sphere.mp hs)
  have hf : ContinuousOn f (Icc 0 1) :=
    e₃.continuous.comp_continuousOn (signedPoleRay_continuousOn _ _ hui)
  have hf0 : f 0 = w := by
    dsimp only [f]
    rw [signedPoleRay_zero]
    exact chart_inverse₂ hr hs hws
  have hf1 : f 1 = s := by
    change e₃ (signedPoleRay (e₃.symm x) (e₃.symm s) u 1) = s
    rw [signedPoleRay_one,e₃.apply_symm_apply]
  refine ⟨f '' Icc 0 1,isPreconnected_Icc.image _ hf,
    ⟨0,by norm_num,hf0⟩,⟨1,by norm_num,hf1⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rcases lt_or_eq_of_le ht.2 with ht1|rfl
  · right
    let v := u + I*((t/(1-t):ℝ):ℂ)
    have hd : 0 ≤ t/(1-t) := div_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have hvr : v.re = u.re := by
      simp only [v,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
    have hvi : v.im = u.im+t/(1-t) := by
      simp only [v,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
    have hvpos : 0 < v.im := by rw [hvi]; linarith
    have hvne : v ≠ -I := by
      intro he
      rw [he,Complex.neg_im,Complex.I_im] at hvpos
      linarith
    have hfv : f t = e₃ (bishopMobiusInverse (e₃.symm x) (e₃.symm s) v) := by
      dsimp only [f,v]
      rw [signedPoleRay_eq_inverse _ _ hui ⟨ht.1,ht1⟩]
    have hJ : signedSupportChart x s (f t) = v := by
      rw [hfv,signedSupportChart,e₃.symm_apply_apply,bishopMobius_bishopMobiusInverse hsx hvne]
    have hball : f t ∈ ball x (clearance P x) := by
      have hnorm := (bishopMobius_im_pos_iff (bishopMobiusInverse_ne_pole hsx hvne)).mp
        (show 0 < (bishopMobius (e₃.symm x) (e₃.symm s)
          (bishopMobiusInverse (e₃.symm x) (e₃.symm s) v)).im by
          rw [bishopMobius_bishopMobiusInverse hsx hvne]
          exact hvpos)
      rw [chart_norm_radius₂ hs,← dist_eq_norm] at hnorm
      apply mem_ball.mpr
      rw [hfv,← e₃.symm.isometry.dist_eq (e₃ (bishopMobiusInverse (e₃.symm x) (e₃.symm s) v)) x,
        e₃.symm_apply_apply]
      exact hnorm
    refine ⟨hball,?_⟩
    rw [hJ]
    have hle : u.im ≤ v.im := by rw [hvi]; linarith
    rcases lt_or_eq_of_le hle with hlt|he
    · have h := vertical_barrier_decreases₂ (u := u.re) hab hα hαπ hui.le hlt
      rw [show (⟨u.re,u.im⟩:ℂ) = u from Complex.ext rfl rfl,
        show (⟨u.re,v.im⟩:ℂ) = v from Complex.ext hvr.symm rfl] at h
      exact h.le.trans hF
    · have hEq : v = u := Complex.ext hvr he.symm
      rw [hEq]; exact hF
  · exact Or.inl hf1

/-- The full ray starting at a parent cut point avoids its outward side. -/
theorem SignedGapChart₂.pole_access {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {α : ℝ} {σ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {w : Plane} (hw : w ∈ cutInterior σ) :
    ∃ C : Set Plane, IsPreconnected C ∧ w ∈ C ∧ L.pole ∈ C ∧
      C ⊆ P \ (L.toOpenCutSide hα hαπ).outward := by
  have hb := (L.cut_zero hα hαπ).1 hw
  have hg := ((L.cut_zero hα hαπ).2 w hb).mpr hw
  rw [chart_ball_polynomial₂ L.pole_mem.1 hb] at hg
  have hn : e₃.symm w - e₃.symm L.pole ≠ 0 := by
    intro he
    have he' := e₃.symm.injective (sub_eq_zero.mp he)
    exact (mem_ball.mp hb).ne (he'.symm ▸ mem_sphere.mp L.pole_mem.1)
  have hz : orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w) = 0 :=
    (mul_eq_zero.mp hg).resolve_left (Complex.normSq_pos.mpr hn).ne'
  obtain ⟨C,hC,hwC,hsC,hsub⟩ := signedPhysicalPoleAccess
    (clearance_pos hp.1 hproper hx.1) L.pole_mem.1 hb L.ab hα hαπ hz.le
  refine ⟨C,hC,hwC,hsC,?_⟩
  intro p hpC
  rcases hsub hpC with rfl|⟨hpB,hF⟩
  · refine ⟨L.pole_mem.2,?_⟩
    intro hW
    change L.pole ∈ actualSignedOutward P x y L.pole L.a L.b α at hW
    rcases hW with h|h
    · exact (mem_ball.mp h.1.2).ne (mem_sphere.mp L.pole_mem.1)
    · have hfree := (sphere_inter_eq_sdiff_medialContacts hp.1
          (clearance_pos hp.1 hproper hx.1)) ▸ L.pole_mem
      exact L.pole_off ((hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hfree).mpr h.2)
  · refine ⟨ball_clearance_subset P x hpB,?_⟩
    exact fun hW => disjoint_left.mp (L.protected_disjoint (K := {p})
      (fun q hq => by have he : q = p := hq; subst q; exact ⟨hpB,hF⟩)) rfl hW

/-- Distinct medial branches give distinct spoke components. This is the
reverse implication of the existing free-circle trace correspondence. -/
theorem JordanPolygon.spokeComponents_disjoint_of_medial₂ {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ) {x y z : Plane}
    (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hz : z ∈ medialAxis P \ {x})
    (hd : z ∉ connectedComponentIn (medialAxis P \ {x}) y) :
    Disjoint (connectedComponentIn (P \ medialSpokes P x) y)
      (connectedComponentIn (P \ medialSpokes P x) z) := by
  apply disjoint_left.mpr
  intro p hpY hpZ
  have he := (connectedComponentIn_eq hpY).trans (connectedComponentIn_eq hpZ).symm
  apply hd
  apply (medialNearArc_eq_iff_puncturedMedialComponent hp hx hy hz hproper).mp
  ext v
  by_cases hv : v ∈ sphere x (clearance P x) \ medialContacts P x
  · rw [hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hv,
      hp.mem_medialNearArc_iff_spokeComponent hx hz hproper hv,he]
  · exact iff_of_false (fun h => hv ((nearArc_component_data₂ hp hx hy hproper).2.2 h))
      (fun h => hv ((nearArc_component_data₂ hp hx hz hproper).2.2 h))

/-- In an actual outward step, the safe parent pole is on the other side
of any certified outgoing child chart. -/
theorem SignedGapChart₂.parent_pole_other_of_steps {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {r x y z s : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P} {hz : z ∈ medialAxis P \ {y}} {α : ℝ} {τ : Curve}
    (L : SignedGapChart₂ hp hproper hy hz α τ) (hr : r ∈ medialAxis P)
    (hxy : OutwardMedialStep P r x y) (hyz : OutwardMedialStep P r y z)
    (hs : s ∈ sphere x (clearance P x) ∩ P)
    (hsafe : s ∉ closedBall y (clearance P y)) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    s ∈ (L.toOpenCutSide hα hαπ).other := by
  have hxr := OutwardMedialStep.parent_on_root_side hp hr hx hxy
  have hdiff : z ∉ connectedComponentIn (medialAxis P \ {y}) x := by
    have he : connectedComponentIn (medialAxis P \ {y}) x =
        connectedComponentIn (medialAxis P \ {y}) r := by
      first | exact connectedComponentIn_eq hxr | exact (connectedComponentIn_eq hxr).symm
    rw [he]
    exact hyz.2
  have hxyne : x ≠ y := Ne.symm hxy.1.2
  exact L.parent_pole_other (hx := hx) hxyne hs hsafe
    (hp.spokeComponents_disjoint_of_medial₂ hproper hy ⟨hx,hxyne⟩ hz hdiff) hα hαπ

/-- A direct protection criterion, without constructing a parent cut or
its side. Used for the root lens (both boundaries at once). -/
theorem OpenCutSide₂.protected_of_pole_access {P : Set Plane} {τ : Curve}
    (B : OpenCutSide₂ P τ) {K : Set Plane} {s : Plane} (hs : s ∈ B.other)
    (haccess : ∀ w ∈ K, ∃ C : Set Plane, IsPreconnected C ∧ w ∈ C ∧ s ∈ C ∧
      C ⊆ P \ cutInterior τ) :
    Disjoint K B.outward ∧ Disjoint K (cutInterior τ) := by
  have hK : K ⊆ B.other := by
    intro w hw
    obtain ⟨C,hC,hwC,hsC,hsub⟩ := haccess w hw
    exact preconnected_subset_of_open_partition₂ hC B.other_open B.outward_open
      B.separated.symm ((union_comm _ _).trans B.partition) hsub ⟨s,hsC,hs⟩ hwC
  refine ⟨B.separated.symm.mono_left hK,?_⟩
  apply disjoint_left.mpr
  intro w hw hτ
  have hp : w ∈ P \ cutInterior τ := B.partition ▸ Or.inr (hK hw)
  exact hp.2 hτ
end
end Mo510489
