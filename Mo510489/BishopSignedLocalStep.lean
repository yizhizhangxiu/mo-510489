import Mo510489.BishopActualSignedSide

/-! Actual cut containment and nesting in the signed chart, with a
single pole-access witness. The remaining input is the chart extraction
from the regular stopping tree and the physical pole-access path. -/
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1000000

/-- The local strict inequality suffices for the whole child cut,
including the portion outside the parent's supporting disk. -/
theorem SignedGapChart₂.child_cut_subset_outward {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {α : ℝ} {σ τ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ)
    (hτ : cutInterior τ ⊆ ball y (clearance P y))
    (hF : ∀ w ∈ cutInterior τ, w ∈ ball x (clearance P x) →
      0 < orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w)) :
    cutInterior τ ⊆ actualSignedOutward P x y L.pole L.a L.b α := by
  intro w hw
  have hP := ball_clearance_subset P y (hτ hw)
  by_cases hb : w ∈ ball x (clearance P x)
  · have hs : w ≠ L.pole := by
      intro he
      exact (mem_ball.mp hb).ne (by rw [he]; exact mem_sphere.mp L.pole_mem.1)
    refine Or.inl ⟨⟨hP,hb⟩,?_⟩
    change 0 < signedSupportPolynomial x L.pole L.a L.b α w
    rw [chart_ball_polynomial₂ L.pole_mem.1 hb]
    exact mul_pos (Complex.normSq_pos.mpr (sub_ne_zero.mpr
      (fun he => hs (Complex.orthonormalBasisOneI.repr.symm.injective he)))) (hF w hw hb)
  · exact Or.inr ⟨⟨hP,hb⟩,hp.outer_medialDisk_subset_spokeComponent hx hy hproper ⟨hτ hw,hb⟩⟩

/-- Any protected set in the support disk with nonpositive barrier
misses the outward side. In particular this applies to the actual
root lens together with its two open boundary cuts. -/
theorem SignedGapChart₂.protected_disjoint {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {α : ℝ} {σ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ) {K : Set Plane}
    (hK : ∀ w ∈ K, w ∈ ball x (clearance P x) ∧
      orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w) ≤ 0) :
    Disjoint K (actualSignedOutward P x y L.pole L.a L.b α) := by
  apply disjoint_left.mpr
  intro w hw hW
  obtain ⟨hb,hF⟩ := hK w hw
  rcases hW with h|h
  · have hg := h.2
    change 0 < signedSupportPolynomial x L.pole L.a L.b α w at hg
    rw [chart_ball_polynomial₂ L.pole_mem.1 hb] at hg
    exact hg.not_ge (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hF)
  · exact h.1.2 hb

/-- The parent's safe pole is outside a child's outgoing component,
provided it avoids the closed child disk and the incoming and outgoing
spoke components at the child are distinct. This avoids requiring the
pole itself to belong to a maximal disk of the incoming branch. -/
theorem SignedGapChart₂.parent_pole_other {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y z s : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P} {hz : z ∈ medialAxis P \ {y}}
    {α : ℝ} {τ : Curve} (L : SignedGapChart₂ hp hproper hy hz α τ)
    (hxy : x ≠ y) (hs : s ∈ sphere x (clearance P x) ∩ P)
    (hsy : s ∉ closedBall y (clearance P y))
    (hdiff : Disjoint (connectedComponentIn (P \ medialSpokes P y) x)
      (connectedComponentIn (P \ medialSpokes P y) z))
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    s ∈ (L.toOpenCutSide hα hαπ).other := by
  let B := L.toOpenCutSide hα hαπ
  have hns : s ∉ B.outward := by
    intro hW
    have hnb : IsOpen (B.outward \ closedBall y (clearance P y)) :=
      B.outward_open.sdiff isClosed_closedBall
    have hscl : s ∈ closure (ball x (clearance P x)) := by
      rw [closure_ball _ (clearance_pos hp.1 hproper hx.1).ne']
      exact mem_closedBall.mpr (mem_sphere.mp hs.1).le
    obtain ⟨p,hpn,hpb⟩ := (mem_closure_iff_nhds.mp hscl) _ (hnb.mem_nhds ⟨hW,hsy⟩)
    have hpout : p ∉ ball y (clearance P y) := fun h => hpn.2 (ball_subset_closedBall h)
    have hpE := hp.outer_medialDisk_subset_spokeComponent hy ⟨hx,hxy⟩ hproper ⟨hpb,hpout⟩
    have hpW := hpn.1
    change p ∈ actualSignedOutward P y z L.pole L.a L.b α at hpW
    rcases hpW with h|h
    · exact hpout h.1.2
    · exact disjoint_left.mp hdiff hpE h.2
  have hsτ : s ∉ cutInterior τ := fun h => hsy (ball_subset_closedBall ((L.cut_zero hα hαπ).1 h))
  have hmem : s ∈ B.outward ∪ B.other := B.partition.symm ▸ ⟨hs.2,hsτ⟩
  exact hmem.resolve_left hns

/-- Adjacent nesting follows from strict child containment and access
from the parent cut to its safe pole. The access witness need not stay
in any connected inward component; it only has to avoid the parent
outward side. -/
theorem signedLocal_nested_of_pole_access {P : Set Plane} {σ τ : Curve}
    (A : OpenCutSide₂ P σ) (B : OpenCutSide₂ P τ) (hσ : IsCrosscut P σ)
    (hnext : cutInterior τ ⊆ A.outward) {s : Plane} (hs : s ∈ B.other)
    {C : Set Plane} (hC : IsPreconnected C) (hCP : C ⊆ P \ A.outward)
    (hCs : s ∈ C) (hCσ : (C ∩ cutInterior σ).Nonempty)
    (hτne : (cutInterior τ).Nonempty) : B.outward ⊆ A.outward := by
  exact A.nested_of_bridge B hσ hnext hC (fun _ h => ⟨(hCP h).1,fun ht => (hCP h).2 (hnext ht)⟩)
    hCσ ⟨s,hCs,hs⟩ hτne

/-- Compactified vertical ray, with the pole included at t=1. The
rational formula avoids a separate proof of convergence at infinity. -/
def signedPoleRay (X S u : ℂ) (t : ℝ) : ℂ :=
  S - (2*I*(S-X))*((1-t:ℝ):ℂ) /
    ((u+I)*((1-t:ℝ):ℂ)+I*(t:ℂ))

theorem signedPoleRay_den_ne {u : ℂ} (hu : 0 < u.im) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (u+I)*((1-t:ℝ):ℂ)+I*(t:ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [Complex.mul_im,Complex.add_im] at hi
  nlinarith only [hi,mul_nonneg hu.le (sub_nonneg.mpr ht.2)]

theorem signedPoleRay_continuousOn (X S : ℂ) {u : ℂ} (hu : 0 < u.im) :
    ContinuousOn (signedPoleRay X S u) (Icc 0 1) := by
  unfold signedPoleRay
  apply continuousOn_const.sub
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    exact signedPoleRay_den_ne hu ht

theorem signedPoleRay_zero (X S u : ℂ) :
    signedPoleRay X S u 0 = bishopMobiusInverse X S u := by
  simp [signedPoleRay,bishopMobiusInverse]

theorem signedPoleRay_one (X S u : ℂ) : signedPoleRay X S u 1 = S := by
  simp [signedPoleRay]

theorem signedPoleRay_eq_inverse (X S : ℂ) {u : ℂ} (hu : 0 < u.im)
    {t : ℝ} (ht : t ∈ Ico 0 1) :
    signedPoleRay X S u t = bishopMobiusInverse X S (u+I*((t/(1-t):ℝ):ℂ)) := by
  have hn : (1-t:ℝ) ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hnc : ((1-t:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have hd := signedPoleRay_den_ne hu ⟨ht.1,ht.2.le⟩
  have hi : (u+I*((t/(1-t):ℝ):ℂ)).im = u.im+t/(1-t) := by
    simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
  have hD : u+I*((t/(1-t):ℝ):ℂ)+I ≠ 0 := by
    intro he
    have h := congrArg Complex.im he
    simp only [Complex.add_im,hi,Complex.I_im,Complex.zero_im] at h
    linarith [div_nonneg ht.1 (sub_nonneg.mpr ht.2.le)]
  unfold signedPoleRay bishopMobiusInverse
  push_cast at hnc hd hD ⊢
  field_simp [hnc,hd,hD,show (1:ℂ)-(t:ℂ) ≠ 0 by exact_mod_cast hn] <;> ring

end
end Mo510489
