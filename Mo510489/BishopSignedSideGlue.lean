import Mo510489.BishopRootRatioExplicit

/-! # Actual signed cap, seam gluing, and the one-sided nesting criterion.
Only the outward side must be connected. The other side is an open
complement; no assertion that it is connected is needed.
Uncompiled candidate proof module. -/
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1000000

private noncomputable abbrev e₂ := Complex.orthonormalBasisOneI.repr

/-- Polynomial clearing of the physical Möbius denominator. -/
theorem physicalTopBarrier_eq_mul {x s z : ℂ} (a b α : ℝ) (hz : z ≠ s) :
    physicalTopBarrier x s a b α z = normSq (z-s)*orientedTopBarrier a b α (bishopMobius x s z) := by
  let d := z-s
  let n := -I*((z-x)+(s-x))
  have hd : normSq d ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)).ne'
  have hJ : bishopMobius x s z = n/d := by
    simp only [bishopMobius,n,d,div_eq_mul_inv,mul_assoc]
  have hre : normSq d*(n/d).re = (n*conj d).re := by
    simp only [Complex.div_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    field_simp [hd] <;> ring
  have him : normSq d*(n/d).im = (n*conj d).im := by
    simp only [Complex.div_im,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    field_simp [hd] <;> ring
  have hn : normSq d*normSq (n/d) = normSq n := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_div]
    have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
    field_simp [hdn] <;> ring
  rw [hJ]
  unfold physicalTopBarrier orientedTopBarrier
  change -normSq n+(a+b)*(n*conj d).re-a*b*normSq d-
    (b-a)*(Real.cos α/Real.sin α)*(n*conj d).im = _
  rw [← hre,← him,← hn,Complex.normSq_apply (n/d)]
  ring

theorem physicalTopBarrier_pole_neg {x s : ℂ} (hs : s ≠ x) (a b α : ℝ) :
    physicalTopBarrier x s a b α s < 0 := by
  have hn : -I*((s-x)+(s-x)) ≠ 0 := by
    apply mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    rw [show (s-x)+(s-x) = 2*(s-x) by ring]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs)
  simpa [physicalTopBarrier] using neg_neg_of_pos (Complex.normSq_pos.mpr hn)

/-- On the upper half-plane the zero set is the whole cut, not merely a
superset of it. -/
theorem orientedTopBarrier_zero_iff_arc {a b α : ℝ} {w : ℂ}
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2) (hw : 0 < w.im) :
    orientedTopBarrier a b α w = 0 ↔ w ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1 := by
  constructor
  · intro h
    apply (mem_halfPlaneBentArc_image_iff hab hα hαπ).mpr
    refine ⟨hw,?_⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
    have hwb : w ≠ (b:ℂ) := fun he => hw.ne' (by rw [he,Complex.ofReal_im])
    have hd := Complex.normSq_pos.mpr (sub_ne_zero.mpr hwb.symm)
    rw [branchRatio_im,branchRatio_re,← mul_div_assoc,← mul_div_assoc]
    apply congrArg (fun u : ℝ => u / normSq ((b:ℂ)-w))
    unfold orientedTopBarrier at h
    field_simp [hs.ne'] at h
    nlinarith only [h]
  · rintro ⟨t,ht,rfl⟩
    exact orientedTopBarrier_on_arc hab hα hαπ t

theorem slit_open₂ {P : Set Plane} (hp : JordanPolygon P) (x : Plane) :
    IsOpen (P \ medialSpokes P x) := by
  obtain ⟨k,v,_,_,hF,_,_⟩ := hp.exists_indexed_frontier
  have hfin := (medialContacts_finite_of_indexed_frontier hp.1 hF x).1
  have hc : IsClosed (medialSpokes P x) := by
    apply (hfin.isCompact_biUnion fun b _ => ?_).isClosed
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (lipschitzWith_lineMap (𝕜 := ℝ) x b).continuous
  exact hp.1.sdiff hc

theorem outside_disk_mem_slit₂ {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ)
    {x w : Plane} (hw : w ∈ P \ ball x (clearance P x)) : w ∈ P \ medialSpokes P x := by
  refine ⟨hw.1,fun h => hw.2 ?_⟩
  exact ball_clearance_subset_of_mem_medialSpokes hp.1 h
    (mem_ball_self (clearance_pos hp.1 hproper hw.1))

/-- The complement of a component in an open locally connected set is open.
The proof uses a union of all remaining open components. -/
theorem isOpen_sdiff_component₂ {U : Set Plane} (hU : IsOpen U) (y : Plane) :
    IsOpen (U \ connectedComponentIn U y) := by
  have he : U \ connectedComponentIn U y =
      ⋃ z ∈ U \ connectedComponentIn U y, connectedComponentIn U z := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion₂.mpr ⟨z,hz,mem_connectedComponentIn hz.1⟩
    · intro hz
      obtain ⟨v,hv,hvz⟩ := mem_iUnion₂.mp hz
      refine ⟨connectedComponentIn_subset _ _ hvz,fun hz' => hv.2 ?_⟩
      rw [connectedComponentIn_eq hz',← connectedComponentIn_eq hvz]
      exact mem_connectedComponentIn hv.1
  rw [he]
  exact isOpen_biUnion fun _ _ => hU.connectedComponentIn

/-- Explicit glued sets. The outward cap uses the chosen spoke component;
no assumption is made that the remaining region is connected. -/
def signedOutwardGlue (P D E : Set Plane) (G : Plane → ℝ) : Set Plane :=
    (P ∩ D ∩ {w | 0 < G w}) ∪ ((P \ D) ∩ E)

def signedOtherGlue (P D U E : Set Plane) (G : Plane → ℝ) : Set Plane :=
    (P ∩ D ∩ {w | G w < 0}) ∪ ((P \ D) ∩ (U \ E))

/-- Gluing is exact relative to the cut complement. In particular the
non-outward region is OPEN, not just the complement of an open set. -/
theorem signedGlue_open_partition {P D U K : Set Plane} (hP : IsOpen P) (hD : IsOpen D)
    (hU : IsOpen U) (hDU : P \ D ⊆ U) (y : Plane) {G : Plane → ℝ} (hG : Continuous G)
    (hzero : ∀ w ∈ P ∩ D, G w = 0 ↔ w ∈ K) (hK : K ⊆ D)
    (hseam : ∀ w ∈ P ∩ frontier D,
      (w ∈ connectedComponentIn U y → 0 < G w) ∧
      (w ∉ connectedComponentIn U y → G w < 0)) :
    let E := connectedComponentIn U y
    let W := signedOutwardGlue P D E G
    let V := signedOtherGlue P D U E G
    IsOpen W ∧ IsOpen V ∧ Disjoint W V ∧ W ∪ V = P \ K := by
  intro E W V
  have hE : IsOpen E := hU.connectedComponentIn
  have hE' : IsOpen (U \ E) := isOpen_sdiff_component₂ hU y
  have hW : IsOpen W := isOpen_glued_side hP hD hE hG (fun w hw he => (hseam w hw).1 he)
  have hV : IsOpen V := by
    change IsOpen ((P ∩ D ∩ {w | G w < 0}) ∪ ((P \ D) ∩ (U \ E)))
    have h := isOpen_glued_side hP hD hE' hG.neg (fun w hw he => neg_pos.mpr ((hseam w hw).2 he.2))
    simpa only [Pi.neg_apply,neg_pos] using h
  refine ⟨hW,hV,?_,?_⟩
  · apply disjoint_left.mpr
    intro w hw hv
    rcases hw with hw|hw <;> rcases hv with hv|hv
    · have hpos : 0 < G w := hw.2
      have hneg : G w < 0 := hv.2
      exact (not_lt_of_ge hpos.le) hneg
    · exact hv.1.2 hw.1.2
    · exact hw.1.2 hv.1.2
    · exact hv.2.2 hw.2
  · ext w
    constructor
    · rintro (hw|hw)
      · rcases hw with hw|hw
        · exact ⟨hw.1.1,fun h => hw.2.ne' ((hzero w hw.1).mpr h)⟩
        · exact ⟨hw.1.1,fun h => hw.1.2 (hK h)⟩
      · rcases hw with hw|hw
        · exact ⟨hw.1.1,fun h => hw.2.ne ((hzero w hw.1).mpr h)⟩
        · exact ⟨hw.1.1,fun h => hw.1.2 (hK h)⟩
    · intro hw
      by_cases hd : w ∈ D
      · have hn : G w ≠ 0 := fun h => hw.2 ((hzero w ⟨hw.1,hd⟩).mp h)
        rcases lt_or_gt_of_ne hn with h|h
        · exact Or.inr (Or.inl ⟨⟨hw.1,hd⟩,h⟩)
        · exact Or.inl (Or.inl ⟨⟨hw.1,hd⟩,h⟩)
      · by_cases he : w ∈ E
        · exact Or.inl (Or.inr ⟨⟨hw.1,hd⟩,he⟩)
        · exact Or.inr (Or.inr ⟨⟨hw.1,hd⟩,hDU ⟨hw.1,hd⟩,he⟩)

/-- Any connected subset of an open partition that meets one side stays
in that side. The other side need not be connected. -/
theorem preconnected_subset_of_open_partition₂ {A W V R : Set Plane}
    (hA : IsPreconnected A) (hW : IsOpen W) (hV : IsOpen V) (hdis : Disjoint W V)
    (hpart : W ∪ V = R) (hAR : A ⊆ R) (hmeet : (A ∩ W).Nonempty) : A ⊆ W := by
  have hcl := disjoint_open_of_disjoint_closure_side hV hdis
  apply hA.subset_of_closure_inter_subset hW hmeet
  intro z hz
  have hzR := hAR hz.2
  rw [← hpart] at hzR
  exact hzR.elim id (fun h => (disjoint_left.mp hcl hz.1 h).elim)

/-- Accessibility from a connected anchor implies preconnectedness of the
whole side. Paths may be replaced by any preconnected witnesses. -/
theorem preconnected_of_accessible_anchor₂ {W N : Set Plane} (hN : IsPreconnected N)
    (hne : N.Nonempty) (hNW : N ⊆ W)
    (hacc : ∀ w ∈ W, ∃ C : Set Plane, IsPreconnected C ∧ C ⊆ W ∧ w ∈ C ∧ (C ∩ N).Nonempty) :
    IsPreconnected W := by
  obtain ⟨p,hp⟩ := hne
  have he : W = connectedComponentIn W p := by
    apply subset_antisymm _ (connectedComponentIn_subset _ _)
    intro w hw
    obtain ⟨C,hC,hCW,hwC,v,hvC,hvN⟩ := hacc w hw
    have hv := hN.subset_connectedComponentIn hp hNW hvN
    have hw' := hC.subset_connectedComponentIn hvC hCW hwC
    rwa [← connectedComponentIn_eq hv] at hw'
  rw [he]
  exact isPreconnected_connectedComponentIn

/-- Outward side as an actual component: only the first side is required
 to be preconnected. -/
theorem component_eq_of_open_partition₂ {W V R : Set Plane} (hW : IsOpen W) (hV : IsOpen V)
    (hdis : Disjoint W V) (hpart : W ∪ V = R) (hconn : IsPreconnected W) {p : Plane} (hp : p ∈ W) :
    connectedComponentIn R p = W := by
  have hWR : W ⊆ R := fun _ hw => hpart ▸ Or.inl hw
  have hpR := hWR hp
  apply subset_antisymm _ (hconn.subset_connectedComponentIn hp hWR)
  exact preconnected_subset_of_open_partition₂ isPreconnected_connectedComponentIn hW hV hdis hpart
    (connectedComponentIn_subset _ _) ⟨p,mem_connectedComponentIn hpR,hp⟩

/-- The actual outward set of a cut, with only the topology needed to
propagate nesting. `other` is not required to be connected. -/
structure OpenCutSide₂ (P : Set Plane) (σ : Curve) where
  outward : Set Plane
  other : Set Plane
  outward_open : IsOpen outward
  other_open : IsOpen other
  separated : Disjoint outward other
  partition : outward ∪ other = P \ cutInterior σ
  outward_connected : IsPreconnected outward
  accumulates : cutInterior σ ⊆ closure outward

theorem OpenCutSide₂.self_disjoint {P : Set Plane} {σ : Curve} (S : OpenCutSide₂ P σ) :
    Disjoint (cutInterior σ) S.outward := by
  apply disjoint_left.mpr
  intro w hw hW
  have h : w ∈ P \ cutInterior σ := S.partition ▸ Or.inl hW
  exact h.2 hw

/-- A SINGLE connected bridge from the parent's cut to the child's other
side is enough. This removes the earlier requirement to identify and prove
connectedness of the entire root-facing region. -/
theorem OpenCutSide₂.nested_of_bridge {P : Set Plane} {σ τ : Curve}
    (A : OpenCutSide₂ P σ) (B : OpenCutSide₂ P τ) (hσ : IsCrosscut P σ)
    (hnext : cutInterior τ ⊆ A.outward) {C : Set Plane}
    (hC : IsPreconnected C) (hCR : C ⊆ P \ cutInterior τ)
    (hp : (C ∩ cutInterior σ).Nonempty) (hq : (C ∩ B.other).Nonempty)
    (hτne : (cutInterior τ).Nonempty) : B.outward ⊆ A.outward := by
  have hCother := preconnected_subset_of_open_partition₂ hC B.other_open B.outward_open B.separated.symm
    (union_comm _ _ |>.trans B.partition) hCR hq
  obtain ⟨p,hpC,hpσ⟩ := hp
  have hσR : cutInterior σ ⊆ P \ cutInterior τ := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact ⟨hσ.2.2.2.2 ht,fun hh => disjoint_left.mp A.self_disjoint (mem_image_of_mem _ ht) (hnext hh)⟩
  have hσconn : IsPreconnected (cutInterior σ) :=
    isPreconnected_Ioo.image _ (hσ.1.mono Ioo_subset_Icc_self)
  have hσother := preconnected_subset_of_open_partition₂ hσconn B.other_open B.outward_open B.separated.symm
    (union_comm _ _ |>.trans B.partition) hσR ⟨p,hpσ,hCother hpC⟩
  have hBR : B.outward ⊆ P \ cutInterior σ := by
    intro z hz
    have h : z ∈ P \ cutInterior τ := B.partition ▸ Or.inl hz
    exact ⟨h.1,fun hh => disjoint_left.mp B.separated hz (hσother hh)⟩
  obtain ⟨w,hw⟩ := hτne
  obtain ⟨v,hvA,hvB⟩ := (mem_closure_iff_nhds.mp (B.accumulates hw)) _
    (A.outward_open.mem_nhds (hnext hw))
  exact preconnected_subset_of_open_partition₂ B.outward_connected A.outward_open A.other_open A.separated
    A.partition hBR ⟨v,hvB,hvA⟩

/-- The two-contact geometry is not needed for the exterior path: any
exterior point in the selected spoke component reaches the corresponding
free arc without entering the open support disk. -/
theorem JordanPolygon.exterior_spoke_access₂ {P : Set Plane} (hp : JordanPolygon P)
    {x y w : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hw : w ∈ P \ ball x (clearance P x))
    (hE : w ∈ connectedComponentIn (P \ medialSpokes P x) y) :
    ∃ C : Set Plane, IsPreconnected C ∧
      C ⊆ (P \ ball x (clearance P x)) ∩ connectedComponentIn (P \ medialSpokes P x) y ∧
      w ∈ C ∧ (C ∩ medialNearArc hp hx hy hproper).Nonempty := by
  let := (simplyConnected_of_registered hp.2.2.1).simplyConnectedSpace
  let p : P := ⟨w,hw.1⟩
  let q : P := ⟨x,hx.1⟩
  let γ : Path p q := PathConnectedSpace.somePath p q
  let f (t : ℝ) : Plane := (γ (projIcc 0 1 zero_le_one t)).val
  have hf : Continuous f := continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)
  have h₀ : f 0 = w := by
    dsimp only [f]
    rw [show projIcc (0:ℝ) 1 zero_le_one 0 = 0 from projIcc_left _,γ.source]
  have h₁ : f 1 = x := by
    dsimp only [f]
    rw [show projIcc (0:ℝ) 1 zero_le_one 1 = 1 from projIcc_right _,γ.target]
  have hP : MapsTo f (Icc 0 1) P := fun t _ => (γ (projIcc 0 1 zero_le_one t)).property
  obtain ⟨t,ht,htS,htE,hbefore⟩ := first_supportCircle_hit_in_spokeComponent hp.1
    (clearance_pos hp.1 hproper hx.1) hf hP (by rw [h₀]; exact le_of_not_gt hw.2) h₁
  let C := f '' Icc 0 t
  have hconn : IsPreconnected C := isPreconnected_Icc.image _ hf.continuousOn
  have hwC : w ∈ C := ⟨0,left_mem_Icc.mpr ht.1,h₀⟩
  have htC : f t ∈ C := mem_image_of_mem _ (right_mem_Icc.mpr ht.1)
  have hCD : C ⊆ P \ ball x (clearance P x) := by
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨hP ⟨hs.1,hs.2.trans ht.2⟩,?_⟩
    rcases lt_or_eq_of_le hs.2 with h|rfl
    · exact fun hb => (hbefore s ⟨hs.1,h⟩).not_ge (mem_ball.mp hb).le
    · exact fun hb => (mem_ball.mp hb).ne (mem_sphere.mp htS.1)
  have hCU : C ⊆ P \ medialSpokes P x := fun _ hz => outside_disk_mem_slit₂ hp hproper (hCD hz)
  have hCE : C ⊆ connectedComponentIn (P \ medialSpokes P x) y := by
    rw [connectedComponentIn_eq hE]
    exact hconn.subset_connectedComponentIn hwC hCU
  exact ⟨C,hconn,(fun _ hz => ⟨hCD hz,hCE hz⟩),hwC,
    ⟨f t,htC,(hp.mem_medialNearArc_iff_spokeComponent hx hy hproper htS).mpr (hCE htC)⟩⟩

end
end Mo510489
