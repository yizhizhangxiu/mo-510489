import Mo510489.BishopQuantitativeShell

/-! Round 6. Exclude all positive cuts from the actual shell, not merely
its incident cuts. Candidate proof; no shell connectedness is assumed. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₆ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- The safe pole in the stored chart really belongs to the incoming free
arc. A maximal disk covers it; that disk cannot be in the outgoing branch. -/
theorem ActiveSignedNode₃.pole_in_root_nearArc₆ {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x : T.StopNode} (A : ActiveSignedNode₃ T x)
    (hx : x ∈ activeStopCenters P T.child T.root.val) :
    A.chart.pole ∈ medialNearArc hp x.property.1
      (show T.root.val ∈ medialAxis P \ {x.val} from ⟨T.root.property,Ne.symm x.property.2⟩) hproper := by
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have hs := A.chart.pole_mem
  have hP : A.chart.pole ∈ (⋃ x ∈ medialAxis P, ball x (clearance P x) : Set Plane) :=
    hp.iUnion_medialDisks.symm ▸ hs.2
  obtain ⟨c,hc,hball⟩ := mem_iUnion₂.mp hP
  have hcx : c ≠ x.val := by
    rintro rfl
    exact (mem_ball.mp hball).ne (mem_sphere.mp hs.1)
  let v : ↥(medialAxis P \ {x.val}) := ⟨c,hc,hcx⟩
  have hroot : c ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val := by
    by_contra h
    have hout : OutwardMedialStep P T.root.val x.val c := ⟨v.property,h⟩
    obtain ⟨a,b,_,hab⟩ := T.active_pair₃ hx
    have hbranch := hp.outward_branch_unique₃ hproper x.property.1
      ⟨T.root.property,Ne.symm x.property.2⟩ A.outward hout ⟨a,b,hab⟩
    have hsafe := (T.pole_spec X (medialBranchOf A.z)).2 v hbranch
    apply hsafe
    rw [← A.pole_eq]
    exact ball_subset_closedBall hball
  have hnear := mem_medialNearArc_of_mem_closedBall hp x.property.1 v.property hproper hs.2 hs.1 (ball_subset_closedBall hball)
  have he := (medialNearArc_eq_iff_puncturedMedialComponent hp x.property.1
    (show T.root.val ∈ medialAxis P \ {x.val} from ⟨T.root.property,Ne.symm x.property.2⟩)
    v.property hproper).mpr hroot
  rwa [← he] at hnear

/-- The exact contact image of the stored chart gives an actual bounded gap. -/
theorem SignedGapChart₂.bounded_gap₆ {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {σ : Curve} (L : SignedGapChart₂ hp hproper hx hy α σ) :
    (L.a,L.b) ∈ boundedContactGaps (diskPoleCoordinate x L.pole '' medialContacts P x) := by
  have he : diskPoleCoordinate x L.pole '' medialContacts P x = {L.a,L.b} := by
    change (Complex.re ∘ signedSupportChart x L.pole) '' medialContacts P x = _
    simp only [image_comp,L.contact_image,image_insert_eq,image_singleton,Complex.ofReal_re]
  rw [he]
  refine ⟨by simp,by simp,L.ab,?_⟩
  intro r hr
  simp only [mem_insert_iff,mem_singleton_iff] at hr
  rcases hr with rfl|rfl
  · exact fun h => (lt_irrefl _ h.1)
  · exact fun h => (lt_irrefl _ h.2)

/-- The disk-internal outward region is contained in the larger half-disk
cap used by the original antichain depth comparison theorem. -/
theorem SignedGapChart₂.inner_outward_subset_gapCap₆ {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {σ : Curve} (L : SignedGapChart₂ hp hproper hx hy α σ)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {w : Plane}
    (hw : w ∈ (L.toOpenCutSide hα hαπ).outward) (hb : w ∈ ball x (clearance P x)) :
    w ∈ stopGapCap x L.pole (L.a,L.b) := by
  change w ∈ actualSignedOutward P x y L.pole L.a L.b α at hw
  have hG : 0 < signedSupportPolynomial x L.pole L.a L.b α w := by
    rcases hw with h|h
    · exact h.2
    · exact (h.1.2 hb).elim
  rw [chart_ball_polynomial₂ L.pole_mem.1 hb] at hG
  have hF : 0 < orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w) := by
    by_contra! hn
    exact hG.not_ge (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hn)
  let J := signedSupportChart x L.pole w
  have hJ : 0 < J.im := chart_ball_im₂ L.pole_mem.1 hb
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hαπ⟩
  have hterm : 0 ≤ (L.b-L.a)*(Real.cos α/Real.sin α)*J.im :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr L.ab.le) (div_nonneg hc.le hs.le)) hJ.le
  have hineq : 0 < (J.re-L.a)*(L.b-J.re)-J.im^2 := by
    change 0 < orientedTopBarrier L.a L.b α J at hF
    unfold orientedTopBarrier at hF
    linarith only [hF,hterm]
  change J ∈ ball (((L.a+L.b)/2 : ℝ) : ℂ) ((L.b-L.a)/2) ∧ 0 < J.im
  refine ⟨?_,hJ⟩
  rw [mem_ball,dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) (by linarith [L.ab] : 0 ≤ (L.b-L.a)/2)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  nlinarith only [hineq]

/-- All cuts at a center incomparable to x avoid the WHOLE actual outward
side of x. The two cases use different existing geometric mechanisms. -/
theorem ActiveSignedNode₃.incomparable_cut_disjoint_side₆ {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x y : T.StopNode} (A : ActiveSignedNode₃ T x)
    (hx : x ∈ activeStopCenters P T.child T.root.val)
    (hxy : y.val ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val)
    (hyx : x.val ∈ connectedComponentIn (medialAxis P \ {y.val}) T.root.val)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {τ : Curve} (hτ : τ ∈ T.cuts y) :
    Disjoint (A.chart.toOpenCutSide hα hαπ).outward (cutInterior τ) := by
  have hy' := connectedComponentIn_subset _ _ hxy
  have hx' := connectedComponentIn_subset _ _ hyx
  have hdiff : y.val ∉ connectedComponentIn (medialAxis P \ {x.val}) A.z.val := by
    intro h
    apply A.outward.2
    rw [connectedComponentIn_eq hxy,← connectedComponentIn_eq h]
    exact mem_connectedComponentIn A.z.property
  apply disjoint_left.mpr
  intro w hw hwt
  by_cases hb : w ∈ ball x.val (clearance P x.val)
  · have hcap := A.chart.inner_outward_subset_gapCap₆ hα hαπ hw hb
    have hq := A.pole_in_root_nearArc₆ hx
    have hq' : A.chart.pole ∈ medialNearArc hp x.property.1 hy' hproper :=
      ((medialNearArc_eq_iff_puncturedMedialComponent hp x.property.1
        (show T.root.val ∈ medialAxis P \ {x.val} from ⟨T.root.property,Ne.symm x.property.2⟩) hy' hproper).mpr hxy) ▸ hq
    obtain ⟨_,s,hs,f,hF,hf⟩ := T.cuts_spec y
    rw [hF] at hτ
    obtain ⟨j,rfl⟩ := hτ
    have hs' : s ∈ medialNearArc hp y.property.1 hx' hproper :=
      ((medialNearArc_eq_iff_puncturedMedialComponent hp y.property.1
        (show T.root.val ∈ medialAxis P \ {y.val} from ⟨T.root.property,Ne.symm y.property.2⟩) hx' hproper).mpr hyx) ▸ hs
    exact disjoint_left.mp (disjoint_stopGapCaps_of_mutual_nearArcs hp x.property.1 y.property.1
      (Ne.symm hy'.2) hproper hq' hs' A.chart.bounded_gap₆ j.property) hcap ((hf j).1 hwt)
  · have hτB := ((T.cuts_spec y).1.2.2.1 τ hτ).2.2.2.2 hwt
    have hwY := hp.outer_medialDisk_subset_spokeComponent x.property.1 hy' hproper ⟨hτB,hb⟩
    change w ∈ actualSignedOutward P x.val A.z.val A.chart.pole A.chart.a A.chart.b α at hw
    rcases hw with h|h
    · exact hb h.1.2
    · exact disjoint_left.mp (hp.spokeComponents_disjoint_of_medial₂ hproper x.property.1 A.z.property hy' hdiff) h.2 hwY

/-- Incomparable actual outward sides are disjoint, not only their cuts.
A connected side meeting the other would be contained in it, which is
inconsistent with accumulation on its own disjoint cut. -/
theorem RegularMedialStoppingTree.incomparable_sides_disjoint₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x y : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val)
    (hy : y ∈ activeStopCenters P T.child T.root.val)
    (hxy : y.val ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val)
    (hyx : x.val ∈ connectedComponentIn (medialAxis P \ {y.val}) T.root.val) :
    Disjoint (T.actualSide₃ hα hαπ x) (T.actualSide₃ hα hαπ y) := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let B := T.activeSignedNode₃ hα hαπ hy
  let U := A.chart.toOpenCutSide hα hαπ
  let V := B.chart.toOpenCutSide hα hαπ
  rw [T.actualSide_active₃ hα hαπ hx,T.actualSide_active₃ hα hαπ hy]
  change Disjoint U.outward V.outward
  have hUV : Disjoint U.outward (cutInterior B.σ) := A.incomparable_cut_disjoint_side₆ hx hxy hyx hα hαπ B.σmem
  have hVU : Disjoint V.outward (cutInterior A.σ) := B.incomparable_cut_disjoint_side₆ hy hyx hxy hα hαπ A.σmem
  have hcuts : Disjoint (cutInterior A.σ) (cutInterior B.σ) :=
    disjoint_cuts_of_directed_medialStopFamilies hp T.root.property x.property y.property hproper
      (Ne.symm (connectedComponentIn_subset _ _ hxy).2) hxy hyx (T.cuts_spec x) (T.cuts_spec y) A.σ A.σmem B.σ B.σmem
  have hsub : V.outward ⊆ P \ cutInterior A.σ := by
    intro w hw
    have hP : w ∈ P \ cutInterior B.σ := V.partition ▸ Or.inl hw
    exact ⟨hP.1,fun h => disjoint_left.mp hVU hw h⟩
  apply disjoint_left.mpr
  intro w hwU hwV
  have hnest := preconnected_subset_of_open_partition₂ V.outward_connected U.outward_open U.other_open
    U.separated U.partition hsub ⟨w,hwV,hwU⟩
  have hpB : B.σ (1/2) ∈ cutInterior B.σ := mem_image_of_mem _ (by norm_num)
  have hcl := closure_mono hnest (V.accumulates hpB)
  have hBcut := ((T.cuts_spec y).1.2.2.1 B.σ B.σmem).1
  have hpP : B.σ (1/2) ∈ P := hBcut.2.2.2.2 (by norm_num)
  have hpart : B.σ (1/2) ∈ U.outward ∪ U.other := U.partition.symm ▸
    ⟨hpP,fun h => disjoint_left.mp hcuts h hpB⟩
  have hpV : B.σ (1/2) ∈ U.other := hpart.elim (fun h => (disjoint_left.mp hUV h hpB).elim) id
  exact disjoint_left.mp (disjoint_open_of_disjoint_closure_side U.other_open U.separated) hcl hpV

/-- Finite child index and the exact open-side representation imply that
each shell is open. This alone does not imply connectedness. -/
theorem RegularMedialStoppingTree.shell_open₆ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) : IsOpen (T.shell₅ hα hαπ hx) := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let J := {y : T.StopNode // y.val ∈ T.child x.val}
  let B (y : J) := T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)
  have hinj : Function.Injective (fun y : J => y.val.val) := fun u v h => Subtype.ext (Subtype.ext h)
  let : Finite ↥(T.child x.val) := ((T.child_spec ⟨x.val,x.property.1⟩).1).to_subtype
  let : Finite J := Finite.of_injective (fun y : J => (⟨y.val.val,y.property⟩ : T.child x.val))
    (fun u v h => hinj (by simpa using congrArg Subtype.val h))
  change IsOpen ((A.chart.toOpenCutSide hα hαπ).shell₅ (fun y : J => (B y).chart.toOpenCutSide hα hαπ))
  rw [OpenCutSide₂.shell_eq_inter₅]
  exact (A.chart.toOpenCutSide hα hαπ).outward_open.inter
    (isOpen_iInter_of_finite (fun y => ((B y).chart.toOpenCutSide hα hαπ).other_open))

/-- Strengthen the level dichotomy: retain the first child, rather than
forgetting it when propagating containment through a chain. -/
theorem StopSideCertificate.later_level_first_child₆ {T : RegularMedialStoppingTree hp hproper lo hi α}
    (S : StopSideCertificate T) {n : ℕ} {x : T.StopNode}
    (hx : x.val ∈ medialStopLevel T.child T.root.val (n+1)) :
    ∀ k : ℕ, ∀ y : T.StopNode, y.val ∈ medialStopLevel T.child T.root.val (n+k+1) →
      x = y ∨
      (∃ z : T.StopNode, z.val ∈ T.child x.val ∧
        (∀ γ ∈ T.cuts y, cutInterior γ ⊆ S.side z ∪ cutUnion (T.cuts z)) ∧ S.side y ⊆ S.side z) ∨
      (y.val ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val ∧
       x.val ∈ connectedComponentIn (medialAxis P \ {y.val}) T.root.val) := by
  have hxa : x ∈ activeStopCenters P T.child T.root.val := ⟨n,hx⟩
  intro k
  induction k with
  | zero =>
    intro y hy
    have hy' : y.val ∈ medialStopLevel T.child T.root.val (n+1) := by simpa using hy
    by_cases he : x = y
    · exact Or.inl he
    · have hne : x.val ≠ y.val := fun h => he (Subtype.ext h)
      have hanti := (T.level_spec (n+1)).2.2
      exact Or.inr (Or.inr ⟨hanti x.val hx y.val hy' hne,hanti y.val hy' x.val hx hne.symm⟩)
  | succ k ih =>
    intro y hy
    have hy' : y.val ∈ medialStopLevel T.child T.root.val ((n+k+1)+1) := by
      rw [show (n+k+1)+1 = n+(k+1)+1 by omega]
      exact hy
    obtain ⟨p,hp₀,hpy⟩ := mem_iUnion₂.mp hy'
    let v : T.StopNode := ⟨p,T.positive_level_mem_punctured hp₀⟩
    have hva : v ∈ activeStopCenters P T.child T.root.val := ⟨n+k,hp₀⟩
    have hya : y ∈ activeStopCenters P T.child T.root.val := ⟨n+k+1,hy'⟩
    have hstep := ((T.child_spec ⟨v.val,v.property.1⟩).2.1 y.val hpy).1
    rcases ih v hp₀ with he | ⟨z,hz,hcut,hside⟩ | hinc
    · refine Or.inr (Or.inl ⟨y,?_,?_,subset_rfl⟩)
      · rw [he]; exact hpy
      · intro γ hγ w hw
        exact Or.inr (mem_iUnion₂.mpr ⟨γ,hγ,hw⟩)
    · exact Or.inr (Or.inl ⟨z,hz,fun γ hγ w hw => Or.inl (hside (S.next v hva y hya hpy γ hγ hw)),
        (S.nested v hva y hya hpy).trans hside⟩)
    · exact Or.inr (Or.inr (incomparable_stays_incomparable_of_outward_step hp
        T.root.property x.property.1 v.property.1 hinc.2 hinc.1 hstep))

/-- The actual shell contains no positive cut of ANY level. -/
theorem RegularMedialStoppingTree.shell_avoids_positiveCuts₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    ∀ γ ∈ T.positiveCuts, Disjoint (T.shell₅ hα hαπ hx) (cutInterior γ) := by
  let S := T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap
  let A := T.activeSignedNode₃ hα hαπ hx
  have hshell := T.shell_eq_actual_sides₅ hα hαπ hx
  have hsub : T.shell₅ hα hαπ hx ⊆ S.side x := by rw [hshell]; exact sdiff_subset
  have hchild (z : T.StopNode) (hz : z.val ∈ T.child x.val) :
      Disjoint (T.shell₅ hα hαπ hx) (S.side z ∪ cutUnion (T.cuts z)) := by
    rw [hshell]
    apply disjoint_left.mpr
    intro w hw hwz
    exact hw.2 (mem_iUnion.mpr ⟨⟨z,hz⟩,hwz⟩)
  intro γ hγ
  obtain ⟨y,hy,hγy⟩ := mem_iUnion₂.mp hγ
  have hxmem := hx
  obtain ⟨n,hn⟩ := hx
  have hymem := hy
  obtain ⟨m,hm⟩ := hy
  have hself (he : x = y) : Disjoint (T.shell₅ hα hαπ hxmem) (cutInterior γ) := by
    have hγx : γ ∈ T.cuts x := he.symm ▸ hγy
    exact (S.self x hxmem γ hγx).symm.mono_left hsub
  have hinc (hxy : y.val ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val)
      (hyx : x.val ∈ connectedComponentIn (medialAxis P \ {y.val}) T.root.val) :
      Disjoint (T.shell₅ hα hαπ hxmem) (cutInterior γ) := by
    apply (A.incomparable_cut_disjoint_side₆ hxmem hxy hyx hα hαπ hγy).mono_left
    intro w hw
    have hh := hsub hw
    change w ∈ T.actualSide₃ hα hαπ x at hh
    rw [T.actualSide_active₃ hα hαπ hxmem] at hh
    exact hh
  rcases le_total n m with hnm|hmn
  · let k := m-n
    have he : n+k = m := by dsimp [k]; omega
    have hm' : y.val ∈ medialStopLevel T.child T.root.val (n+k+1) := by rwa [he]
    rcases S.later_level_first_child₆ hn k y hm' with h|⟨z,hz,hcut,_⟩|h
    · exact hself h
    · exact (hchild z hz).mono_right (hcut γ hγy)
    · exact hinc h.1 h.2
  · let k := n-m
    have he : m+k = n := by dsimp [k]; omega
    have hn' : x.val ∈ medialStopLevel T.child T.root.val (m+k+1) := by rwa [he]
    rcases S.later_level_cases hm k x hn' with h|h|h
    · exact hself h.symm
    · exact (S.self y hymem γ hγy).symm.mono_left (hsub.trans h.2)
    · exact hinc h.2 h.1

/-- An exact shell-to-remainder inclusion, given root-cut protection. No
additional assumption on positive cuts or connectedness is needed. -/
theorem RegularMedialStoppingTree.shell_subset_remainder₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) (Rroot : Set Curve)
    (hroot : Disjoint (T.actualSide₃ hα hαπ x) (cutUnion Rroot)) :
    T.shell₅ hα hαπ hx ⊆ remainder P (Rroot ∪ T.positiveCuts) := by
  have hsub : T.shell₅ hα hαπ hx ⊆ T.actualSide₃ hα hαπ x := by
    rw [T.shell_eq_actual_sides₅ hα hαπ hx]; exact sdiff_subset
  intro w hw
  have hs := hsub hw
  rw [T.actualSide_active₃ hα hαπ hx] at hs
  have hP : w ∈ P \ cutInterior (T.activeSignedNode₃ hα hαπ hx).σ :=
    ((T.activeSignedNode₃ hα hαπ hx).chart.toOpenCutSide hα hαπ).partition ▸ Or.inl hs
  refine ⟨hP.1,?_⟩
  intro h
  obtain ⟨γ,hγ,hwγ⟩ := mem_iUnion₂.mp h
  rcases hγ with hγ|hγ
  · exact disjoint_left.mp hroot (hsub hw) (mem_iUnion₂.mpr ⟨γ,hγ,hwγ⟩)
  · exact disjoint_left.mp (T.shell_avoids_positiveCuts₆ hlo hhi hα hαπ hgap hx γ hγ) hw hwγ

/-- Consequently the true component is the component IN the whole shell,
without any intersection with the ambient remainder. -/
theorem RegularMedialStoppingTree.component_eq_shell_component₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) (Rroot : Set Curve)
    (hroot : Disjoint (T.actualSide₃ hα hαπ x) (cutUnion Rroot)) {w : Plane} (hw : w ∈ T.shell₅ hα hαπ hx) :
    connectedComponentIn (remainder P (Rroot ∪ T.positiveCuts)) w =
      connectedComponentIn (T.shell₅ hα hαπ hx) w := by
  have hsub := T.shell_subset_remainder₆ hlo hhi hα hαπ hgap hx Rroot hroot
  rw [T.component_eq_remainder_shell₅ hα hαπ hx Rroot (hsub hw) hw,inter_eq_right.mpr hsub]

end
end Mo510489
