import Mo510489.BishopShellNonincidentCuts

/-! Round 6. Compact path clearance excludes infinite descent for any point
of the polygon. Root compatibility provides the actual common anchor.
Candidate proofs, not yet kernel-checked in this environment. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₆ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- Any point of the polygon is connected to an interior anchor by a compact
preconnected subset of the polygon. -/
theorem JordanPolygon.compact_bridge₆ (hp : JordanPolygon P) {p q : Plane}
    (hpP : p ∈ P) (hqP : q ∈ P) :
    ∃ K : Set Plane, IsCompact K ∧ IsPreconnected K ∧ K ⊆ P ∧ p ∈ K ∧ q ∈ K := by
  let := (simplyConnected_of_registered hp.2.2.1).simplyConnectedSpace
  let a : P := ⟨p,hpP⟩
  let b : P := ⟨q,hqP⟩
  let γ : Path a b := PathConnectedSpace.somePath a b
  let f (t : unitInterval) : Plane := (γ t).val
  have hf : Continuous f := continuous_subtype_val.comp γ.continuous
  refine ⟨range f,isCompact_range hf,isPreconnected_range hf,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩; exact (γ t).property
  · exact ⟨0,congrArg Subtype.val γ.source⟩
  · exact ⟨1,congrArg Subtype.val γ.target⟩

/-- Every such bridge crossing from the outward side to a non-outward
point hits the actual cut. The non-outward set need not be connected. -/
theorem OpenCutSide₂.cut_meets_bridge₆ {σ : Curve} (A : OpenCutSide₂ P σ)
    {K : Set Plane} (hK : IsPreconnected K) (hKP : K ⊆ P) {p q : Plane}
    (hpK : p ∈ K) (hqK : q ∈ K) (hpW : p ∈ A.outward) (hqW : q ∉ A.outward) :
    (K ∩ cutInterior σ).Nonempty := by
  by_contra h
  have hsub : K ⊆ P \ cutInterior σ := fun w hw => ⟨hKP hw,fun hcut => h ⟨w,hw,hcut⟩⟩
  exact hqW (preconnected_subset_of_open_partition₂ hK A.outward_open A.other_open A.separated
    A.partition hsub ⟨p,hpK,hpW⟩ hqK)

/-- With one common anchor outside all active sides, the set of active
stops whose outward region contains p is finite. This counts centers, not
merely geometrically distinct curve images. -/
theorem RegularMedialStoppingTree.finite_sides_containing₆
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {p q : Plane} (hpP : p ∈ P) (hqP : q ∈ P)
    (hanchor : ∀ x ∈ activeStopCenters P T.child T.root.val, q ∉ T.actualSide₃ hα hαπ x) :
    {x : T.StopNode | x ∈ activeStopCenters P T.child T.root.val ∧ p ∈ T.actualSide₃ hα hαπ x}.Finite := by
  obtain ⟨K,hK,hconn,hKP,hpK,hqK⟩ := hp.compact_bridge₆ hpP hqP
  obtain ⟨v,hv,hmin⟩ := hK.exists_isMinOn ⟨p,hpK⟩ (continuous_infDist_pt Pᶜ).continuousOn
  let d := clearance P v / 2
  have hd : 0 < d := half_pos (clearance_pos hp.1 hproper (hKP hv))
  have hfin := T.finite_above d hd
  have hinj : InjOn (Subtype.val : T.StopNode → Plane)
      (Subtype.val ⁻¹' ((⋃ n, medialStopLevel T.child T.root.val n) ∩ {z | d ≤ clearance P z})) :=
    Subtype.val_injective.injOn.mono (subset_univ _)
  apply (hfin.preimage hinj).subset
  intro x hx
  change x ∈ activeStopCenters P T.child T.root.val ∧ p ∈ T.actualSide₃ hα hαπ x at hx
  let A := T.activeSignedNode₃ hα hαπ hx.1
  have hpW := hx.2
  have hqW := hanchor x hx.1
  rw [T.actualSide_active₃ hα hαπ hx.1] at hpW hqW
  obtain ⟨w,hwK,hwcut⟩ := (A.chart.toOpenCutSide hα hαπ).cut_meets_bridge₆ hconn hKP hpK hqK hpW hqW
  have hwB := ((T.cuts_spec x).1.2.2.1 A.σ A.σmem).2.2.2.2 hwcut
  have hfloor : d ≤ clearance P x.val := by
    have hle := clearance_le_twice_of_mem_closedBall (ball_subset_closedBall hwB)
    have hm : clearance P v ≤ clearance P w := hmin hwK
    dsimp only [d]
    linarith only [hle,hm]
  obtain ⟨n,hn⟩ := hx.1
  exact ⟨mem_iUnion.mpr ⟨n+1,hn⟩,hfloor⟩

/-- Choose a minimal side (by a finite cardinal rank). The selected point
then lies in a shell, provided it is not on any positive cut. -/
theorem RegularMedialStoppingTree.exists_shell_of_finite_sides₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {p : Plane} (hpavoid : ∀ γ ∈ T.positiveCuts, p ∉ cutInterior γ)
    (hfin : {x : T.StopNode | x ∈ activeStopCenters P T.child T.root.val ∧ p ∈ T.actualSide₃ hα hαπ x}.Finite)
    (hne : ∃ x ∈ activeStopCenters P T.child T.root.val, p ∈ T.actualSide₃ hα hαπ x) :
    ∃ x : T.StopNode, ∃ hx : x ∈ activeStopCenters P T.child T.root.val, p ∈ T.shell₅ hα hαπ hx := by
  classical
  let S := T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap
  let F : Set T.StopNode := {x | x ∈ activeStopCenters P T.child T.root.val ∧ p ∈ T.actualSide₃ hα hαπ x}
  let f : Finset T.StopNode := hfin.toFinset
  let lower (x : T.StopNode) : Finset T.StopNode := f.filter (fun y => S.side y ⊆ S.side x)
  have hmF (x : T.StopNode) : x ∈ f ↔ x ∈ F := hfin.mem_toFinset
  have hFne : F.Nonempty := by obtain ⟨x,hx,hp⟩ := hne; exact ⟨x,hx,hp⟩
  obtain ⟨x,hx,hmin⟩ := Set.exists_min_image F (fun x => (lower x).card) hfin hFne
  have hxa : x ∈ activeStopCenters P T.child T.root.val := hx.1
  refine ⟨x,hxa,?_⟩
  rw [T.shell_eq_actual_sides₅ hα hαπ hxa]
  refine ⟨hx.2,?_⟩
  intro h
  obtain ⟨y,hy⟩ := mem_iUnion.mp h
  let z := y.val
  have hza := T.child_active₅ hxa y.property
  rcases hy with hz|hz
  · have hzF : z ∈ F := ⟨hza,hz⟩
    have hnest := S.nested x hxa z hza y.property
    have hsub : lower z ⊆ lower x := by
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht'.1,ht'.2.trans hnest⟩
    have hnot : x ∉ lower z := by
      intro hmem
      obtain ⟨τ,hτ,_⟩ := T.unique_cut_at_active hza
      have hw : τ (1/2) ∈ cutInterior τ := mem_image_of_mem _ (by norm_num)
      have hxw := S.next x hxa z hza y.property τ hτ hw
      exact disjoint_left.mp (S.self z hza τ hτ) hw ((Finset.mem_filter.mp hmem).2 hxw)
    have hxx : x ∈ lower x := Finset.mem_filter.mpr ⟨(hmF x).mpr hx,subset_rfl⟩
    have hins : insert x (lower z) ⊆ lower x := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hxx
      · exact hsub ht
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hnot] at hcard
    exact (Nat.not_succ_le_self _) (hcard.trans (hmin z hzF))
  · obtain ⟨τ,hτ,hw⟩ := mem_iUnion₂.mp hz
    exact hpavoid τ (mem_iUnion₂.mpr ⟨z,hza,hτ⟩) hw

/-- Root protection already proved in R3 supplies both an anchor and
exclusion of all raw root-cut interiors from the positive sides. -/
theorem RegularMedialStoppingTree.root_guard_all_active₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₆.symm A*t-2*I*(e₆.symm A-e₆.symm T.root.val)) (e₆.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₆.symm A*t-2*I*(e₆.symm A-e₆.symm T.root.val)) (e₆.symm A*I) t I
    ∀ x ∈ activeStopCenters P T.child T.root.val,
      Disjoint (M '' rootLens c ∪ cutUnion (rootLensCuts M c)) (T.actualSide₃ hα hαπ x) := by
  intro c M x hx
  obtain ⟨n,hn⟩ := hx
  exact ((T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap).avoid_all_levels
    (M '' rootLens c ∪ cutUnion (rootLensCuts M c))
    (fun y hy => T.first_root_protection₃ hlo hhi hα hαπ hgap hAB hpair H y hy) n x hn).1

/-- On the actual raw root family, every positive shell lies in the full
remainder. The R4 equality of remainders transfers this to normalized roots. -/
theorem RegularMedialStoppingTree.actual_shell_subset_full_remainder₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₆.symm A*t-2*I*(e₆.symm A-e₆.symm T.root.val)) (e₆.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₆.symm A*t-2*I*(e₆.symm A-e₆.symm T.root.val)) (e₆.symm A*I) t I
    ∀ x : T.StopNode, ∀ hx : x ∈ activeStopCenters P T.child T.root.val,
      T.shell₅ hα hαπ hx ⊆ remainder P (rootLensCuts M c ∪ T.positiveCuts) := by
  intro c M x hx
  have hG := T.root_guard_all_active₆ hlo hhi hα hαπ hgap hAB hpair H x hx
  exact T.shell_subset_remainder₆ hlo hhi hα hαπ hgap hx (rootLensCuts M c)
    (hG.symm.mono_right (fun _ hw => Or.inr hw))

/-- The positive-side part of the true remainder is covered by actual shells.
No infinite descending chain can leave a point unassigned. This does not
assert that points outside all first-generation sides are root-lens points. -/
theorem RegularMedialStoppingTree.positive_remainder_covered₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₆.symm A*t-2*I*(e₆.symm A-e₆.symm T.root.val)) (e₆.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₆.symm A*t-2*I*(e₆.symm A-e₆.symm T.root.val)) (e₆.symm A*I) t I
    ∀ p ∈ remainder P (rootLensCuts M c ∪ T.positiveCuts),
      (∃ x ∈ activeStopCenters P T.child T.root.val, p ∈ T.actualSide₃ hα hαπ x) →
      ∃ x : T.StopNode, ∃ hx : x ∈ activeStopCenters P T.child T.root.val, p ∈ T.shell₅ hα hαπ hx := by
  intro c M p hpR hne
  obtain ⟨q,hq⟩ := H.2.2.2.1
  have hqP : q ∈ P := ball_clearance_subset P T.root.val (H.2.2.1 hq)
  have hanchor (x : T.StopNode) (hx : x ∈ activeStopCenters P T.child T.root.val) :
      q ∉ T.actualSide₃ hα hαπ x := fun hw => disjoint_left.mp
    (T.root_guard_all_active₆ hlo hhi hα hαπ hgap hAB hpair H x hx) (Or.inl hq) hw
  have hfin := T.finite_sides_containing₆ hα hαπ hpR.1 hqP hanchor
  exact T.exists_shell_of_finite_sides₆ hlo hhi hα hαπ hgap
    (fun γ hγ hw => hpR.2 (mem_iUnion₂.mpr ⟨γ,Or.inr hγ,hw⟩)) hfin hne

end
end Mo510489
