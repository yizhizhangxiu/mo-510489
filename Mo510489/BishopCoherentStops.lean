import Mo510489.BishopBranchFirstHit

/-! # Coherent first angular stops on shared medial-tree prefixes -/

namespace Mo510489

open Set Metric Filter SimpleGraph
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane Curve IsCrosscut)

noncomputable section

/-- Test the actual angular value on the image of a rooted path prefix through `z`.
Only points of the punctured medial axis enter the angular test. -/
def FirstAngleOnMedialTrace {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    (H : Set Plane) (z : ↥(medialAxis P \ {x})) : Prop :=
  z.val ∈ H ∧ rootFarArcSineMax hp hx hproper q z = κ ∧
    ∀ w : ↥(medialAxis P \ {x}), w.val ∈ H → w ≠ z → rootFarArcSineMax hp hx hproper q w < κ

/-- The intrinsic stopping set based at `start` tests every strict predecessor
that separates the base point from the candidate in the punctured medial axis. -/
def medialFirstAngleCenters {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ) (start : Plane) :
    Set ↥(medialAxis P \ {x}) :=
  {z | rootFarArcSineMax hp hx hproper q z = κ ∧
    ∀ w : ↥(medialAxis P \ {x}), w ≠ z →
      z.val ∉ connectedComponentIn (medialAxis P \ {w.val}) start →
      rootFarArcSineMax hp hx hproper q w < κ}

/-- Two distinct first stops cannot be strict separating predecessors of one
another. After removing either center, the other stays on the base-point side. -/
theorem distinct_firstAngleCenters_on_base_side {P : Set Plane} {hp : JordanPolygon P} {x : Plane}
    {hx : x ∈ medialAxis P} {hproper : P ≠ univ} {q : ℂ} {κ : ℝ} {start : Plane}
    {z w : ↥(medialAxis P \ {x})} (hz : z ∈ medialFirstAngleCenters hp hx hproper q κ start)
    (hw : w ∈ medialFirstAngleCenters hp hx hproper q κ start) (hne : z ≠ w) :
    z.val ∈ connectedComponentIn (medialAxis P \ {w.val}) start ∧
      w.val ∈ connectedComponentIn (medialAxis P \ {z.val}) start := by
  constructor
  · by_contra hs
    exact (hz.2 w hne.symm hs).ne hw.1
  · by_contra hs
    exact (hw.2 z hne hs).ne hz.1

/-- Every connected prefix joining the base point to the candidate contains all
strict separating predecessors, even if the parameterization backtracks. -/
theorem FirstAngleOnMedialTrace.mem_centers {P : Set Plane} {hp : JordanPolygon P} {x : Plane}
    {hx : x ∈ medialAxis P} {hproper : P ≠ univ} {q : ℂ} {κ : ℝ} {H : Set Plane}
    {z : ↥(medialAxis P \ {x})} (h : FirstAngleOnMedialTrace hp hx hproper q κ H z)
    {start : Plane} (hs : start ∈ H) (hconn : IsPreconnected H) (hmed : H ⊆ medialAxis P) :
    z ∈ medialFirstAngleCenters hp hx hproper q κ start := by
  refine ⟨h.2.1, fun w hw hsep => h.2.2 w ?_ hw⟩
  by_contra hwH
  apply hsep
  have hsub : H ⊆ medialAxis P \ {w.val} := fun a ha =>
    ⟨hmed ha, fun (he : a = w.val) => hwH (he ▸ ha)⟩
  exact hconn.subset_connectedComponentIn hs hsub h.1

/-- Prefixes with identical images give identical first hits under any
reparameterization injective on its closed prefix. -/
theorem firstAngleOnTrace_image_iff {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    (f : ℝ → ↥(medialAxis P \ {x})) {a t : ℝ} (hat : a ≤ t) (hf : InjOn f (Icc a t)) :
    FirstAngleOnMedialTrace hp hx hproper q κ ((fun s => (f s).val) '' Icc a t) (f t) ↔
      rootFarArcSineMax hp hx hproper q (f t) = κ ∧
        ∀ s ∈ Ico a t, rootFarArcSineMax hp hx hproper q (f s) < κ := by
  constructor
  · intro h
    refine ⟨h.2.1, fun s hs => h.2.2 (f s) ⟨s, ⟨hs.1,hs.2.le⟩, rfl⟩ ?_⟩
    exact fun he => hs.2.ne (hf ⟨hs.1,hs.2.le⟩ ⟨hat,le_rfl⟩ he)
  · rintro ⟨he,hbefore⟩
    refine ⟨⟨t, ⟨hat,le_rfl⟩, rfl⟩, he, ?_⟩
    rintro w ⟨s,hs,hsw⟩ hne
    have hfw : f s = w := Subtype.ext hsw
    rw [← hfw]
    exact hbefore s ⟨hs.1,lt_of_le_of_ne hs.2 (fun hst => hne (hst ▸ hfw.symm))⟩

/-- A common endpoint reached along two injective parameterizations of the same
prefix is a first angular hit for both parameterizations or for neither. -/
theorem first_hit_iff_of_equal_medial_prefix_images {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    (f g : ℝ → ↥(medialAxis P \ {x})) {a t b u : ℝ} (hat : a ≤ t) (hbu : b ≤ u)
    (hf : InjOn f (Icc a t)) (hg : InjOn g (Icc b u)) (hend : f t = g u)
    (himage : (fun s => (f s).val) '' Icc a t = (fun s => (g s).val) '' Icc b u) :
    (rootFarArcSineMax hp hx hproper q (f t) = κ ∧
      ∀ s ∈ Ico a t, rootFarArcSineMax hp hx hproper q (f s) < κ) ↔
    (rootFarArcSineMax hp hx hproper q (g u) = κ ∧
      ∀ s ∈ Ico b u, rootFarArcSineMax hp hx hproper q (g s) < κ) := by
  rw [← firstAngleOnTrace_image_iff hp hx hproper q κ f hat hf,
    ← firstAngleOnTrace_image_iff hp hx hproper q κ g hbu hg, himage, hend]

/-- Two simple walks from the same root through a common vertex have exactly the
same geometric prefix through that vertex, including the interiors of the edges. -/
theorem EmbeddedArcGraph.common_prefix_image {K : Set Plane} (E : EmbeddedArcGraph K)
    (htree : E.graph.IsTree) {r u v z : E.Vertex} {p : E.graph.Walk r u} {s : E.graph.Walk r v}
    (hp : p.IsPath) (hs : s.IsPath) (hzp : z ∈ p.support) (hzs : z ∈ s.support) :
    E.walkImage (p.takeUntil z hzp) = E.walkImage (s.takeUntil z hzs) := by
  let p₀ : E.graph.Path r z := ⟨p.takeUntil z hzp, hp.takeUntil hzp⟩
  let s₀ : E.graph.Path r z := ⟨s.takeUntil z hzs, hs.takeUntil hzs⟩
  exact congrArg (fun k : E.graph.Path r z => E.walkImage k.val)
    ((htree.isAcyclic.subsingleton_path r z).elim p₀ s₀)

theorem firstAngleOnTrace_iff_on_common_tree_prefix {P K : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    (E : EmbeddedArcGraph K) (htree : E.graph.IsTree) {r u v z : E.Vertex}
    {p : E.graph.Walk r u} {s : E.graph.Walk r v} (hpp : p.IsPath) (hss : s.IsPath)
    (hzp : z ∈ p.support) (hzs : z ∈ s.support) (hz : z.val ∈ medialAxis P \ {x}) :
    FirstAngleOnMedialTrace hp hx hproper q κ (E.walkImage (p.takeUntil z hzp)) ⟨z.val,hz⟩ ↔
    FirstAngleOnMedialTrace hp hx hproper q κ (E.walkImage (s.takeUntil z hzs)) ⟨z.val,hz⟩ := by
  rw [E.common_prefix_image htree hpp hss hzp hzs]

/-- Direct root-based form for a continuous plane parameterization, including the
root at the initial parameter and all its edge interiors. -/
theorem mem_medialFirstAngleCenters_on_rooted_path {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    {f : ℝ → Plane} {a t : ℝ} (hat : a ≤ t) (hc : ContinuousOn f (Icc a t))
    (hstart : f a = x) (hmed : MapsTo f (Icc a t) (medialAxis P))
    (hz : f t ∈ medialAxis P \ {x})
    (he : parametrizedRootFarArcSineMax hp hx hproper q f t = κ)
    (hbefore : ∀ s ∈ Ico a t, parametrizedRootFarArcSineMax hp hx hproper q f s < κ) :
    (⟨f t,hz⟩ : ↥(medialAxis P \ {x})) ∈ medialFirstAngleCenters hp hx hproper q κ x := by
  have H : FirstAngleOnMedialTrace hp hx hproper q κ (f '' Icc a t) ⟨f t,hz⟩ := by
    refine ⟨⟨t,⟨hat,le_rfl⟩,rfl⟩, by simpa [parametrizedRootFarArcSineMax,hz] using he, ?_⟩
    rintro w ⟨s,hs,hsw⟩ hne
    have hst : s ≠ t := fun h => hne (Subtype.ext (h ▸ hsw.symm))
    have hsM : f s ∈ medialAxis P \ {x} := hsw ▸ w.property
    simpa only [parametrizedRootFarArcSineMax, dif_pos hsM, hsw] using
      hbefore s ⟨hs.1,lt_of_le_of_ne hs.2 hst⟩
  exact H.mem_centers ⟨a,⟨le_rfl,hat⟩,hstart⟩ (isPreconnected_Icc.image f hc) hmed.image_subset

/-- Prepend a connected root-to-seed segment below threshold to an actual
parameter-time first hit. The selected center passes the intrinsic root test. -/
theorem mem_medialFirstAngleCenters_of_first_hit {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    (f : ℝ → ↥(medialAxis P \ {x})) {a t : ℝ} (hat : a ≤ t)
    (hc : ContinuousOn f (Icc a t)) (he : rootFarArcSineMax hp hx hproper q (f t) = κ)
    (hbefore : ∀ s ∈ Ico a t, rootFarArcSineMax hp hx hproper q (f s) < κ)
    {D : Set Plane} (hD : IsPreconnected D) (hmed : D ⊆ medialAxis P)
    {start : Plane} (hstart : start ∈ D) (hseed : (f a).val ∈ D)
    (hbelow : ∀ w : ↥(medialAxis P \ {x}), w.val ∈ D → w ≠ f t →
      rootFarArcSineMax hp hx hproper q w < κ) :
    f t ∈ medialFirstAngleCenters hp hx hproper q κ start := by
  let H := (fun s => (f s).val) '' Icc a t
  have hH : IsPreconnected H := isPreconnected_Icc.image _ (continuous_subtype_val.comp_continuousOn hc)
  have hseedH : (f a).val ∈ H := ⟨a, ⟨le_rfl,hat⟩, rfl⟩
  have Hhit : FirstAngleOnMedialTrace hp hx hproper q κ (D ∪ H) (f t) := by
    refine ⟨Or.inr ⟨t, ⟨hat,le_rfl⟩, rfl⟩, he, ?_⟩
    rintro w (hw | ⟨s,hs,hsw⟩) hne
    · exact hbelow w hw hne
    · have hfw : f s = w := Subtype.ext hsw
      rw [← hfw]
      exact hbefore s ⟨hs.1,lt_of_le_of_ne hs.2 (fun hst => hne (hst ▸ hfw.symm))⟩
  apply Hhit.mem_centers (Or.inl hstart) (hD.union _ hseed hseedH hH)
  exact union_subset hmed (by rintro _ ⟨s,_,rfl⟩; exact (f s).property.1)

/-- Geometric data of the set of normalized cuts selected at a single center. -/
def IsMedialStopFamily (P : Set Plane) (c : Plane) (α : ℝ) (F : Set Curve) : Prop :=
  F.Finite ∧ F.Nonempty ∧
    (∀ γ ∈ F, IsCrosscut P γ ∧ Nonempty (NormalizedCut P γ (Real.pi ^ 2 / (2 * α)) (Real.sin α)) ∧
      γ 0 ∈ medialContacts P c ∧ γ 1 ∈ medialContacts P c ∧
      cutInterior γ ⊆ ball c (clearance P c)) ∧
    F.Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η))

/-- Choose the actual curves for the contact gaps once per distinct center, independently of
the number of paths or parameterizations that witnessed its first hit. -/
theorem exists_cuts_at_medialFirstAngleCenters {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ) (start : Plane)
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    let C := medialFirstAngleCenters hp hx hproper q κ start
    ∃ F : C → Set Curve, ∀ c, IsMedialStopFamily P c.val.val α (F c) := by
  classical
  intro C
  apply Classical.axiomOfChoice (r := fun (c : C) F => IsMedialStopFamily P c.val.val α F)
  intro c
  obtain ⟨pole, _, hfin, hne, γ, hc, hdis⟩ :=
    exists_nonroot_stopGap_cuts hp c.val.property.1
      (show x ∈ medialAxis P \ {c.val.val} from ⟨hx, Ne.symm c.val.property.2⟩) hproper hα hαπ
  let G := boundedContactGaps (diskPoleCoordinate c.val.val pole '' medialContacts P c.val.val)
  let : Finite G := hfin.to_subtype
  obtain ⟨j,hj⟩ := hne
  refine ⟨range γ, finite_range _, ⟨γ ⟨j,hj⟩, mem_range_self _⟩, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨a,ha,b,hb,_,_,he⟩ := (hc i).2.2.1
    have hends : ({γ i 0, γ i 1} : Set Plane) ⊆ medialContacts P c.val.val := by
      rw [he]
      exact insert_subset ha (singleton_subset_iff.mpr hb)
    exact ⟨(hc i).1,(hc i).2.1,hends (mem_insert _ _),hends (mem_insert_of_mem _ rfl),(hc i).2.2.2.1⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    exact hdis (fun h => hij (congrArg γ h))

/-! The branch normalization is chosen before the traversal. The optional passage
from the seed to the root uses the connected low-angle neighborhood of the root. -/
theorem JordanPolygon.exists_coherent_first_hit_on_branch {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let B := connectedComponentIn (medialAxis P \ {x}) y.val
    ∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, a ≠ b ∧
      ∃ q ∈ sphere x (clearance P x) ∩ P,
      (∀ z : ↥(medialAxis P \ {x}), z.val ∈ B →
        q ∉ closedBall z.val (clearance P z.val) ∧
        rootFarArcSineMax hp hx hproper (e q) z * dist a b ≤ 96 * dist x z.val) ∧
      ∀ (T : Set ↥(medialAxis P \ {x})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ),
        (∀ z : T, z.val.val ∈ B) → Monotone v →
        ∀ K : ℝ≥0, LipschitzOnWith K p (Icc (v 0) (v n)) →
        (∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
          Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
          ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
            (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) x) →
        ∀ κ α : ℝ, 0 < α → α < Real.pi / 2 →
        let M u := rootFarArcSineMax hp hx hproper (e q) (p u).val
        96 * dist x (p (v 0)).val.val < κ * dist a b →
          (∀ s ∈ Icc (v 0) (v n), M s < κ) ∨
          ∃ t ∈ Ioc (v 0) (v n), M t = κ ∧ (∀ s ∈ Ico (v 0) t, M s < κ) ∧
            (∀ s ∈ Icc (v 0) (v n), κ ≤ M s → t ≤ s) ∧
            IsGreatest (M '' Icc (v 0) t) κ ∧ κ * dist a b ≤ 96 * dist x (p t).val.val ∧
            (κ - M (v 0)) * rootFarArcScale hp hx hproper q (p (v 0)).val ≤
              128 * (3 + 2 * Real.pi) * K * (t-v 0) ∧
            (p t).val ∈ medialFirstAngleCenters hp hx hproper (e q) κ (p (v 0)).val.val ∧
            ((p (v 0)).val.val ∈ connectedComponentIn
              (insert x B ∩ ball x (κ * dist a b / 96)) x →
              (p t).val ∈ medialFirstAngleCenters hp hx hproper (e q) κ x) ∧
            HasNonrootStopCuts hp (p t).val.property.1
              (show x ∈ medialAxis P \ {(p t).val.val} from ⟨hx,Ne.symm (p t).val.property.2⟩) hproper α := by
  classical
  intro e B
  obtain ⟨a, ha, b, hb, hab, q, hq, hbound, htest⟩ := hp.exists_first_hit_or_below_on_branch hx hproper y
  refine ⟨a, ha, b, hb, hab, q, hq, hbound, ?_⟩
  intro T p v n hB hv K hK hpieces κ α hα hαπ M hsmall
  rcases htest T p v n hB hv K hK hpieces κ α hα hαπ hsmall with hlow |
    ⟨t, ht, he, hbefore, hfirst, hmax, hdist, hcost, hcuts⟩
  · exact Or.inl hlow
  let f (s : ℝ) := (p s).val
  have hc : ContinuousOn f (Icc (v 0) t) :=
    continuous_subtype_val.comp_continuousOn (hK.continuousOn.mono (Icc_subset_Icc_right ht.2))
  refine Or.inr ⟨t, ht, he, hbefore, hfirst, hmax, hdist, hcost, ?_, ?_, hcuts⟩
  · apply mem_medialFirstAngleCenters_of_first_hit hp hx hproper (e q) κ f ht.1.le hc he hbefore
      (D := { (f (v 0)).val }) isPreconnected_singleton
      (singleton_subset_iff.mpr (f (v 0)).property.1) rfl rfl
    intro w hw _
    have heq : w = f (v 0) := Subtype.ext hw
    exact heq ▸ hbefore (v 0) ⟨le_rfl,ht.1⟩
  · intro hseed
    let V := insert x B ∩ ball x (κ * dist a b / 96)
    have hr : 0 < κ * dist a b / 96 := by
      have hd := dist_nonneg (x := x) (y := (p (v 0)).val.val)
      linarith
    have hxV : x ∈ V := ⟨mem_insert _ _, mem_ball_self hr⟩
    have hVB : connectedComponentIn V x ⊆ V := connectedComponentIn_subset _ _
    apply mem_medialFirstAngleCenters_of_first_hit hp hx hproper (e q) κ f ht.1.le hc he hbefore
      (D := connectedComponentIn V x) isPreconnected_connectedComponentIn
      (fun w hw => ?_) (mem_connectedComponentIn hxV) hseed
    · intro w hw _
      obtain ⟨hwI,hwball⟩ := hVB hw
      have hwB : w.val ∈ B := (mem_insert_iff.mp hwI).resolve_left w.property.2
      have hd : dist x w.val < κ * dist a b / 96 := (dist_comm _ _).trans_lt (mem_ball.mp hwball)
      have hprod := (hbound w hwB).2
      exact lt_of_mul_lt_mul_right (hprod.trans_lt (by linarith only [hd])) dist_nonneg
    · obtain h | h := (hVB hw).1
      · exact h ▸ hx
      · exact (connectedComponentIn_subset _ _ h).1

end

end Mo510489
