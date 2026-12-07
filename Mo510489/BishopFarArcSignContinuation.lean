import Mo510489.BishopQuantitativeShell

/-! The lower/upper alternative cannot switch on a connected controlled
family, even at a contact transition. This is a seeded continuation theorem:
existence of an initial lower member and the connected controlled prefix
must still be supplied in the actual lower-boundary application. -/
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000

/-- Work with an abstract source space.  In particular no nested subtype
is present during elaboration of the algebraic continuity proof. -/
private theorem farArc_signedHeight_continuous_aux₅ {Ω : Type*}
    [TopologicalSpace Ω] (S : Set Ω) (x q : ℂ)
    (y w : Ω → ℂ) (r : Ω → ℝ)
    (hy : Continuous y) (hw : Continuous w) (hr : Continuous r)
    (hpower : ∀ p ∈ S, 0 < diskPolePower q (y p) (r p))
    (havoid : ∀ p ∈ S, w p ≠ q) :
    ContinuousOn (fun p : Ω =>
      (bishopMobius x q (w p) - bishopDiskCenter x q (y p) (r p)).im) S := by
  have hyq : Continuous (fun p : Ω => y p - q) := hy.sub continuous_const
  have hnorm : Continuous (fun p : Ω => ‖y p - q‖) := continuous_norm.comp hyq
  have hΔ : Continuous (fun p : Ω => diskPolePower q (y p) (r p)) := by
    unfold diskPolePower
    exact (hnorm.pow 2).sub (hr.pow 2)
  have hconj : Continuous (fun p : Ω => conj (y p - q)) :=
    Complex.continuous_conj.comp hyq
  have hc : ContinuousOn (fun p : Ω => bishopDiskCenter x q (y p) (r p)) S := by
    unfold bishopDiskCenter
    exact continuousOn_const.sub (continuousOn_const.mul (hconj.continuousOn.div
      ((Complex.continuous_ofReal.comp hΔ).continuousOn)
      (fun p hp => Complex.ofReal_ne_zero.mpr (ne_of_gt (hpower p hp)))))
  have hJ : ContinuousOn (fun p : Ω => bishopMobius x q (w p)) S := by
    intro p hp
    exact ((hasDerivAt_bishopMobius (x := x) (havoid p hp)).continuousAt.comp
      hw.continuousAt).continuousWithinAt
  exact Complex.continuous_im.comp_continuousOn (hJ.sub hc)

/-- Closed-graph sign continuation, with the compact fibre space abstract.
Separating it from the concrete medial-axis subtypes keeps the projection,
connectedness and image membership arguments small. -/
private theorem farArc_sign_closedGraph_aux₅ {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] [CompactSpace Z]
    (G : Set (X × Z)) (f : X × Z → ℝ)
    (hG : IsClosed G) (hf : ContinuousOn f G)
    (hconn : IsPreconnected (univ : Set X))
    (hne : ∀ t : X, ∃ w : Z, (t,w) ∈ G)
    (hside : ∀ t : X,
      (∀ w : Z, (t,w) ∈ G → f (t,w) < 0) ∨
      (∀ w : Z, (t,w) ∈ G → 0 < f (t,w)))
    (hseed : ∃ t : X, ∃ w : Z, (t,w) ∈ G ∧ f (t,w) < 0) :
    ∀ t : X, ∀ w : Z, (t,w) ∈ G → f (t,w) < 0 := by
  let L : Set X := Prod.fst '' (G ∩ f ⁻¹' Iic 0)
  let U : Set X := Prod.fst '' (G ∩ f ⁻¹' Ici 0)
  have hL : IsClosed L := isClosedMap_fst_of_compactSpace _
    (hf.preimage_isClosed_of_isClosed hG isClosed_Iic)
  have hU : IsClosed U := isClosedMap_fst_of_compactSpace _
    (hf.preimage_isClosed_of_isClosed hG isClosed_Ici)
  have hLn (t : X) (h : t ∈ L) : ∀ w : Z, (t,w) ∈ G → f (t,w) < 0 := by
    obtain ⟨⟨t',w⟩,⟨hw,hg⟩,he⟩ := h
    change t' = t at he
    subst t'
    change f (t,w) ≤ 0 at hg
    rcases hside t with h|h
    · exact h
    · exact (not_lt_of_ge hg (h w hw)).elim
  have hUp (t : X) (h : t ∈ U) : ∀ w : Z, (t,w) ∈ G → 0 < f (t,w) := by
    obtain ⟨⟨t',w⟩,⟨hw,hg⟩,he⟩ := h
    change t' = t at he
    subst t'
    change 0 ≤ f (t,w) at hg
    rcases hside t with h|h
    · exact (not_lt_of_ge hg (h w hw)).elim
    · exact h
  have hcover : (univ : Set X) ⊆ L ∪ U := by
    intro t _
    obtain ⟨w,hw⟩ := hne t
    rcases le_total (f (t,w)) 0 with h|h
    · exact Or.inl ⟨(t,w),⟨hw,h⟩,rfl⟩
    · exact Or.inr ⟨(t,w),⟨hw,h⟩,rfl⟩
  obtain ⟨t₀,w₀,hw₀,hneg⟩ := hseed
  have ht₀ : t₀ ∈ L := ⟨(t₀,w₀),⟨hw₀,hneg.le⟩,rfl⟩
  intro t w hw
  by_contra! h
  have htU : t ∈ U := ⟨(t,w),⟨hw,h⟩,rfl⟩
  obtain ⟨v,_,hvL,hvU⟩ := isPreconnected_closed_iff.mp hconn L U hL hU hcover
    ⟨t₀,mem_univ _,ht₀⟩ ⟨t,mem_univ _,htU⟩
  obtain ⟨p,hpF⟩ := hne v
  exact (hLn v hvL p hpF).not_ge (hUp v hvU p hpF).le

theorem farArc_sign_continuation₅ {P : Set Plane} (hp : JordanPolygon P)
    {x q : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hq : q ∈ sphere x (clearance P x))
    (T : Set ↥(medialAxis P \ {x})) (hT : IsPreconnected T)
    (hsafe : ∀ t : T, q ∉ closedBall t.val.val (clearance P t.val.val))
    (hsmall : ∀ t : T, rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) t.val < 1) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let g (t : T) (w : Plane) := (bishopMobius (e x) (e q) (e w) -
      bishopDiskCenter (e x) (e q) (e t.val.val) (clearance P t.val.val)).im
    (∃ t : T, ∃ w ∈ rootMedialFarArc hp hx hproper t.val, g t w < 0) →
    ∀ t : T, ∀ w ∈ rootMedialFarArc hp hx hproper t.val, g t w < 0 := by
  intro e g hseed
  let Z := closure P
  let X := ↥(medialAxis P \ {x})
  let G : Set (T × Z) := {p | p.2.val ∈ rootMedialFarArc hp hx hproper p.1.val}
  let f (p : T × Z) := g p.1 p.2.val
  have hG : IsClosed G := by
    change IsClosed ((fun p : T × Z => (p.1.val,p.2.val)) ⁻¹'
      {p : X × Plane | p.2 ∈ rootMedialFarArc hp hx hproper p.1})
    exact (isClosed_graph_rootMedialFarArc hp hx hproper).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hGsub (t : T) {w : Plane} (hw : w ∈ rootMedialFarArc hp hx hproper t.val) : w ∈ Z := by
    have hr := clearance_pos hp.1 hproper t.val.property.1.1
    apply closure_mono (ball_clearance_subset P t.val.val)
    rw [closure_ball _ hr.ne']
    exact sphere_subset_closedBall hw.1
  have hz : Continuous (fun p : T × Z => e p.2.val) :=
    e.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun p : T × Z => p.1.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have hy : Continuous (fun p : T × Z => e p.1.val.val) := e.continuous.comp ht
  have hr : Continuous (fun p : T × Z => clearance P p.1.val.val) :=
    (continuous_infDist_pt Pᶜ).comp ht
  have hpower (t : T) : 0 < diskPolePower (e q) (e t.val.val) (clearance P t.val.val) := by
    have hY := clearance_pos hp.1 hproper t.val.property.1.1
    have hh := lt_of_not_ge (fun h => hsafe t (mem_closedBall.mpr h))
    rw [← e.isometry.dist_eq,dist_comm (e q),dist_eq_norm] at hh
    exact sub_pos.mpr ((sq_lt_sq₀ hY.le (norm_nonneg _)).mpr hh)
  have havoid (p : T × Z) (hpG : p ∈ G) : e p.2.val ≠ e q := by
    intro h
    have heq : p.2.val = q := e.injective h
    apply hsafe p.1
    rw [← heq]
    exact sphere_subset_closedBall hpG.1
  -- All operations involving ContinuousOn.comp / division now take place
  -- in the abstract helper, rather than on the nested concrete subtypes.
  have hf : ContinuousOn f G := by
    change ContinuousOn (fun p : T × Z =>
      (bishopMobius (e x) (e q) (e p.2.val) -
        bishopDiskCenter (e x) (e q) (e p.1.val.val)
          (clearance P p.1.val.val)).im) G
    exact farArc_signedHeight_continuous_aux₅ G (e x) (e q)
      (fun p : T × Z => e p.1.val.val) (fun p : T × Z => e p.2.val)
      (fun p : T × Z => clearance P p.1.val.val) hy hz hr
      (fun p _ => hpower p.1) havoid
  let := isCompact_iff_compactSpace.mp hp.2.1.isCompact_closure
  have hne (t : T) : ∃ w : Z, (t,w) ∈ G := by
    obtain ⟨w,hw⟩ := (medialFarArc_compact_nonempty hp t.val.property.1
      ⟨hx,fun h => t.val.property.2 h.symm⟩ hproper).2
    have hw' : w ∈ rootMedialFarArc hp hx hproper t.val := hw
    exact ⟨⟨w,hGsub t hw'⟩,hw'⟩
  have hside (t : T) :
      (∀ w : Z, (t,w) ∈ G → f (t,w) < 0) ∨
      (∀ w : Z, (t,w) ∈ G → 0 < f (t,w)) := by
    rcases farArc_upper_or_lower hp hx hproper hq t.val (hsafe t) (hsmall t) with h|h
    · left
      intro w hw
      exact h w.val hw
    · right
      intro w hw
      exact h w.val hw
  have hseed' : ∃ t : T, ∃ w : Z, (t,w) ∈ G ∧ f (t,w) < 0 := by
    obtain ⟨t₀,w₀,hw₀,hneg⟩ := hseed
    exact ⟨t₀,⟨w₀,hGsub t₀ hw₀⟩,hw₀,hneg⟩
  have hconn : IsPreconnected (univ : Set T) :=
    (isPreconnected_iff_preconnectedSpace.mp hT).isPreconnected_univ
  have hneg : ∀ t : T, ∀ w : Z, (t,w) ∈ G → f (t,w) < 0 :=
    farArc_sign_closedGraph_aux₅ G f hG hf hconn hne hside hseed'
  intro t w hw
  exact hneg t ⟨w,hGsub t hw⟩ hw

end
end Mo510489
