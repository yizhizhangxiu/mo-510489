import Mo510489.BishopRegularStoppingTree
import Mo510489.BishopMobiusDiskModels
import Mo510489.BishopDiskModelReduction
import Mo510489.BishopActualRootLens
import Mo510489.BishopGraphGluing

/-! # Reduction to separation and identification of the actual polygon pieces -/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

noncomputable section

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- All positive-depth crosscuts of the chosen tree, indexed by curve. -/
def RegularMedialStoppingTree.positiveCuts (T : RegularMedialStoppingTree hp hproper lo hi α) : Set Curve :=
  ⋃ c ∈ activeStopCenters P T.child T.root.val, T.cuts c

theorem RegularMedialStoppingTree.positiveCuts_spec (T : RegularMedialStoppingTree hp hproper lo hi α)
    {γ : Curve} (h : γ ∈ T.positiveCuts) : IsCrosscut P γ ∧
      Nonempty (NormalizedCut P γ (Real.pi^2/(2*α)) (Real.sin α)) := by
  obtain ⟨c,_,hc⟩ := mem_iUnion₂.mp h
  have H := (T.cuts_spec c).1.2.2.1 γ hc
  exact ⟨H.1,H.2.1⟩

theorem RegularMedialStoppingTree.countable_positiveCuts (T : RegularMedialStoppingTree hp hproper lo hi α) :
    T.positiveCuts.Countable := by
  have hc := countable_iUnion fun n => (T.level_spec (n+1)).1.countable
  have hcenters : (activeStopCenters P T.child T.root.val).Countable := by
    apply (hc.preimage (f := (Subtype.val : ↥(medialAxis P \ {T.root.val}) → Plane)) Subtype.val_injective).mono
    rintro x ⟨n,hn⟩
    exact mem_iUnion.mpr ⟨n,hn⟩
  exact hcenters.biUnion fun c _ => (T.cuts_spec c).1.1.countable

theorem RegularMedialStoppingTree.isOpen_positive_remainder (T : RegularMedialStoppingTree hp hproper lo hi α) :
    IsOpen (remainder P T.positiveCuts) :=
  isOpen_remainder_of_locallyFinite hp.1 (fun _ h => (T.positiveCuts_spec h).1) T.locally_finite

/-- Interior disjointness of cuts at the same or incomparable centers was
proved in the construction. Only outward comparable pairs need checking. -/
theorem RegularMedialStoppingTree.disjoint_positive_of_ancestor
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (H : ∀ c ∈ activeStopCenters P T.child T.root.val, ∀ d ∈ activeStopCenters P T.child T.root.val,
      c ≠ d → d.val ∉ connectedComponentIn (medialAxis P \ {c.val}) T.root.val →
      ∀ γ ∈ T.cuts c, ∀ η ∈ T.cuts d, Disjoint (cutInterior γ) (cutInterior η)) :
    T.positiveCuts.Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) := by
  intro γ hγ η hη hne
  obtain ⟨x,hx,hγ⟩ := mem_iUnion₂.mp hγ
  obtain ⟨y,hy,hη⟩ := mem_iUnion₂.mp hη
  by_cases he : x = y
  · subst y
    exact (T.cuts_spec x).1.2.2.2 hγ hη hne
  by_cases h₁ : y.val ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val
  · by_cases h₂ : x.val ∈ connectedComponentIn (medialAxis P \ {y.val}) T.root.val
    · exact disjoint_cuts_of_directed_medialStopFamilies hp T.root.property x.property y.property hproper
        (fun h => he (Subtype.ext h)) h₁ h₂ (T.cuts_spec x) (T.cuts_spec y) γ hγ η hη
    · exact (H y hy x hx (Ne.symm he) h₂ η hη γ hγ).symm
  · exact H x hx y hy he h₁ γ hγ η hη

/-- Adding finitely many root crosscuts preserves local finiteness even
when the added family shares members with the positive-depth family. -/
theorem RegularMedialStoppingTree.locallyFinite_add_root (T : RegularMedialStoppingTree hp hproper lo hi α)
    (R : Set Curve) (hR : R.Finite) :
    LocallyFinite (fun γ : ↥(R ∪ T.positiveCuts) => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) := by
  let f (c : ↥(R ∪ T.positiveCuts)) := (Subtype.val : P → Plane) ⁻¹' cutInterior c.val
  let j : R ⊕ ↥T.positiveCuts → ↥(R ∪ T.positiveCuts) :=
    Sum.elim (fun c => ⟨c.val,Or.inl c.property⟩) (fun c => ⟨c.val,Or.inr c.property⟩)
  have hj : Function.Surjective j := by
    rintro ⟨γ,hγ⟩
    rcases hγ with h|h
    · exact ⟨Sum.inl ⟨γ,h⟩,rfl⟩
    · exact ⟨Sum.inr ⟨γ,h⟩,rfl⟩
  let := hR.to_subtype
  apply LocallyFinite.of_comp_surjective (f := f) hj
  exact locallyFinite_sum.mpr ⟨locallyFinite_of_finite _,T.locally_finite⟩

/-- The geometric description of an individual component after a fractional
linear change of variables. Its lower edge is Lipschitz, has common tips
with the circular top, and lies under the second circular cap. -/
def HasCircularCrescentChart (a b : ℝ) (F : ℝ≥0) (W : Set Plane) : Prop :=
  ∃ (f : ℝ → ℝ) (u v w z : ℂ), LipschitzOnWith F f interval ∧ f 0 = 0 ∧ f 1 = 0 ∧
    (∀ s ∈ interval, f s ≤ circularCapHeight b s) ∧ u*z-v*w ≠ 0 ∧
    fractionalLinearPlane u v w z '' graphBand (Ioo 0 1) f (circularCapHeight a-f) = W

/-- Geometric obligations on the concrete stopping construction suffice for the
registered conjecture. One can use a different finite family at the root. -/
theorem crosscutDecomposition_of_stopping_crescents {a b lo hi α : ℝ} (ha : 0 < a) (hab : a < b)
    (F : ℝ≥0) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hpoly : ∀ (P : Set Plane) (hp : JordanPolygon P), ∃ (hproper : P ≠ univ)
      (T : RegularMedialStoppingTree hp hproper lo hi α) (R : Set Curve), R.Finite ∧
      (∀ γ ∈ R, IsCrosscut P γ ∧ Nonempty (NormalizedCut P γ (Real.pi^2/(2*α)) (Real.sin α))) ∧
      (R ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) ∧
      ∀ w ∈ remainder P (R ∪ T.positiveCuts),
        HasCircularCrescentChart a b F (connectedComponentIn (remainder P (R ∪ T.positiveCuts)) w)) :
    CrosscutDecomposition := by
  obtain ⟨D,_,hmodel⟩ := exists_disk_models_of_mobius_circular_top ha hab F
  apply crosscutDecomposition_of_polygon_disk_models (D := max 1 D) (le_max_left ..)
    (M := Real.pi^2/(2*α)) (κ := Real.sin α) (by positivity)
    (Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos]))
  intro P hp
  obtain ⟨_,T,R,hfin,hR,hdis,hcomp⟩ := hpoly P hp
  refine ⟨R ∪ T.positiveCuts,fun γ h => h.elim (hR γ) (fun h => T.positiveCuts_spec h),
    fun _ hγ _ hη hne => hdis hγ hη hne,T.locallyFinite_add_root R hfin,?_⟩
  intro w hw
  obtain ⟨f,i,j,k,l,hf,h₀,h₁,hgap,hdet,he⟩ := hcomp w hw
  have hbound := hp.2.1.subset (fun z hz => (connectedComponentIn_subset _ _ hz).1 :
    connectedComponentIn (remainder P (R ∪ T.positiveCuts)) w ⊆ P)
  rw [← he] at hbound
  obtain ⟨e,L,K,hL,hK,hlip,hback,hD,him⟩ := hmodel f hf h₀ h₁ hgap i j k l hdet hbound
  exact ⟨e,L,K,hL,hK,hlip,hback,hD.trans (le_max_right ..),him.trans he⟩


/-- The root lens remains its exact component when the added positive-depth
crosscuts avoid its interior. The same chart then supplies its disk model. -/
theorem IsRootLensComponentFor.component_after_addition {P : Set Plane} {c : ℝ} {x a b : Plane}
    {D : ℝ≥0} {M : Plane → Plane} (H : IsRootLensComponentFor P c x a b D M) {A : Set Curve}
    (havoid : ∀ γ ∈ A, Disjoint (M '' rootLens c) (cutInterior γ)) :
    ∀ z ∈ M '' rootLens c,
      connectedComponentIn (remainder P (rootLensCuts M c ∪ A)) z = M '' rootLens c := by
  obtain ⟨_,_,_,_,hcomponent,F,L,K,_,_,_,_,_,hF⟩ := H
  let W := M '' rootLens c
  have hmono : remainder P (rootLensCuts M c ∪ A) ⊆ remainder P (rootLensCuts M c) := by
    intro p hp
    exact ⟨hp.1,fun h => hp.2 (by
      obtain ⟨γ,hγ,hp⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨γ,Or.inl hγ,hp⟩)⟩
  intro z hz
  have hW : W ⊆ remainder P (rootLensCuts M c ∪ A) := by
    intro p hp
    have hpc : p ∈ connectedComponentIn (remainder P (rootLensCuts M c)) z := by
      rw [hcomponent z hz]
      exact hp
    have hR := connectedComponentIn_subset _ _ hpc
    refine ⟨hR.1,?_⟩
    intro h
    obtain ⟨γ,hγ,hp'⟩ := mem_iUnion₂.mp h
    rcases hγ with hγ|hγ
    · exact hR.2 (mem_iUnion₂.mpr ⟨γ,hγ,hp'⟩)
    · exact disjoint_left.mp (havoid γ hγ) hp hp'
  apply Subset.antisymm
  · rw [← hcomponent z hz]
    exact connectedComponentIn_mono z hmono
  · have hconn : IsPreconnected W := by
      change IsPreconnected (M '' rootLens c)
      rw [← hF]
      exact (convex_ball (0:Plane) 1).isPreconnected.image _ F.continuous.continuousOn
    exact hconn.subset_connectedComponentIn hz hW

/-- The continuous lower graph can be certified by local one-sided
Lipschitz support off a countable exceptional set. This is the useful
form when its regular points are supported by normalized disks. -/
theorem circularCrescentChart_of_local_upper_support {a b : ℝ} {F : ℝ≥0}
    {W : Set Plane} {f : ℝ → ℝ} {E : Set ℝ} (hE : E.Countable)
    (hf : ContinuousOn f interval) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hcap : ∀ s ∈ interval, f s ≤ circularCapHeight b s)
    (hsupport : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ E → ∃ d > 0, ∃ g : ℝ → ℝ, g t = f t ∧
      LipschitzOnWith F g (Icc (t-d) (t+d)) ∧
      ∀ s ∈ interval, |s-t| < d → f s ≤ g s)
    {u v w z : ℂ} (hdet : u*z-v*w ≠ 0)
    (hW : fractionalLinearPlane u v w z '' graphBand (Ioo 0 1) f (circularCapHeight a-f) = W) :
    HasCircularCrescentChart a b F W :=
  ⟨f,u,v,w,z,LipschitzOnWith_of_upper_support_graphs hE hf hsupport,h₀,h₁,hcap,hdet,hW⟩


end
end Mo510489
