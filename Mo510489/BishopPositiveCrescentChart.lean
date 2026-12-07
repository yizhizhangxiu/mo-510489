import Mo510489.BishopPositiveCrescent
import Mo510489.BishopCrescentReduction

/-! Physical inverse chart and actual positive-component disk model.
No root branch shells are asserted here. Uncompiled candidate. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₉ := Complex.orthonormalBasisOneI.repr

/-- Exact conversion of a normalized graph equality in the support chart
into the existing HasCircularCrescentChart predicate. -/
theorem support_graph_to_crescent₉ {P W : Set Plane} {x s : Plane} {a b c d : ℝ}
    {K : ℝ≥0} {f : ℝ → ℝ}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x)) (hsW : s ∉ W)
    (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hf : LipschitzOnWith K f interval) (hf0 : f 0=0) (hf1 : f 1=0)
    (hcap : ∀ u ∈ interval, f u ≤ circularCapHeight d u)
    (hgraph : ∀ u v : ℝ, (⟨a+(b-a)*u,(b-a)*v⟩:ℂ) ∈ signedSupportChart x s '' W ↔
      u ∈ Ioo (0:ℝ) 1 ∧ f u < v ∧ v < circularCapHeight c u) :
    HasCircularCrescentChart c d K W := by
  let D := b-a
  have hD : 0 < D := sub_pos.mpr hab
  have hDc : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  let S := e₉.symm s
  let X := e₉.symm x
  let A := S*(D:ℂ)
  let B := S*((a:ℂ)+I)-2*I*(S-X)
  let C := (D:ℂ)
  let L := (a:ℂ)+I
  let M := fractionalLinearPlane A B C L
  let J := signedSupportChart x s
  let N (z : ℂ) := (a:ℂ)+(D:ℂ)*z
  have hdet : A*L-B*C ≠ 0 := by
    have he : A*L-B*C = 2*I*(S-X)*(D:ℂ) := by dsimp [A,B,C,L]; ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
      (sub_ne_zero.mpr (chart_pole_ne_center₂ hr hs))) hDc
  have hN (u v : ℝ) : N ⟨u,v⟩ = (⟨a+D*u,D*v⟩:ℂ) := by
    apply Complex.ext <;> simp [N,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hM (z : ℂ) (hz : N z ≠ -I) : M (e₉ z) = e₉ (bishopMobiusInverse X S (N z)) := by
    dsimp only [M,fractionalLinearPlane]
    rw [e₉.symm_apply_apply]
    apply congrArg e₉
    have hden : C*z+L = N z+I := by dsimp [C,L,N]; ring
    rw [hden]
    have hn : N z+I ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
    apply (div_eq_iff hn).mpr
    unfold bishopMobiusInverse
    rw [sub_mul,div_mul_cancel₀ _ hn]
    dsimp [A,B,N]; ring
  have hM_eq (u v : ℝ) {w : Plane} (hw : w ∈ W) (he : J w = (⟨a+D*u,D*v⟩:ℂ)) :
      M (e₉ (⟨u,v⟩:ℂ)) = w := by
    have hwne : w ≠ s := fun h => hsW (h ▸ hw)
    have hn : N ⟨u,v⟩ ≠ -I := by rw [hN,← he]; exact signedSupportChart_ne_inversePole₈ hr hs hwne
    rw [hM _ hn,hN,← he]
    exact chart_inverse₂ hr hs hwne
  have hwidth (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 0 < circularCapHeight c u-f u := by
    have h := circularCapHeight_sub_lower hc hcd ⟨hu.1.le,hu.2.le⟩
    have hpos : 0 < (d-c)/(2*(2*d+1)^2) := div_pos (sub_pos.mpr hcd) (by positivity [hc.trans hcd])
    have htent : 0 < tentWidth u := lt_min hu.1 (sub_pos.mpr hu.2)
    have hlt := (mul_pos hpos htent).trans_le h
    have hle := hcap u ⟨hu.1.le,hu.2.le⟩
    linarith
  refine ⟨f,A,B,C,L,hf,hf0,hf1,hcap,hdet,?_⟩
  change M '' graphBand (Ioo 0 1) f (circularCapHeight c-f) = W
  ext w
  constructor
  · rintro ⟨z,⟨u,hu,r,hrr,rfl⟩,rfl⟩
    let v := f u+r*(circularCapHeight c u-f u)
    have hpos := hwidth u hu
    have hv₁ : f u < v := by dsimp [v]; nlinarith only [mul_pos hrr.1 hpos]
    have hv₂ : v < circularCapHeight c u := by dsimp [v]; nlinarith only [mul_pos (sub_pos.mpr hrr.2) hpos]
    obtain ⟨p,hp,he⟩ := (hgraph u v).mpr ⟨hu,hv₁,hv₂⟩
    have h := hM_eq u v hp he
    change M (e₉ (⟨u,v⟩:ℂ)) ∈ W
    rwa [h]
  · intro hw
    let z := J w
    let u := (z.re-a)/D
    let v := z.im/D
    have he : J w = (⟨a+D*u,D*v⟩:ℂ) := by
      change z = _
      apply Complex.ext <;> dsimp [u,v] <;> field_simp [hD.ne'] <;> ring
    have hmem : (⟨a+D*u,D*v⟩:ℂ) ∈ J '' W := ⟨w,hw,he⟩
    have hh := (hgraph u v).mp hmem
    have hpos := hwidth u hh.1
    let r := (v-f u)/(circularCapHeight c u-f u)
    have hrr : r ∈ Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hh.2.1) hpos,
      (div_lt_iff₀ hpos).mpr (by linarith [hh.2.2])⟩
    have hv : f u+r*(circularCapHeight c u-f u)=v := by dsimp [r]; field_simp [hpos.ne'] <;> ring
    refine ⟨graphFiber f (circularCapHeight c-f) u r,⟨u,hh.1,r,hrr,rfl⟩,?_⟩
    change M (e₉ (⟨u,f u+r*(circularCapHeight c u-f u)⟩:ℂ)) = w
    rw [hv]; exact hM_eq u v hw he

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- The desired positive-depth crescent certificate, with only fixed
parameter bounds and actual stopping-tree data. -/
theorem RegularMedialStoppingTree.positive_shell_has_crescent₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ)) :
    HasCircularCrescentChart (capAngleParameter₅ α) (capAngleParameter₅ (α-η)) K (T.shell₅ hα hαπ hx) := by
  let A := T.activeSignedNode₃ hα hαπ hx
  obtain ⟨f,hf,hf0,hf1,hcap,hgraph⟩ := T.actual_shell_normalized_graph₉ hlo hhi hα hαπ hgap hsmall hη hηlo hηα hx K hK₁ hK₂ hK₃
  have hpole : A.chart.pole ∉ T.shell₅ hα hαπ hx := fun h => disjoint_left.mp
    (A.chart.toOpenCutSide hα hαπ).separated h.1 (A.chart.pole_mem_other₈ hα hαπ)
  exact support_graph_to_crescent₉ (clearance_pos hp.1 hproper x.property.1.1) A.chart.pole_mem.1 hpole
    A.chart.ab (capAngleParameter_pos₅ hα hαπ) (capAngleParameter_lt₅ (by linarith) (by linarith) hαπ)
    hf hf0 hf1 hcap hgraph

/-- Uniform model for all bounded circular crescent charts, in precisely
 the form needed to use the positive shell as a connected component. -/
theorem exists_bounded_crescent_disk_model₉ {c d : ℝ} (hc : 0 < c) (hcd : c < d) (K : ℝ≥0) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ W : Set Plane, Bornology.IsBounded W → HasCircularCrescentChart c d K W →
      ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
        LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = W := by
  obtain ⟨D,hD,hmodel⟩ := exists_disk_models_of_mobius_circular_top hc hcd K
  refine ⟨D,hD,fun W hb hchart => ?_⟩
  obtain ⟨f,a,b,c',d',hf,hf0,hf1,hcap,hdet,he⟩ := hchart
  obtain ⟨H,l,k,hl,hk,hH,hK,hD',him⟩ := hmodel f hf hf0 hf1 hcap a b c' d' hdet (he.symm ▸ hb)
  exact ⟨H,l,k,hl,hk,hH,hK,hD',him.trans he⟩

/-- If a positive shell avoids the root cuts (as already certified by R6),
its crescent chart now gives equality with the actual remainder component.
The explicit root-cut premise is retained to allow either R3 or R4 family. -/
theorem RegularMedialStoppingTree.positive_shell_component₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ))
    (Rroot : Set Curve) (hroot : Disjoint (T.actualSide₃ hα hαπ x) (cutUnion Rroot))
    {w : Plane} (hw : w ∈ T.shell₅ hα hαπ hx) :
    connectedComponentIn (remainder P (Rroot ∪ T.positiveCuts)) w = T.shell₅ hα hαπ hx ∧
      HasCircularCrescentChart (capAngleParameter₅ α) (capAngleParameter₅ (α-η)) K
        (connectedComponentIn (remainder P (Rroot ∪ T.positiveCuts)) w) := by
  let Q := T.shell₅ hα hαπ hx
  have hchart := T.positive_shell_has_crescent₉ hlo hhi hα hαπ hgap hsmall hη hηlo hηα hx K hK₁ hK₂ hK₃
  have hc := capAngleParameter_pos₅ hα hαπ
  have hcd := capAngleParameter_lt₅ (show 0 < α-η by linarith) (show α-η < α by linarith) hαπ
  obtain ⟨D,hD,hmodel⟩ := exists_bounded_crescent_disk_model₉ hc hcd K
  have hsub : Q ⊆ P := fun _ hz => (T.shell_subset_remainder₆ hlo hhi hα hαπ hgap hx Rroot hroot hz).1
  obtain ⟨H,l,k,_,_,_,_,_,himage⟩ := hmodel Q (hp.2.1.subset hsub) hchart
  have hconn : IsPreconnected Q := by
    rw [← himage]
    exact (convex_ball (0:Plane) 1).isPreconnected.image _ H.continuous.continuousOn
  have he := T.component_eq_shell_component₆ hlo hhi hα hαπ hgap hx Rroot hroot hw
  have heQ : connectedComponentIn Q w = Q := subset_antisymm (connectedComponentIn_subset _ _)
    (hconn.subset_connectedComponentIn hw subset_rfl)
  have he' : connectedComponentIn (remainder P (Rroot ∪ T.positiveCuts)) w = Q := he.trans heQ
  exact ⟨he',he'.symm ▸ hchart⟩

/-- All remainder points covered by positive sides have actual crescent
components. Root avoidance is supplied by the verified R6 certificate,
not an additional hypothesis on the individual shell. -/
theorem RegularMedialStoppingTree.positive_remainder_crescent₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ))
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₉.symm A*t-2*I*(e₉.symm A-e₉.symm T.root.val)) (e₉.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₉.symm A*t-2*I*(e₉.symm A-e₉.symm T.root.val)) (e₉.symm A*I) t I
    let Rroot := rootLensCuts M c
    let R := remainder P (Rroot ∪ T.positiveCuts)
    ∀ p ∈ R,
      (∃ x ∈ activeStopCenters P T.child T.root.val, p ∈ T.actualSide₃ hα hαπ x) →
      HasCircularCrescentChart (capAngleParameter₅ α) (capAngleParameter₅ (α-η)) K
        (connectedComponentIn R p) := by
  intro c M Rroot R p hpR hpos
  obtain ⟨x,hx,hpx⟩ := T.positive_remainder_covered₆ hlo hhi hα hαπ hgap hAB hpair H p hpR hpos
  have hguard := T.root_guard_all_active₆ hlo hhi hα hαπ hgap hAB hpair H x hx
  have hroot : Disjoint (T.actualSide₃ hα hαπ x) (cutUnion Rroot) :=
    hguard.symm.mono_right (fun _ hw => Or.inr hw)
  exact (T.positive_shell_component₉ hlo hhi hα hαπ hgap hsmall hη hηlo hηα hx K hK₁ hK₂ hK₃ Rroot hroot hpx).2

end
end Mo510489
