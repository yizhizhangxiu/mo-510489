import Mo510489.BishopStopShell
import Mo510489.BishopNormalizedRootFamily

/-! Convert the uniform angular guard to a fixed two-cap band in the actual
positive-depth shell. This does not assert that the whole shell is a graph. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₅ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

def capAngleParameter₅ (θ : ℝ) : ℝ := (Real.cos θ / Real.sin θ)/2

theorem capAngleParameter_pos₅ {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi/2) :
    0 < capAngleParameter₅ θ := by
  unfold capAngleParameter₅
  exact div_pos (div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθπ⟩)
    (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos]))) (by norm_num)

theorem capAngleParameter_lt₅ {θ β : ℝ} (hβ : 0 < β) (hβα : β < θ) (hθπ : θ < Real.pi/2) :
    capAngleParameter₅ θ < capAngleParameter₅ β := by
  have hθ := hβ.trans hβα
  have hsθ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hsβ := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  have hcot : Real.cos θ/Real.sin θ < Real.cos β/Real.sin β := by
    apply (div_lt_div_iff₀ hsθ hsβ).mpr
    have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hβα) (show θ-β < Real.pi by linarith [Real.pi_pos])
    rw [Real.sin_sub] at h
    linarith
  unfold capAngleParameter₅
  linarith

theorem normalized_barrier_eq₅ (a b θ u v : ℝ) :
    orientedTopBarrier a b θ ⟨a+(b-a)*u,(b-a)*v⟩ =
      (b-a)^2*(u*(1-u)-v^2-2*capAngleParameter₅ θ*v) := by
  unfold orientedTopBarrier capAngleParameter₅
  change (a+(b-a)*u-a)*(b-(a+(b-a)*u))-((b-a)*v)^2-(b-a)*(Real.cos θ/Real.sin θ)*((b-a)*v) = _
  ring

theorem capHeight_nonneg₅ {c u : ℝ} (hc : 0 < c) (hu : u ∈ interval) : 0 ≤ circularCapHeight c u := by
  have h : c^2 ≤ c^2+u*(1-u) := le_add_of_nonneg_right (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
  have hh := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq hc.le] at hh
  exact sub_nonneg.mpr hh

theorem capHeight_sign₅ {c u v : ℝ} (hc : 0 < c) (hu : u ∈ interval) (hv : 0 ≤ v) :
    (0 < u*(1-u)-v^2-2*c*v ↔ v < circularCapHeight c u) ∧
    (u*(1-u)-v^2-2*c*v ≤ 0 ↔ circularCapHeight c u ≤ v) := by
  let H := circularCapHeight c u
  have hH : 0 ≤ H := capHeight_nonneg₅ hc hu
  have he : u*(1-u) = H^2+2*c*H := by
    have h := circularCapHeight_circle hu c
    change (u-1/2)^2+(H+c)^2=c^2+1/4 at h
    nlinarith
  have hf : u*(1-u)-v^2-2*c*v = (H-v)*(H+v+2*c) := by rw [he]; ring
  have hpos : 0 < H+v+2*c := by linarith
  change (0 < u*(1-u)-v^2-2*c*v ↔ v < H) ∧ (u*(1-u)-v^2-2*c*v ≤ 0 ↔ H ≤ v)
  rw [hf]
  constructor
  · constructor
    · intro h; by_contra! hn; exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hpos.le)) h
    · intro h; exact mul_pos (sub_pos.mpr h) hpos
  · constructor
    · intro h; by_contra! hn; exact h.not_gt (mul_pos (sub_pos.mpr hn) hpos)
    · intro h; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos.le

/-- Uniform, strictly positive coefficient of the linear tip-width bound. -/
theorem fixed_cap_width₅ {θ η : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθπ : θ < Real.pi/2) :
    let c := capAngleParameter₅ θ
    let d := capAngleParameter₅ (θ-η)
    let q := (d-c)/(2*(2*d+1)^2)
    0 < q ∧ ∀ u ∈ interval, q*tentWidth u ≤ circularCapHeight c u-circularCapHeight d u := by
  intro c d q
  have hc : 0 < c := capAngleParameter_pos₅ (by linarith) hθπ
  have hcd : c < d := capAngleParameter_lt₅ (by linarith) (by linarith) hθπ
  have hd := hc.trans hcd
  refine ⟨?_,fun u hu => circularCapHeight_sub_lower hc hcd hu⟩
  dsimp only [q]
  exact div_pos (sub_pos.mpr hcd) (by positivity)

/-- Shell attached to the actual selected stop, with one index per actual
child and one actual cut per index. -/
def RegularMedialStoppingTree.shell₅ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) : Set Plane :=
  let A := T.activeSignedNode₃ hα hαπ hx
  (A.chart.toOpenCutSide hα hαπ).shell₅ (fun y : {y : T.StopNode // y.val ∈ T.child x.val} =>
    (T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)).chart.toOpenCutSide hα hαπ)

/-- Guard points in the outward region belong to the actual incident shell. -/
theorem RegularMedialStoppingTree.guard_mem_shell₅ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    let A := T.activeSignedNode₃ hα hαπ hx
    ∀ w ∈ topGuard₅ P x.val A.chart.pole A.chart.a A.chart.b (α-η),
      0 < orientedTopBarrier A.chart.a A.chart.b α (signedSupportChart x.val A.chart.pole w) →
      w ∈ T.shell₅ hα hαπ hx := by
  intro A w hw hF
  change w ∈ (A.chart.toOpenCutSide hα hαπ).outward \ ⋃ y : {y : T.StopNode // y.val ∈ T.child x.val},
    ((T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)).chart.toOpenCutSide hα hαπ).outward ∪
      cutInterior (T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)).σ
  refine ⟨?_,?_⟩
  · change w ∈ actualSignedOutward P x.val A.z.val A.chart.pole A.chart.a A.chart.b α
    refine Or.inl ⟨⟨ball_clearance_subset P x.val hw.1,hw.1⟩,?_⟩
    change 0 < signedSupportPolynomial x.val A.chart.pole A.chart.a A.chart.b α w
    rw [chart_ball_polynomial₂ A.chart.pole_mem.1 hw.1]
    have hn : e₅.symm w-e₅.symm A.chart.pole ≠ 0 := by
      intro h
      have h' := e₅.symm.injective (sub_eq_zero.mp h)
      exact (mem_ball.mp hw.1).ne (h'.symm ▸ mem_sphere.mp A.chart.pole_mem.1)
    exact mul_pos (Complex.normSq_pos.mpr hn) hF
  · intro h
    obtain ⟨y,hy⟩ := mem_iUnion.mp h
    have hya := T.child_active₅ hx y.property
    let B := T.activeSignedNode₃ hα hαπ hya
    have H := A.uniform_guard₅ hx hya y.property hlo hhi hα hαπ hgap hη hηlo hηα
    change w ∈ (B.chart.toOpenCutSide hα hαπ).outward ∪ cutInterior B.σ at hy
    rcases hy with hy|hy
    · apply disjoint_left.mp H.1 hw
      rw [T.actualSide_active₃ hα hαπ hya]
      exact hy
    · exact disjoint_left.mp (H.2 B.σ B.σmem) hw hy

/-- In the normalized coordinates the whole strict band between the two
fixed circular caps is present in the incident shell. -/
theorem RegularMedialStoppingTree.two_cap_band_in_shell₅ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let a := A.chart.a
    let b := A.chart.b
    ∀ u ∈ Ioo (0:ℝ) 1, ∀ v : ℝ,
      circularCapHeight (capAngleParameter₅ (α-η)) u < v →
      v < circularCapHeight (capAngleParameter₅ α) u →
      ∃ w ∈ T.shell₅ hα hαπ hx,
        signedSupportChart x.val A.chart.pole w = ⟨a+(b-a)*u,(b-a)*v⟩ := by
  intro A a b u hu v hv₁ hv₂
  have hc := capAngleParameter_pos₅ hα hαπ
  have hd := capAngleParameter_pos₅ (show 0 < α-η by linarith) (show α-η < Real.pi/2 by linarith)
  have hu' : u ∈ interval := ⟨hu.1.le,hu.2.le⟩
  have hv : 0 < v := (capHeight_nonneg₅ hd hu').trans_lt hv₁
  let z : ℂ := ⟨a+(b-a)*u,(b-a)*v⟩
  have hab : a < b := A.chart.ab
  have hz : 0 < z.im := mul_pos (sub_pos.mpr hab) hv
  have hr := clearance_pos hp.1 hproper x.property.1.1
  have hq := chart_pole_ne_center₂ hr A.chart.pole_mem.1
  have him := bishopMobius_image_ball hq
  have hzmem : z ∈ bishopMobius (e₅.symm x.val) (e₅.symm A.chart.pole) ''
    ball (e₅.symm x.val) ‖e₅.symm A.chart.pole-e₅.symm x.val‖ := by rw [him]; exact hz
  obtain ⟨w,hw,he⟩ := hzmem
  have hwb : e₅ w ∈ ball x.val (clearance P x.val) := by
    have h := mem_ball.mp hw
    rw [chart_norm_radius₂ A.chart.pole_mem.1] at h
    apply mem_ball.mpr
    calc
      dist (e₅ w) x.val = dist (e₅ w) (e₅ (e₅.symm x.val)) := by rw [e₅.apply_symm_apply]
      _ = dist w (e₅.symm x.val) := e₅.isometry.dist_eq _ _
      _ < clearance P x.val := h
  have hJ : signedSupportChart x.val A.chart.pole (e₅ w) = z := by
    unfold signedSupportChart
    rw [e₅.symm_apply_apply]
    exact he
  have hgap₁ := (capHeight_sign₅ hd hu' hv.le).2.mpr hv₁.le
  have hgap₂ := (capHeight_sign₅ hc hu' hv.le).1.mpr hv₂
  refine ⟨e₅ w,T.guard_mem_shell₅ hlo hhi hα hαπ hgap hη hηlo hηα hx _ ⟨hwb,?_⟩ ?_,hJ⟩
  · rw [hJ]
    dsimp only [z]
    rw [normalized_barrier_eq₅]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (b-a)) hgap₁
  · rw [hJ]
    dsimp only [z]
    rw [normalized_barrier_eq₅]
    exact mul_pos (pow_pos (sub_pos.mpr hab) 2) hgap₂

/-- Actual component containment for the R4 family (or any family containing
all positive cuts). No assumption about the lower edge. -/
theorem RegularMedialStoppingTree.component_subset_actual_shell₅ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) {R : Set Plane}
    (hR : ∀ γ ∈ T.positiveCuts, R ⊆ P \ cutInterior γ)
    {p : Plane} (hpR : p ∈ R) (hpS : p ∈ T.shell₅ hα hαπ hx) :
    connectedComponentIn R p ⊆ T.shell₅ hα hαπ hx := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let B (y : {y : T.StopNode // y.val ∈ T.child x.val}) := T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)
  exact (A.chart.toOpenCutSide hα hαπ).component_subset_shell₅
    (fun y => (B y).chart.toOpenCutSide hα hαπ)
    (hR A.σ (mem_iUnion₂.mpr ⟨x,hx,A.σmem⟩))
    (fun y => hR (B y).σ (mem_iUnion₂.mpr ⟨y.val,T.child_active₅ hx y.property,(B y).σmem⟩)) hpR hpS

/-- Exact component reduction for the complete family, including normalized
root cuts. If later proofs show shell subset and connectedness, the
intersection can be removed. -/
theorem RegularMedialStoppingTree.component_eq_remainder_shell₅ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) (Rroot : Set Curve)
    {p : Plane} (hpR : p ∈ remainder P (Rroot ∪ T.positiveCuts))
    (hpS : p ∈ T.shell₅ hα hαπ hx) :
    connectedComponentIn (remainder P (Rroot ∪ T.positiveCuts)) p =
      connectedComponentIn (remainder P (Rroot ∪ T.positiveCuts) ∩ T.shell₅ hα hαπ hx) p := by
  let R := remainder P (Rroot ∪ T.positiveCuts)
  have hR (γ : Curve) (hγ : γ ∈ T.positiveCuts) : R ⊆ P \ cutInterior γ := by
    intro w hw
    exact ⟨hw.1,fun h => hw.2 (mem_iUnion₂.mpr ⟨γ,Or.inr hγ,h⟩)⟩
  have hsub := T.component_subset_actual_shell₅ hα hαπ hx hR hpR hpS
  apply subset_antisymm _ (connectedComponentIn_mono p inter_subset_left)
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hpR) (fun _ hw => ⟨connectedComponentIn_subset _ _ hw,hsub hw⟩)

/-- The mathematical shell formula using the actual selected side and the
whole actual child cut family, rather than chosen representative curves. -/
theorem RegularMedialStoppingTree.shell_eq_actual_sides₅ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) :
    T.shell₅ hα hαπ hx = T.actualSide₃ hα hαπ x \ ⋃ y : {y : T.StopNode // y.val ∈ T.child x.val},
      (T.actualSide₃ hα hαπ y.val ∪ cutUnion (T.cuts y.val)) := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let I := {y : T.StopNode // y.val ∈ T.child x.val}
  let B (y : I) := T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)
  have hcuts (y : I) : cutUnion (T.cuts y.val) = cutInterior (B y).σ := by
    obtain ⟨σ,_,huniq⟩ := T.unique_cut_at_active (T.child_active₅ hx y.property)
    ext w
    constructor
    · intro hw
      obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hw
      rwa [(huniq τ hτ).trans (huniq (B y).σ (B y).σmem).symm] at hwτ
    · intro hw
      exact mem_iUnion₂.mpr ⟨(B y).σ,(B y).σmem,hw⟩
  rw [T.actualSide_active₃ hα hαπ hx]
  change (A.chart.toOpenCutSide hα hαπ).outward \ ⋃ y : I,
    ((B y).chart.toOpenCutSide hα hαπ).outward ∪ cutInterior (B y).σ = _
  have he (y : I) : T.actualSide₃ hα hαπ y.val ∪ cutUnion (T.cuts y.val) =
      ((B y).chart.toOpenCutSide hα hαπ).outward ∪ cutInterior (B y).σ := by
    rw [T.actualSide_active₃ hα hαπ (T.child_active₅ hx y.property),hcuts y]
  simp only [he]
  rfl

end
end Mo510489
