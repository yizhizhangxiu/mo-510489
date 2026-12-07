import Mo510489.BishopShellForwardSupport
import Mo510489.BishopActualChildCap

/-! A uniform chord-slope bound for ACTUAL immediate child cuts in the
stored parent chart. It is independent of the side of the curve selected
as the interior of the shell. Candidate; not kernel-checked here. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000

/-- Chords of a circular arc confined to a strictly upper strip. -/
theorem upper_circle_chord_bound₈ {C u v : ℂ} {R c : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hu : u ∈ sphere C R) (hv : v ∈ sphere C R)
    (huY : R*c ≤ (u-C).im) (hvY : R*c ≤ (v-C).im) :
    |(u-v).im| ≤ (1/c)*|(u-v).re| := by
  let X := (u-C).re
  let Y := (u-C).im
  let X' := (v-C).re
  let Y' := (v-C).im
  have hsq (w : ℂ) (hw : w ∈ sphere C R) : (w-C).re^2+(w-C).im^2 = R^2 := by
    have h := congrArg (fun t : ℝ => t^2) (mem_sphere.mp hw)
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply] at h
    simpa [pow_two] using h
  have hX : |X| ≤ R := (Complex.abs_re_le_norm (u-C)).trans_eq (by rw [← dist_eq_norm]; exact mem_sphere.mp hu)
  have hX' : |X'| ≤ R := (Complex.abs_re_le_norm (v-C)).trans_eq (by rw [← dist_eq_norm]; exact mem_sphere.mp hv)
  have he : (Y-Y')*(Y+Y') = -((X-X')*(X+X')) := by
    have h1 := hsq u hu
    have h2 := hsq v hv
    dsimp [X,Y,X',Y']
    simp only [Complex.sub_re,Complex.sub_im] at h1 h2 ⊢
    nlinarith only [h1,h2]
  have ha := congrArg abs he
  simp only [abs_mul,abs_neg] at ha
  have hY : R*c ≤ Y := huY
  have hY' : R*c ≤ Y' := hvY
  have hsum : 2*R*c ≤ Y+Y' := calc
    2*R*c = R*c + R*c := by ring
    _ ≤ Y+Y' := add_le_add hY hY'
  have hXsum : |X+X'| ≤ 2*R := calc
    _ ≤ |X| + |X'| := abs_add_le X X'
    _ ≤ R+R := add_le_add hX hX'
    _ = 2*R := by ring
  have hsumpos : 0 ≤ Y+Y' := (mul_nonneg (mul_nonneg (by norm_num) hR.le) hc.le).trans hsum
  rw [abs_of_nonneg hsumpos] at ha
  have hle : |Y-Y'| *(2*R*c) ≤ |X-X'| *(2*R) := calc
    _ ≤ |Y-Y'| *(Y+Y') := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |X-X'| *|X+X'| := ha
    _ ≤ |X-X'| *(2*R) := mul_le_mul_of_nonneg_left hXsum (abs_nonneg _)
  have hle' : |Y-Y'| *c ≤ |X-X'| := by
    apply le_of_mul_le_mul_right _ (show 0 < 2*R by positivity)
    calc
      _ = |Y-Y'| *(2*R*c) := by ring
      _ ≤ |X-X'| *(2*R) := hle
  have hfin : |Y-Y'| ≤ (1/c)*|X-X'| := by
    rw [one_div,mul_comm (c⁻¹),← div_eq_mul_inv]
    exact (le_div_iff₀ hc).mpr hle'
  simpa [X,Y,X',Y',Complex.sub_re,Complex.sub_im] using hfin

/-- The tilt and bend angles add to at most α. The entire rotated short
cap (including points below the real axis) has uniformly bounded chords. -/
theorem rotated_cap_chord_bound₈ {m : ℂ} {h φ γ α : ℝ}
    (hh : 0 < h) (hγ : 0 < γ) (hangle : |φ|+γ ≤ α) (hαπ : α < Real.pi/2)
    {s t : ℝ} (hs : s ∈ interval) (ht : t ∈ interval) :
    let g (u : ℝ) := m+exp ((φ:ℂ)*I)*halfPlaneBentArc (-h) h γ u
    |(g s-g t).im| ≤ (1/Real.cos α)*|(g s-g t).re| := by
  intro g
  have hα : 0 < α := lt_of_lt_of_le (by linarith [abs_nonneg φ]) hangle
  have hγπ : γ < Real.pi/2 := lt_of_le_of_lt (by linarith [abs_nonneg φ]) hαπ
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hαπ⟩
  let R := arcRadius (-h) h γ
  let C := m+exp ((φ:ℂ)*I)*halfPlaneArcCenter (-h) h γ
  have hR : 0 < R := arcRadius_pos (by linarith) hγ hγπ
  have hrep (u : ℝ) : g u-C = (R:ℂ)*I*exp (((φ-γ*(2*u-1):ℝ):ℂ)*I) := by
    have he : (((φ-γ*(2*u-1):ℝ):ℂ)*I) = (φ:ℂ)*I+((-(γ*(2*u-1)):ℝ):ℂ)*I := by push_cast; ring
    dsimp only [g,C,R]
    rw [halfPlaneBentArc_eq_exp,he,Complex.exp_add]
    ring
  have hbd (u : ℝ) (hu : u ∈ interval) : g u ∈ sphere C R ∧ R*Real.cos α ≤ (g u-C).im := by
    have hθ : |φ-γ*(2*u-1)| ≤ α := calc
      _ ≤ |φ|+|γ*(2*u-1)| := abs_sub _ _
      _ ≤ |φ|+γ := by
        have hunit : |2*u-1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
        have hmul : γ * |2*u-1| ≤ γ := calc
          _ ≤ γ * 1 := mul_le_mul_of_nonneg_left hunit hγ.le
          _ = γ := mul_one γ
        rw [abs_mul,abs_of_pos hγ]
        linarith [hmul]
      _ ≤ α := hangle
    have hcos' := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (φ-γ*(2*u-1))) (show α ≤ Real.pi by linarith [Real.pi_pos]) hθ
    rw [Real.cos_abs] at hcos'
    constructor
    · rw [mem_sphere,dist_eq_norm,hrep,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,Complex.norm_I,Complex.norm_exp_ofReal_mul_I,mul_one,mul_one]
    · let θ : ℝ := φ-γ*(2*u-1)
      have hE : (exp ((θ:ℂ)*I)).re = Real.cos θ :=
        Complex.exp_ofReal_mul_I_re θ
      have hRIre : ((R:ℂ)*I).re = 0 := by simp [Complex.mul_re]
      have hRIim : ((R:ℂ)*I).im = R := by simp [Complex.mul_im]
      have him : (g u-C).im = R * Real.cos θ := by
        rw [hrep]
        change (((R:ℂ)*I)*exp ((θ:ℂ)*I)).im = R * Real.cos θ
        rw [Complex.mul_im,hRIre,hRIim,hE,zero_mul,zero_add]
      rw [him]
      exact mul_le_mul_of_nonneg_left hcos' hR.le
  exact upper_circle_chord_bound₈ hR hcos (hbd s hs).1 (hbd t ht).1 (hbd s hs).2 (hbd t ht).2

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- Actual child cut slope in the exact stored parent chart. No visibility
restriction (w inside the parent disk) remains in this estimate. -/
theorem ActiveSignedNode₃.child_cut_chord_bound₈ {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x y : T.StopNode} (A : ActiveSignedNode₃ T x)
    (hx : x ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {τ : Curve} (hτ : τ ∈ T.cuts y) {p q : Plane} (hpτ : p ∈ cutInterior τ) (hqτ : q ∈ cutInterior τ) :
    let J := signedSupportChart x.val A.chart.pole
    |(J p-J q).im| ≤ (1/Real.cos (2*α))*|(J p-J q).re| := by
  intro J
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  obtain ⟨hout,_,⟨a,b,_,hpair⟩,_⟩ := (T.child_spec X).2.1 y.val hxy
  let Y : ↥(medialAxis P \ {x.val}) := ⟨y.val,hout.1⟩
  obtain ⟨z,hz⟩ := hp.exists_outward_at_two_contacts
    ⟨T.root.property,Ne.symm y.property.2⟩ y.property.1 hproper hpair
  obtain ⟨u,v,_,huv⟩ := T.active_pair₃ hx
  have hbranch := hp.outward_branch_unique₃ hproper x.property.1
    ⟨T.root.property,Ne.symm x.property.2⟩ A.outward hout ⟨u,v,huv⟩
  have hBeq : medialBranchOf A.z = medialBranchOf Y := by
    apply Subtype.ext
    change connectedComponentIn (medialAxis P \ {x.val}) A.z.val =
      connectedComponentIn (medialAxis P \ {x.val}) y.val
    first | exact connectedComponentIn_eq hbranch | exact (connectedComponentIn_eq hbranch).symm
  have hsEq : A.chart.pole = T.pole X (medialBranchOf Y) := by rw [A.pole_eq,hBeq]
  have hθ₀ := hlo.trans (T.threshold_bounds X).1
  have hθ₁ := (T.threshold_bounds X).2.trans_le hgap
  have hε : Real.arcsin (T.threshold X) < α := by
    have hh := Real.arcsin_lt_arcsin (show -1 ≤ T.threshold X by linarith) hθ₁ (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hαπ.le] at hh
  have hlow := T.child_farArc_lower₆ hhi X Y hxy
  obtain ⟨δ,φ,hδ,hε',hh,_,_,_,hcap⟩ :=
    T.lower_child_cut_is_upward_cap hhi hαπ X Y hxy z hz hlow hε
  have hτ' : τ ∈ T.cuts ⟨Y.val,Y.property.1,hout.child_ne_root T.root.property⟩ := hτ
  obtain ⟨p',⟨s,hs,rfl⟩,hp'⟩ := hcap τ hτ' (mem_image_of_mem _ hpτ)
  obtain ⟨q',⟨t,ht,rfl⟩,hq'⟩ := hcap τ hτ' (mem_image_of_mem _ hqτ)
  have hpEq := hp'.symm
  have hqEq := hq'.symm
  -- Identical parent pole; both points lie on one and the same short cap.
  change |(signedSupportChart x.val A.chart.pole p-signedSupportChart x.val A.chart.pole q).im| ≤
    (1/Real.cos (2*α))*|(signedSupportChart x.val A.chart.pole p-signedSupportChart x.val A.chart.pole q).re|
  rw [hsEq]
  unfold signedSupportChart
  rw [hpEq,hqEq]
  exact rotated_cap_chord_bound₈ (α := 2*α) hh (by linarith [abs_nonneg φ]) (by linarith) hsmall (mem_Icc_of_Ioo hs) (mem_Icc_of_Ioo ht)

end
end Mo510489
