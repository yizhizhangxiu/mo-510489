import Mo510489.BishopChildChartPole
import Mo510489.BishopUnitBentCap
import Mo510489.BishopActiveTopCut
import Mo510489.BishopChordBarrier

/-! # The lower-semicircle case for the actual directed child crosscut -/

namespace Mo510489

open Set Metric Complex
open OMA.S_mo_510489 (Plane Curve)

noncomputable section

set_option maxHeartbeats 600000 in
theorem RegularMedialStoppingTree.signed_child_cut_model {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hhi : hi ≤ 1/2) (hαπ : α < Real.pi/2) (u : ℝ) (hu : u = 1 ∨ u = -1)
    (x : medialAxis P) (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    (z : ↥(medialAxis P \ {y.val})) (hz : OutwardMedialStep P T.root.val y.val z.val) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let s := T.pole x (medialBranchOf y)
    let M := fun w : Plane => bishopMobius (e x.val) (e s) (e w)
    let C := bishopDiskCenter (e x.val) (e s) (e y.val) (clearance P y.val)
    let R := bishopDiskRadius (e x.val) (e s) (e y.val) (clearance P y.val)
    let ε := Real.arcsin (T.threshold x)
    (∀ w ∈ rootMedialFarArc hp x.property hproper y, ((u:ℂ)*(M w-C)).im < 0) → ε < α →
    ∃ δ φ : ℝ, 0 < δ ∧ ε = δ+|φ| ∧
      let E := exp ((φ:ℂ)*I)
      let k := (u:ℂ)*((R:ℂ)*(-I)*E)
      let m := C+k*Real.cos δ
      let h := R*Real.sin δ
      0 < h ∧ 0 ≤ Real.cos φ ∧ m.im-h*Real.sin φ ≤ 0 ∧ m.im+h*Real.sin φ ≤ 0 ∧
      ∀ τ ∈ T.cuts ⟨y.val,y.property.1,((T.child_spec x).2.1 y.val hy).1.child_ne_root T.root.property⟩,
        if u = 1 then M '' cutInterior τ ⊆ (fun w => m+E*w) '' (halfPlaneBentArc (-h) h (α-δ) '' Ioo 0 1)
        else ∀ w ∈ cutInterior τ, (M w).im ≤ 0 := by
  intro e s M C R ε hlow hεα
  obtain ⟨hout,_,⟨a₀,b₀,hab₀,hpair₀⟩,_⟩ := (T.child_spec x).2.1 y.val hy
  have hrP := T.root.property
  have hθ := (T.controlled_child_endpoint hhi x y hy).1
  have hs := T.pole_spec x (medialBranchOf y)
  have hsafe := hs.2 y (mem_connectedComponentIn y.property)
  have hsR := hs.1.1
  have hsne : s ≠ x.val := dist_pos.mp
    ((clearance_pos hp.1 hproper x.property.1).trans_eq (mem_sphere.mp hsR).symm)
  have hY : 0 < clearance P y.val := clearance_pos hp.1 hproper y.property.1.1
  have hD : 0 < diskPolePower (e s) (e y.val) (clearance P y.val) := by
    have hh := lt_of_not_ge (fun h => hsafe (mem_closedBall.mpr h))
    rw [← e.isometry.dist_eq,dist_comm (e s),dist_eq_norm] at hh
    exact sub_pos.mpr ((sq_lt_sq₀ hY.le (norm_nonneg _)).mpr hh)
  have hR : 0 < R := by
    change 0 < (2*‖e s-e x.val‖)*clearance P y.val / diskPolePower (e s) (e y.val) (clearance P y.val)
    exact div_pos (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr (e.injective.ne hsne)))) hY) hD
  have hnear (a : Plane) (ha : a ∈ medialContacts P y.val) := contact_mem_rootMedialFarArc hp x.property hproper y ha
  have hsnot {w : Plane} (hw : w ∈ closedBall y.val (clearance P y.val)) : e w ≠ e s :=
    fun h => hsafe (show s ∈ closedBall y.val (clearance P y.val) from (e.injective h) ▸ hw)
  have hfront (a : Plane) (ha : a ∈ frontier P) (hna : e a ≠ e s) : (M a).im ≤ 0 := by
    by_contra! h
    have hh := (bishopMobius_im_pos_iff hna).mp h
    have hs' : ‖e s-e x.val‖ = clearance P x.val := by
      rw [← dist_eq_norm,e.isometry.dist_eq]
      exact mem_sphere.mp hsR
    rw [hs',← dist_eq_norm,e.isometry.dist_eq] at hh
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) ha
      (ball_clearance_subset P x.val (mem_ball.mpr hh))
  have hu2 : (u:ℂ)*(u:ℂ) = 1 := by rcases hu with he|he <;> norm_num [he]
  have hun : (u:ℂ) ≠ 0 := by rcases hu with he|he <;> norm_num [he]
  have hM (w : Plane) : ((u:ℂ)*M w).re = u*(M w).re := by simp [Complex.mul_re]
  have hsort : ∃ a b : Plane, medialContacts P y.val = {a,b} ∧ ((u:ℂ)*M a).re < ((u:ℂ)*M b).re := by
    have ha : a₀ ∈ medialContacts P y.val := hpair₀ ▸ mem_insert _ _
    have hb : b₀ ∈ medialContacts P y.val := hpair₀ ▸ mem_insert_of_mem _ rfl
    have hne : (M a₀).re ≠ (M b₀).re := by
      intro he
      have hh := normalized_farArc_chord_slope hp x.property hproper hsR y hsafe
        ((T.threshold_bounds x).2.le.trans hhi) hθ.le a₀ (hnear a₀ ha) b₀ (hnear b₀ hb)
      change |(M a₀-M b₀).im| ≤ _ * |(M a₀-M b₀).re| at hh
      rw [Complex.sub_re,he,sub_self,abs_zero,mul_zero,abs_nonpos_iff,Complex.sub_im] at hh
      have heq : M a₀ = M b₀ := Complex.ext he (sub_eq_zero.mp hh)
      apply hab₀
      apply e.injective
      have inv := congrArg (bishopMobiusInverse (e x.val) (e s)) heq
      rwa [bishopMobiusInverse_bishopMobius (e.injective.ne hsne) (hsnot (sphere_subset_closedBall ha.2)),
        bishopMobiusInverse_bishopMobius (e.injective.ne hsne) (hsnot (sphere_subset_closedBall hb.2))] at inv
    have hne' : ((u:ℂ)*M a₀).re ≠ ((u:ℂ)*M b₀).re := by
      rw [hM,hM]
      exact fun h => hne (mul_left_cancel₀ (by exact_mod_cast hun) h)
    rcases lt_or_gt_of_ne hne' with h|h
    · exact ⟨a₀,b₀,hpair₀,h⟩
    · exact ⟨b₀,a₀,hpair₀.trans (by ext p; simp [or_comm]),h⟩
  obtain ⟨a,b,hpair,hab⟩ := hsort
  have ha : a ∈ medialContacts P y.val := hpair ▸ mem_insert _ _
  have hb : b ∈ medialContacts P y.val := hpair ▸ mem_insert_of_mem _ rfl
  obtain ⟨δ,φ,hδ,hε,hA,hB,hA',hB'⟩ := T.signed_child_chord hhi x y hy u hu hpair
    (by rw [← mul_sub]; exact (hlow a (hnear a ha)).le)
    (by rw [← mul_sub]; exact (hlow b (hnear b hb)).le) hab
  let E := exp ((φ:ℂ)*I)
  let k := (u:ℂ)*((R:ℂ)*(-I)*E)
  let m := C+k*Real.cos δ
  let h := R*Real.sin δ
  have hδα : δ < α := by linarith [abs_nonneg φ]
  have hα : 0 < α := hδ.trans hδα
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (by
    have hh : |φ| < Real.pi/2 := by linarith
    exact abs_lt.mp hh)
  have hh : 0 < h := mul_pos hR (Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos]))
  have hbelowA := hfront a ha.1 (hsnot (sphere_subset_closedBall ha.2))
  have hbelowB := hfront b hb.1 (hsnot (sphere_subset_closedBall hb.2))
  change (u:ℂ)*M a = (u:ℂ)*C+(R:ℂ)*(-I)*E*Real.cos δ - (h:ℂ)*E at hA
  change (u:ℂ)*M b = (u:ℂ)*C+(R:ℂ)*(-I)*E*Real.cos δ + (h:ℂ)*E at hB
  have hA₁ : M a = m - (u:ℂ)*(h:ℂ)*E := calc
    _ = (u:ℂ)*((u:ℂ)*M a) := by rw [← mul_assoc,hu2,one_mul]
    _ = _ := by rw [hA]; dsimp only [m,k]; linear_combination C * hu2
  have hB₁ : M b = m + (u:ℂ)*(h:ℂ)*E := calc
    _ = (u:ℂ)*((u:ℂ)*M b) := by rw [← mul_assoc,hu2,one_mul]
    _ = _ := by rw [hB]; dsimp only [m,k]; linear_combination C * hu2
  have hiA : (M a).im = m.im-u*h*Real.sin φ := by
    rw [hA₁]
    simp only [E,Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.exp_ofReal_mul_I_im]
    ring
  have hiB : (M b).im = m.im+u*h*Real.sin φ := by
    rw [hB₁]
    simp only [E,Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.exp_ofReal_mul_I_im]
    ring
  rw [hiA] at hbelowA
  rw [hiB] at hbelowB
  have hA₀ : m.im-h*Real.sin φ ≤ 0 := by
    rcases hu with he|he
    · simpa only [he,one_mul] using hbelowA
    · rw [he] at hbelowB
      linarith only [hbelowB]
  have hB₀ : m.im+h*Real.sin φ ≤ 0 := by
    rcases hu with he|he
    · simpa only [he,one_mul] using hbelowB
    · rw [he] at hbelowA
      linarith only [hbelowA]
  refine ⟨δ,φ,hδ,hε,hh,hcos.le,hA₀,hB₀,?_⟩
  have hv : C-k ∈ sphere C R := by
    rw [mem_sphere,dist_eq_norm,sub_sub_cancel_left,norm_neg]
    rcases hu with he|he <;> simp [he,k,E,Complex.norm_exp_ofReal_mul_I,abs_of_pos hR]
  have hvup : 0 < ((u:ℂ)*((C-k)-C)).im := by
    rw [sub_sub_cancel_left,mul_neg]
    change 0 < (-((u:ℂ)*((u:ℂ)*((R:ℂ)*(-I)*E)))).im
    rw [← mul_assoc,hu2,one_mul]
    simpa [E,Complex.mul_im,Complex.mul_re,Complex.exp_ofReal_mul_I_re] using mul_pos hR hcos
  have hz' : z.val ∉ connectedComponentIn (medialAxis P \ {y.val}) x.val := by
    rw [← connectedComponentIn_eq (hout.parent_on_root_side hp hrP x.property)]
    exact hz.2
  obtain ⟨p,hpS,hpE,hpN⟩ := hp.exists_childPole_of_opposite_side x.property hproper y.property hsR hsafe
    (fun w => ((u:ℂ)*(w-C)).im) hlow (C-k) hv hvup
  change M p = C-k at hpE
  have hps := hsnot (sphere_subset_closedBall hpS)
  have hpy : e p ≠ e y.val := e.injective.ne (dist_pos.mp (hY.trans_eq (mem_sphere.mp hpS).symm))
  obtain ⟨d,j,hd,H⟩ := bishopMobius_nested_charts (e.injective.ne hsne) hD hps
    (by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hpS)
  have hk : k ≠ 0 := by
    refine mul_ne_zero hun (mul_ne_zero (mul_ne_zero ?_ (neg_ne_zero.mpr I_ne_zero)) (Complex.exp_ne_zero _))
    exact_mod_cast hR.ne'
  let l := Real.sin δ/(1+Real.cos δ)
  have hl : 0 < l := by
    have hc := Real.cos_pos_of_mem_Ioo (show δ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos],hδα.trans hαπ⟩)
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])) (by positivity)
  have hpa : e a ≠ e p := by
    intro he
    have h := hlow a (hnear a ha)
    have he' : M a = M p := congrArg M (e.injective he)
    rw [he',hpE] at h
    exact hvup.not_gt h
  have hpb : e b ≠ e p := by
    intro he
    have h := hlow b (hnear b hb)
    have he' : M b = M p := congrArg M (e.injective he)
    rw [he',hpE] at h
    exact hvup.not_gt h
  have Ha := H (e a) (hsnot (sphere_subset_closedBall ha.2)) hpa
  have Hb := H (e b) (hsnot (sphere_subset_closedBall hb.2)) hpb
  change bishopMobius C (M p) (M a) = d*bishopMobius (e y.val) (e p) (e a)+j at Ha
  change bishopMobius C (M p) (M b) = d*bishopMobius (e y.val) (e p) (e b)+j at Hb
  have hf := rotated_gap_tip_coordinate (C := C) hk hδ (hδα.trans hαπ)
  change (u:ℂ)*M a = (u:ℂ)*C+(R:ℂ)*(-I)*E*exp ((-δ:ℂ)*I) at hA'
  change (u:ℂ)*M b = (u:ℂ)*C+(R:ℂ)*(-I)*E*exp ((δ:ℂ)*I) at hB'
  have hA₂ : M a = C+k*exp ((-δ:ℂ)*I) := calc
    _ = (u:ℂ)*((u:ℂ)*M a) := by rw [← mul_assoc,hu2,one_mul]
    _ = _ := by rw [hA']; dsimp only [k]; linear_combination C * hu2
  have hB₂ : M b = C+k*exp ((δ:ℂ)*I) := calc
    _ = (u:ℂ)*((u:ℂ)*M b) := by rw [← mul_assoc,hu2,one_mul]
    _ = _ := by rw [hB']; dsimp only [k]; linear_combination C * hu2
  rw [hpE,hA₂,hf.1] at Ha
  rw [hpE,hB₂,hf.2] at Hb
  let A := (bishopMobius (e y.val) (e p) (e a)).re
  let B := (bishopMobius (e y.val) (e p) (e b)).re
  have hAreal : d*A+j = -l := by
    have hu := congrArg Complex.re Ha
    simpa only [A,l,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hu.symm
  have hBreal : d*B+j = l := by
    have hu := congrArg Complex.re Hb
    simpa only [B,l,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hu.symm
  have hab' : A < B := by
    apply (mul_lt_mul_iff_of_pos_left hd).mp
    linarith
  let c : ↥(medialAxis P \ {T.root.val}) := ⟨y.val,y.property.1,hout.child_ne_root hrP⟩
  intro τ hτ
  have he := (T.cuts_spec c).cut_eq_bent_of_two_tips hp y.property.1
    ⟨hrP,Ne.symm c.property.2⟩ z.property hproper hz.2 hpS (hpN z hz') hpair hα hαπ hab' τ hτ
  have hpoints (v : Plane) (hv : v ∈ cutInterior τ) :
      ∃ t ∈ Ioo (0:ℝ) 1, M v ≠ C-k ∧
        bishopMobius C (C-k) (M v) = halfPlaneBentArc (-l) l α t := by
    have hv' := he ▸ hv
    obtain ⟨t,ht,htv⟩ := hv'
    have hu := halfPlaneBentArc_im_pos hab' hα hαπ ht
    have hu' : halfPlaneBentArc A B α t ≠ -I := fun h => by rw [h] at hu; norm_num at hu
    have hpv : e v ≠ e p := by
      have h0 := congrArg e htv
      change e (e.symm (bishopMobiusInverse (e y.val) (e p) (halfPlaneBentArc A B α t))) = e v at h0
      rw [e.apply_symm_apply] at h0
      exact h0 ▸ bishopMobiusInverse_ne_pole hpy hu'
    have hvs : e v ≠ e s := hsnot (ball_subset_closedBall (((T.cuts_spec c).1.2.2.1 τ hτ).2.2.2.2 hv))
    have hEq := H (e v) hvs hpv
    change bishopMobius C (M p) (M v) = d*bishopMobius (e y.val) (e p) (e v)+j at hEq
    have hvEq : e v = bishopMobiusInverse (e y.val) (e p) (halfPlaneBentArc A B α t) := by
      rw [← htv]
      exact e.apply_symm_apply _
    rw [hpE,hvEq,bishopMobius_bishopMobiusInverse hpy hu',
      ← halfPlaneBentArc_affine A B α t d j,hAreal,hBreal] at hEq
    have hn : M v ≠ C-k := by
      rw [← hpE]
      intro hvp
      have he := congrArg (bishopMobiusInverse (e x.val) (e s)) hvp
      change bishopMobiusInverse (e x.val) (e s) (bishopMobius (e x.val) (e s) (e v)) =
        bishopMobiusInverse (e x.val) (e s) (bishopMobius (e x.val) (e s) (e p)) at he
      rw [bishopMobiusInverse_bishopMobius (e.injective.ne hsne) hvs,
        bishopMobiusInverse_bishopMobius (e.injective.ne hsne) hps] at he
      exact hpv he
    exact ⟨t,ht,hn,hEq⟩
  rcases hu with hsign|hsign
  · rw [if_pos hsign]
    rintro w ⟨v,hv,rfl⟩
    obtain ⟨t,ht,hn,hEq⟩ := hpoints v hv
    have h₁ : k = (R:ℂ)*(-I)*E := by simp only [k,hsign,Complex.ofReal_one,one_mul]
    rw [h₁] at hn hEq
    simpa only [m,h₁,hsign,Complex.ofReal_one,one_mul] using lower_disk_bent_cut_in_rotated_cap hR hδ hδα hαπ t ht hn hEq
  · have hne : u ≠ 1 := by rw [hsign]; norm_num
    rw [if_neg hne]
    intro v hv
    obtain ⟨t,ht,hn,hEq⟩ := hpoints v hv
    have h₁ : k = (R:ℂ)*I*E := by simp [k,hsign]
    rw [h₁] at hn hEq
    exact upper_disk_bent_cut_below hR hcos.le hδ hδα hαπ
      (by simpa only [m,h₁] using hA₀) (by simpa only [m,h₁] using hB₀) t ht hn hEq

theorem RegularMedialStoppingTree.lower_child_cut_is_upward_cap {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hhi : hi ≤ 1/2) (hαπ : α < Real.pi/2)
    (x : medialAxis P) (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    (z : ↥(medialAxis P \ {y.val})) (hz : OutwardMedialStep P T.root.val y.val z.val) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let s := T.pole x (medialBranchOf y)
    let M := fun w : Plane => bishopMobius (e x.val) (e s) (e w)
    let C := bishopDiskCenter (e x.val) (e s) (e y.val) (clearance P y.val)
    let R := bishopDiskRadius (e x.val) (e s) (e y.val) (clearance P y.val)
    let ε := Real.arcsin (T.threshold x)
    (∀ w ∈ rootMedialFarArc hp x.property hproper y, (M w-C).im < 0) → ε < α →
    ∃ δ φ : ℝ, 0 < δ ∧ ε = δ+|φ| ∧
      let E := exp ((φ:ℂ)*I)
      let k := (R:ℂ)*(-I)*E
      let m := C+k*Real.cos δ
      let h := R*Real.sin δ
      0 < h ∧ 0 ≤ Real.cos φ ∧ m.im-h*Real.sin φ ≤ 0 ∧ m.im+h*Real.sin φ ≤ 0 ∧
      ∀ τ ∈ T.cuts ⟨y.val,y.property.1,((T.child_spec x).2.1 y.val hy).1.child_ne_root T.root.property⟩,
        M '' cutInterior τ ⊆ (fun w => m+E*w) '' (halfPlaneBentArc (-h) h (α-δ) '' Ioo 0 1) := by
  intro e s M C R ε hlow hεα
  simpa only [Complex.ofReal_one,one_mul,ite_true] using
    T.signed_child_cut_model hhi hαπ 1 (Or.inl rfl) x y hy z hz
      (by simpa only [Complex.ofReal_one,one_mul] using hlow) hεα

/-- For two consecutive positive-depth stops, the lower-semicircle case
of the child's far arc suffices for disjointness of the actual cuts. -/
theorem RegularMedialStoppingTree.disjoint_lower_child_cut {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hαπ : α < Real.pi/2)
    (x : ↥(medialAxis P \ {T.root.val})) (hx : x ∈ activeStopCenters P T.child T.root.val)
    (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    (z : ↥(medialAxis P \ {y.val})) (hz : OutwardMedialStep P T.root.val y.val z.val) :
    let X : medialAxis P := ⟨x.val,x.property.1⟩
    let e := Complex.orthonormalBasisOneI.repr.symm
    let s := T.pole X (medialBranchOf y)
    let M := fun w : Plane => bishopMobius (e x.val) (e s) (e w)
    let C := bishopDiskCenter (e x.val) (e s) (e y.val) (clearance P y.val)
    let ε := Real.arcsin (T.threshold X)
    (∀ w ∈ rootMedialFarArc hp X.property hproper y, (M w-C).im < 0) → ε < α →
    ∀ σ ∈ T.cuts x, ∀ τ ∈ T.cuts ⟨y.val,y.property.1,((T.child_spec X).2.1 y.val hy).1.child_ne_root T.root.property⟩,
      Disjoint (cutInterior σ) (cutInterior τ) := by
  intro X e s M C ε hlow hεα σ hσ τ hτ
  have hε : 0 < ε := by
    exact Real.arcsin_pos.mpr (hlo.trans (T.threshold_bounds X).1)
  have hα := hε.trans hεα
  have hout := ((T.child_spec X).2.1 y.val hy).1
  obtain ⟨m,hm,θ,hθ,hgap,_,_,hEq⟩ := T.active_top_cut hα hαπ hx y hout
  have hs := T.pole_spec X (medialBranchOf y)
  have hdir := (T.cuts_spec ⟨y.val,y.property.1,hout.child_ne_root T.root.property⟩).1.2.2.1 τ hτ
  have hball : MapsTo τ OMA.S_mo_510489.interval (closedBall y.val (clearance P y.val)) := by
    intro t ht
    by_cases h₀ : t = 0
    · exact h₀ ▸ sphere_subset_closedBall hdir.2.2.1.2
    by_cases h₁ : t = 1
    · exact h₁ ▸ sphere_subset_closedBall hdir.2.2.2.1.2
    exact ball_subset_closedBall (hdir.2.2.2.2 (mem_image_of_mem _ ⟨
      lt_of_le_of_ne ht.1 (Ne.symm h₀),lt_of_le_of_ne ht.2 h₁⟩))
  obtain ⟨δ,φ,hδ,hε',hh,hcos,hA,hB,hcap⟩ := T.lower_child_cut_is_upward_cap hhi hαπ X y hy z hz hlow hεα
  exact disjoint_topCut_of_oriented_chord_cap hp X.property y.property hproper hs.1.1
    (hs.notMem_closed_nearArc hp X.property hproper y) (hs.2 y (mem_connectedComponentIn y.property))
    hε hεα hαπ m hm θ hθ hgap hdir.1 hball (hEq σ hσ) hh hcos hA hB
    (Or.inl ⟨δ,hδ.le,hε',fun t ht => hcap τ hτ (mem_image_of_mem _ (mem_image_of_mem _ ht))⟩)



/-- Consecutive positive-depth stopping cuts are disjoint in either
orientation of the child's far arc. The theorem concerns the actual
curves selected by the same regular stopping tree. -/
theorem RegularMedialStoppingTree.disjoint_immediate_child_cut {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hαπ : α < Real.pi/2)
    (x : ↥(medialAxis P \ {T.root.val})) (hx : x ∈ activeStopCenters P T.child T.root.val)
    (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    (z : ↥(medialAxis P \ {y.val})) (hz : OutwardMedialStep P T.root.val y.val z.val)
    (hε : Real.arcsin (T.threshold ⟨x.val,x.property.1⟩) < α) :
    ∀ σ ∈ T.cuts x, ∀ τ ∈ T.cuts
      ⟨y.val,y.property.1,((T.child_spec ⟨x.val,x.property.1⟩).2.1 y.val hy).1.child_ne_root T.root.property⟩,
      Disjoint (cutInterior σ) (cutInterior τ) := by
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  let e := Complex.orthonormalBasisOneI.repr.symm
  let s := T.pole X (medialBranchOf y)
  let M := fun w : Plane => bishopMobius (e x.val) (e s) (e w)
  let C := bishopDiskCenter (e x.val) (e s) (e y.val) (clearance P y.val)
  have hh : rootFarArcSineMax hp X.property hproper (e s) y < 1 := by
    rw [(T.controlled_child_endpoint hhi X y hy).1]
    linarith [(T.threshold_bounds X).2]
  have hQ := T.pole_spec X (medialBranchOf y)
  have hs := hQ.1.1
  rcases farArc_upper_or_lower hp X.property hproper hs y (hQ.2 y (mem_connectedComponentIn y.property)) hh with h|h
  · exact T.disjoint_lower_child_cut hlo hhi hαπ x hx y hy z hz h hε
  · obtain ⟨_,_,_,_,_,_,_,_,hcut⟩ := T.signed_child_cut_model hhi hαπ (-1) (Or.inr rfl) X y hy z hz
      (by intro w hw; simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,Complex.neg_im,neg_lt_zero]
          using h w hw) hε
    intro σ hσ τ hτ
    have him : ∀ w ∈ cutInterior τ, (M w).im ≤ 0 := by simpa only [if_neg (by norm_num : (-1:ℝ) ≠ 1)] using hcut τ hτ
    apply disjoint_left.mpr
    intro w hwσ hwτ
    have hw := (T.cuts_spec x).1.2.2.1 σ hσ |>.2.2.2.2 hwσ
    have hne : e w ≠ e s := by
      intro he
      have hh' : s ∈ ball x.val (clearance P x.val) := e.injective he ▸ hw
      exact (mem_ball.mp hh').ne (mem_sphere.mp hs)
    have hr : ‖e s-e x.val‖ = clearance P x.val := by
      rw [← dist_eq_norm,e.isometry.dist_eq]
      exact mem_sphere.mp hs
    apply (him w hwτ).not_gt
    apply (bishopMobius_im_pos_iff hne).mpr
    rwa [hr,← dist_eq_norm,e.isometry.dist_eq,← mem_ball]



/-- Immediate positive-depth crosscuts do not require a further angular
stop after their child. A genuine outward branch is furnished by the
two-contact geometry, even when that branch runs straight to the boundary. -/
theorem RegularMedialStoppingTree.disjoint_immediate_selected_cuts {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    (x : ↥(medialAxis P \ {T.root.val})) (hx : x ∈ activeStopCenters P T.child T.root.val)
    (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val) :
    ∀ σ ∈ T.cuts x, ∀ τ ∈ T.cuts
      ⟨y.val,y.property.1,((T.child_spec ⟨x.val,x.property.1⟩).2.1 y.val hy).1.child_ne_root T.root.property⟩,
      Disjoint (cutInterior σ) (cutInterior τ) := by
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  obtain ⟨hout,_,⟨a,b,_,hpair⟩,_⟩ := (T.child_spec X).2.1 y.val hy
  obtain ⟨z,hz⟩ := hp.exists_outward_at_two_contacts
    ⟨T.root.property,Ne.symm (hout.child_ne_root T.root.property)⟩ y.property.1 hproper hpair
  have hθ₀ := hlo.trans (T.threshold_bounds X).1
  have hθ₁ := (T.threshold_bounds X).2.trans_le hgap
  have hε : Real.arcsin (T.threshold X) < α := by
    have hh := Real.arcsin_lt_arcsin (show -1 ≤ T.threshold X by linarith) hθ₁ (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hαπ.le] at hh
  exact T.disjoint_immediate_child_cut hlo hhi hαπ x hx y hy z hz hε


end
end Mo510489
