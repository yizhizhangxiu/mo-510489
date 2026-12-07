import Mo510489.BishopShellFullForward

/-! Boundedness and forward support identify the horizontal range and
upper boundary. No pre-existing lower graph or connectivity is assumed. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000

/-- A nonempty open set cannot be supported on finitely many vertical lines. -/
theorem open_exists_re_off_finite₉ {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    {F : Set ℝ} (hF : F.Finite) : ∃ z ∈ U, z.re ∉ F := by
  obtain ⟨w,hw⟩ := hne
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU w hw
  obtain ⟨s,hs,hnot⟩ := (Ioo_infinite (show w.re-δ < w.re+δ by linarith)).exists_notMem_finset hF.toFinset
  let z : ℂ := ⟨s,w.im⟩
  refine ⟨z,hball ?_,fun h => hnot (hF.mem_toFinset.mpr h)⟩
  rw [mem_ball,dist_eq_norm]
  have he : z-w = ((s-w.re:ℝ):ℂ) := by apply Complex.ext <;> simp [z,Complex.sub_re,Complex.sub_im]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩

/-- A vertical fiber through an open bounded set has a highest closure
point, strictly above the starting point. This point is on the frontier. -/
theorem highest_vertical_frontier₉ {Q : Set ℂ} (hQ : IsOpen Q)
    (hb : Bornology.IsBounded Q) {w : ℂ} (hw : w ∈ Q) :
    ∃ v ∈ frontier Q, v.re = w.re ∧ w.im < v.im ∧
      ∀ z ∈ closure Q, z.re = w.re → z.im ≤ v.im := by
  let g (t : ℝ) := (w.re:ℂ)+(t:ℂ)*I
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgre (t : ℝ) : (g t).re = w.re := by simp [g,Complex.mul_re]
  have hgim (t : ℝ) : (g t).im = t := by simp [g,Complex.mul_im]
  have he (z : ℂ) (hz : z.re = w.re) : g z.im = z := Complex.ext ((hgre _).trans hz.symm) (hgim _)
  let S := g ⁻¹' closure Q
  obtain ⟨M,hM⟩ := hb.closure.exists_norm_le
  have hSI : S ⊆ Icc (-M) M := by
    intro t ht
    have hh : |t| ≤ M := calc
      _ = |(g t).im| := by rw [hgim]
      _ ≤ ‖g t‖ := Complex.abs_im_le_norm _
      _ ≤ M := hM _ ht
    exact abs_le.mp hh
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset (isClosed_closure.preimage hg) hSI
  have hwS : w.im ∈ S := by change g w.im ∈ closure Q; rw [he w rfl]; exact subset_closure hw
  obtain ⟨t,ht,hmax⟩ := hSc.exists_isGreatest ⟨w.im,hwS⟩
  have htcl : g t ∈ closure Q := ht
  have hnot : g t ∉ Q := by
    intro h
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (hQ.preimage hg) t h
    have hh : t+δ/2 ∈ g ⁻¹' Q := hball (by
      rw [mem_ball,Real.dist_eq,show t+δ/2-t=δ/2 by ring,abs_of_pos (half_pos hδ)]; linarith)
    have hle := hmax (show t+δ/2 ∈ S from subset_closure hh)
    linarith
  have hlt : w.im < t := by
    refine lt_of_le_of_ne (hmax hwS) ?_
    intro hh
    exact hnot (by rw [← hh,he w rfl]; exact hw)
  refine ⟨g t,?_,hgre t,by rwa [hgim],?_⟩
  · rw [frontier,hQ.interior_eq]; exact ⟨htcl,hnot⟩
  · intro z hz hzre
    rw [hgim]
    apply hmax
    change g z.im ∈ closure Q
    rwa [he z hzre]

/-- If all ordinary frontier points have a vertical forward step except
on a graph over (a,b), then the entire open bounded set is strictly below
that graph and in its horizontal interval. H is globally continuous, but
only its values on [a,b] are geometrically relevant. -/
theorem forward_ceiling_range₉ {Q E G : Set ℂ} {a b : ℝ} {H : ℝ → ℝ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hb : Bornology.IsBounded Q) (hE : E.Finite)
    (hH : Continuous H)
    (hG : ∀ z ∈ G, z.re ∈ Ioo a b ∧ z.im = H z.re)
    (hlocal : ForwardInterior₈ K Q Gᶜ E) :
    Q ⊆ {z : ℂ | z.re ∈ Ioo a b ∧ z.im < H z.re} := by
  let D := {z : ℂ | z.re ∈ Icc a b ∧ z.im ≤ H z.re}
  have hD : IsClosed D := (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_le Complex.continuous_im (hH.comp Complex.continuous_re))
  have hgood (w : ℂ) (hw : w ∈ Q) (hwe : w.re ∉ Complex.re '' E) : w ∈ D := by
    obtain ⟨v,hv,hvre,hvim,hmax⟩ := highest_vertical_frontier₉ hQ hb hw
    have hvE : v ∉ E := fun h => hwe ⟨v,h,hvre⟩
    have hvG : v ∈ G := by
      by_contra hn
      have hI : SteepUp₇ K I := by unfold SteepUp₇; simp
      obtain ⟨δ,hδ,hstep⟩ := hlocal v hv hn hvE I hI
      let z := v+((δ/2:ℝ):ℂ)*I
      have hz : z ∈ Q := hstep (δ/2) ⟨half_pos hδ,by linarith⟩
      have hzre : z.re = w.re := by simp [z,Complex.mul_re,hvre]
      have hh := hmax z (subset_closure hz) hzre
      have hzI : z.im = v.im+δ/2 := by simp [z,Complex.mul_im]
      linarith
    have hh := hG v hvG
    rw [hvre] at hh
    exact ⟨⟨hh.1.1.le,hh.1.2.le⟩,hvim.le.trans_eq hh.2⟩
  have hsub : Q ⊆ D := by
    intro w hw
    by_contra hn
    obtain ⟨z,hz,hze⟩ := open_exists_re_off_finite₉ (hQ.sdiff hD) ⟨w,hw,hn⟩ (hE.image Complex.re)
    exact hz.2 (hgood z hz.1 hze)
  intro w hw
  have h := hsub hw
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hQ w hw
  have hleft : w-((δ/2:ℝ):ℂ) ∈ Q := hball (by
    rw [mem_ball,dist_eq_norm,show w-((δ/2:ℝ):ℂ)-w = -((δ/2:ℝ):ℂ) by ring,
      norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]; linarith)
  have hright : w+((δ/2:ℝ):ℂ) ∈ Q := hball (by
    rw [mem_ball,dist_eq_norm,show w+((δ/2:ℝ):ℂ)-w = ((δ/2:ℝ):ℂ) by ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]; linarith)
  have hup : w+((δ/2:ℝ):ℂ)*I ∈ Q := hball (by
    rw [mem_ball,dist_eq_norm,show w+((δ/2:ℝ):ℂ)*I-w = ((δ/2:ℝ):ℂ)*I by ring,
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]; linarith)
  have hl := (hsub hleft).1.1
  have hh := (hsub hright).1.2
  have hu := (hsub hup).2
  change a ≤ (w-((δ/2:ℝ):ℂ)).re at hl
  change (w+((δ/2:ℝ):ℂ)).re ≤ b at hh
  change (w+((δ/2:ℝ):ℂ)*I).im ≤ H (w+((δ/2:ℝ):ℂ)*I).re at hu
  simp only [Complex.add_re,Complex.sub_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_zero,add_zero] at hl hh hu
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

/-- Parent top height in the actual (unscaled) chart. -/
def actualCapHeight₉ (a b α u : ℝ) : ℝ :=
  (b-a)*circularCapHeight (capAngleParameter₅ α) ((u-a)/(b-a))

theorem continuous_actualCapHeight₉ (a b α : ℝ) : Continuous (actualCapHeight₉ a b α) := by
  unfold actualCapHeight₉ circularCapHeight
  fun_prop

/-- Every point of the actual parent cut lies on the stated graph. -/
theorem SignedGapChart₂.cut_on_cap_graph₉ {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ}
    {x y : Plane} {hx : x ∈ medialAxis P} {hy : y ∈ medialAxis P \ {x}} {σ : Curve} {α : ℝ}
    (L : SignedGapChart₂ hp hproper hx hy α σ) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∀ z ∈ signedSupportChart x L.pole '' cutInterior σ,
      z.re ∈ Ioo L.a L.b ∧ z.im = actualCapHeight₉ L.a L.b α z.re := by
  rintro z ⟨w,hw,rfl⟩
  let z := signedSupportChart x L.pole w
  have hwB := (L.cut_zero hα hαπ).1 hw
  have hzI : 0 < z.im := chart_ball_im₂ L.pole_mem.1 hwB
  have hG := ((L.cut_zero hα hαπ).2 w hwB).mpr hw
  rw [chart_ball_polynomial₂ L.pole_mem.1 hwB] at hG
  have hne : Complex.orthonormalBasisOneI.repr.symm w-Complex.orthonormalBasisOneI.repr.symm L.pole ≠ 0 := by
    intro h
    have he := Complex.orthonormalBasisOneI.repr.symm.injective (sub_eq_zero.mp h)
    exact (mem_ball.mp hwB).ne (he.symm ▸ mem_sphere.mp L.pole_mem.1)
  have hF : orientedTopBarrier L.a L.b α z = 0 := (mul_eq_zero.mp hG).resolve_left (Complex.normSq_pos.mpr hne).ne'
  have hre := cap_real_between₂ L.ab hα hαπ hzI hF.ge
  let u := (z.re-L.a)/(L.b-L.a)
  let v := z.im/(L.b-L.a)
  have hD : 0 < L.b-L.a := sub_pos.mpr L.ab
  have hu : u ∈ interval := ⟨div_nonneg (sub_nonneg.mpr hre.1.le) hD.le,
    (div_le_iff₀ hD).mpr (by linarith [hre.2])⟩
  have hv : 0 ≤ v := div_nonneg hzI.le hD.le
  have he : (⟨L.a+(L.b-L.a)*u,(L.b-L.a)*v⟩:ℂ) = z := by
    apply Complex.ext <;> dsimp [u,v] <;> field_simp [hD.ne'] <;> ring
  rw [← he,normalized_barrier_eq₅] at hF
  have hF' := (mul_eq_zero.mp hF).resolve_left (pow_ne_zero _ hD.ne')
  let c := capAngleParameter₅ α
  let H := circularCapHeight c u
  have hc : 0 < c := capAngleParameter_pos₅ hα hαπ
  have hH : 0 ≤ H := capHeight_nonneg₅ hc hu
  have hcircle := circularCapHeight_circle hu c
  change (u-1/2)^2+(H+c)^2=c^2+1/4 at hcircle
  change u*(1-u)-v^2-2*c*v = 0 at hF'
  have heq : (H-v)*(H+v+2*c) = 0 := by nlinarith only [hcircle,hF']
  have hEq : v = circularCapHeight (capAngleParameter₅ α) u := by
    have hn : H+v+2*c ≠ 0 := (show 0 < H+v+2*c by linarith).ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hn)).symm
  refine ⟨hre,?_⟩
  change z.im = (L.b-L.a)*circularCapHeight (capAngleParameter₅ α) u
  rw [← hEq]
  dsimp [v]; field_simp [hD.ne'] <;> ring

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- Unconditional horizontal and upper range of the actual positive shell. -/
theorem RegularMedialStoppingTree.shell_chart_range₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ)) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    J '' T.shell₅ hα hαπ hx ⊆ {z : ℂ | z.re ∈ Ioo A.chart.a A.chart.b ∧
      z.im < actualCapHeight₉ A.chart.a A.chart.b α z.re} := by
  intro A J
  obtain ⟨hQ,_,_,hb⟩ := T.shell_chart_regular_bounded₈ hα hαπ hx
  obtain ⟨E,hE,hlocal⟩ := T.shell_chart_forward_except_top₉ hlo hhi hα hαπ hgap hsmall hx K hK₁ hK₂
  have hc : cutUnion (T.cuts x) = cutInterior A.σ := by
    obtain ⟨κ,_,huniq⟩ := T.unique_cut_at_active hx
    ext w
    constructor
    · intro hw
      obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hw
      rwa [(huniq τ hτ).trans (huniq A.σ A.σmem).symm] at hwτ
    · intro hw
      exact mem_iUnion₂.mpr ⟨A.σ,A.σmem,hw⟩
  have hG : ∀ z ∈ J '' cutUnion (T.cuts x), z.re ∈ Ioo A.chart.a A.chart.b ∧
      z.im = actualCapHeight₉ A.chart.a A.chart.b α z.re := by
    rw [hc]; exact A.chart.cut_on_cap_graph₉ hα hαπ
  exact forward_ceiling_range₉ hQ hb hE (continuous_actualCapHeight₉ A.chart.a A.chart.b α) hG hlocal

end
end Mo510489
