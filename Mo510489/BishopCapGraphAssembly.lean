import Mo510489.BishopGraphInterval

/-! Concave circular ceiling, endpoint cones, and actual positive-shell
graph equality. Candidate; requires local Lean verification. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000

/-- The circular height is concave on the closed base interval. -/
theorem capHeight_concave_step₉ {c u v r s : ℝ} (hc : 0 < c)
    (hu : u ∈ interval) (hv : v ∈ interval) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1) :
    r*circularCapHeight c u+s*circularCapHeight c v ≤ circularCapHeight c (r*u+s*v) := by
  let H := circularCapHeight c
  let A := r*u+s*v
  let B := r*(H u+c)+s*(H v+c)
  have hA : A ∈ interval := by
    constructor
    · exact add_nonneg (mul_nonneg hr hu.1) (mul_nonneg hs hv.1)
    · calc
        A ≤ r*1+s*1 := add_le_add (mul_le_mul_of_nonneg_left hu.2 hr) (mul_le_mul_of_nonneg_left hv.2 hs)
        _ = 1 := by linarith
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hr (add_nonneg (capHeight_nonneg₅ hc hu) hc.le))
    (mul_nonneg hs (add_nonneg (capHeight_nonneg₅ hc hv) hc.le))
  have hU := circularCapHeight_circle hu c
  have hV := circularCapHeight_circle hv c
  change (u-1/2)^2+(H u+c)^2=c^2+1/4 at hU
  change (v-1/2)^2+(H v+c)^2=c^2+1/4 at hV
  have hdiff : A*(1-A)+c^2-B^2 = r*s*((u-v)^2+(H u-H v)^2) := by
    dsimp [A,B]
    rw [show s=1-r by linarith]
    linear_combination (-r)*hU+(r-1)*hV
  have hBsq : B^2 ≤ c^2+A*(1-A) := by
    have hh := mul_nonneg (mul_nonneg hr hs) (add_nonneg (sq_nonneg (u-v)) (sq_nonneg (H u-H v)))
    nlinarith only [hdiff,hh]
  have hrad : 0 ≤ c^2+A*(1-A) := add_nonneg (sq_nonneg _) (mul_nonneg hA.1 (sub_nonneg.mpr hA.2))
  have hroot : B ≤ Real.sqrt (c^2+A*(1-A)) := by
    apply (sq_le_sq₀ hB (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt hrad]
  change r*H u+s*H v ≤ Real.sqrt (c^2+A*(1-A))-c
  dsimp only [B] at hroot
  have hcc : r*c+s*c=c := by rw [← add_mul,hrs,one_mul]
  nlinarith only [hroot,hcc]

/-- The unscaled actual ceiling has a convex strict hypograph on its
horizontal base. -/
theorem actualCap_hypograph_convex₉ {a b α : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    Convex ℝ {z : ℂ | z.re ∈ Ioo a b ∧ z.im < actualCapHeight₉ a b α z.re} := by
  intro z hz w hw r s hr hs hrs
  have hz' : z.re ∈ Ioo a b ∧ z.im < actualCapHeight₉ a b α z.re := hz
  have hw' : w.re ∈ Ioo a b ∧ w.im < actualCapHeight₉ a b α w.re := hw
  let c := capAngleParameter₅ α
  let D := b-a
  have hD : 0 < D := sub_pos.mpr hab
  let u := (z.re-a)/D
  let v := (w.re-a)/D
  have hu : u ∈ interval := ⟨div_nonneg (sub_nonneg.mpr hz'.1.1.le) hD.le,
    (div_le_iff₀ hD).mpr (by dsimp [D]; linarith [hz'.1.2])⟩
  have hv : v ∈ interval := ⟨div_nonneg (sub_nonneg.mpr hw'.1.1.le) hD.le,
    (div_le_iff₀ hD).mpr (by dsimp [D]; linarith [hw'.1.2])⟩
  have he : (r*z.re+s*w.re-a)/D = r*u+s*v := by
    dsimp [u,v]
    calc
      _ = (r*(z.re-a)+s*(w.re-a))/D := by congr 1; linear_combination a*hrs
      _ = _ := by rw [add_div,mul_div_assoc,mul_div_assoc]
  have hconc := capHeight_concave_step₉ (capAngleParameter_pos₅ hα hαπ) hu hv hr hs hrs
  have hH : r*actualCapHeight₉ a b α z.re+s*actualCapHeight₉ a b α w.re ≤
      actualCapHeight₉ a b α (r*z.re+s*w.re) := by
    change r*(D*circularCapHeight c u)+s*(D*circularCapHeight c v) ≤
      D*circularCapHeight c ((r*z.re+s*w.re-a)/D)
    rw [he]
    calc
      _ = D*(r*circularCapHeight c u+s*circularCapHeight c v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hconc hD.le
  change (r • z+s • w).re ∈ Ioo a b ∧ (r • z+s • w).im < actualCapHeight₉ a b α (r • z+s • w).re
  simp only [Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  have hstrict (p q P Q : ℝ) (hp : p < P) (hq : q < Q) : r*p+s*q < r*P+s*Q := by
    by_cases h : r=0
    · have h' : s=1 := by linarith
      simpa [h,h'] using hq
    · have h1 := mul_lt_mul_of_pos_left hp (lt_of_le_of_ne hr (Ne.symm h))
      have h2 := mul_le_mul_of_nonneg_left hq.le hs
      linarith only [h1,h2]
  have ha : r*a+s*a=a := by rw [← add_mul,hrs,one_mul]
  have hb : r*b+s*b=b := by rw [← add_mul,hrs,one_mul]
  exact ⟨⟨ha ▸ hstrict a a z.re w.re hz'.1.1 hw'.1.1,
    hb ▸ hstrict z.re w.re b b hz'.1.2 hw'.1.2⟩,
    (hstrict z.im w.im _ _ hz'.2 hw'.2).trans_le hH⟩

/-- The lower half-plane contains no top cut. A steep segment to a tip
below height zero would leave the horizontal interval, a contradiction.
This proves the two lower linear bounds WITHOUT a pre-existing graph. -/
theorem forward_tip_lower_bounds₉ {Q G E : Set ℂ} {a b : ℝ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hreg : interior (closure Q) = Q)
    (hsub : ∀ z ∈ Q, z.re ∈ Ioo a b) (hG : ∀ z ∈ G, 0 ≤ z.im)
    (hE : E.Finite) (hlocal : ForwardInterior₈ K Q Gᶜ E) :
    ∀ z ∈ Q, -(K:ℝ)*(z.re-a) ≤ z.im ∧ -(K:ℝ)*(b-z.re) ≤ z.im := by
  let C := {z : ℂ | z.im < 0}
  have hC : IsOpen C := isOpen_lt Complex.continuous_im continuous_const
  have hc : Convex ℝ C := convex_halfSpace_im_lt 0
  have hlocal' : ForwardInterior₈ K Q C E := fun w hw hCw hEw d hd =>
    hlocal w hw (fun h => (not_lt_of_ge (hG w h)) hCw) hEw d hd
  intro z hz
  have hzre := hsub z hz
  have hbound (p : ℝ) (hp : p=a ∨ p=b) : -(K:ℝ)*|p-z.re| ≤ z.im := by
    by_contra! hn
    let v : ℂ := ⟨p,(z.im+(K:ℝ)*|p-z.re|)/2⟩
    have hzC : z ∈ C := by
      change z.im < 0
      have h := mul_nonneg K.coe_nonneg (abs_nonneg (p-z.re))
      linarith
    have hvC : v ∈ C := by change (z.im+(K:ℝ)*|p-z.re|)/2 < 0; linarith
    have hd : SteepUp₇ K (v-z) := by
      unfold SteepUp₇
      change (K:ℝ)*|p-z.re| < (z.im+(K:ℝ)*|p-z.re|)/2-z.im
      linarith
    have hv := steep_cone_local₉ hQ hreg hC hc hE hlocal' hz hzC hvC hd
    have hh := hsub v hv
    change p ∈ Ioo a b at hh
    rcases hp with rfl|rfl
    · exact (lt_irrefl _ hh.1)
    · exact (lt_irrefl _ hh.2)
  have hl := hbound a (Or.inl rfl)
  have hr := hbound b (Or.inr rfl)
  rw [abs_of_neg (sub_neg.mpr hzre.1)] at hl
  rw [abs_of_pos (sub_pos.mpr hzre.2)] at hr
  exact ⟨by linarith,hr⟩

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- Full graph equality on the unscaled open horizontal interval for
an ACTUAL positive shell. No graph/connectedness hypothesis remains.
The normalized closed-tip certificate is kept in the next module. -/
theorem RegularMedialStoppingTree.actual_shell_graph_open₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ)) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    let Q := J '' T.shell₅ hα hαπ hx
    let a := A.chart.a
    let b := A.chart.b
    ∃ f : ℝ → ℝ, LipschitzOnWith K f (Ioo a b) ∧
      Q = {z : ℂ | z.re ∈ Ioo a b ∧ f z.re < z.im ∧ z.im < actualCapHeight₉ a b α z.re} ∧
      (∀ z ∈ Q, -(K:ℝ)*(z.re-a) ≤ z.im ∧ -(K:ℝ)*(b-z.re) ≤ z.im) := by
  intro A J Q a b
  let H := actualCapHeight₉ a b α
  let C := {z : ℂ | z.re ∈ Ioo a b ∧ z.im < H z.re}
  obtain ⟨hQ,_,hreg,hbd⟩ := T.shell_chart_regular_bounded₈ hα hαπ hx
  obtain ⟨E,hE,hlocal⟩ := T.shell_chart_forward_except_top₉ hlo hhi hα hαπ hgap hsmall hx K hK₁ hK₂
  have hsub : Q ⊆ C := T.shell_chart_range₉ hlo hhi hα hαπ hgap hsmall hx K hK₁ hK₂
  have hH := continuous_actualCapHeight₉ a b α
  have hC : IsOpen C := (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im (hH.comp Complex.continuous_re))
  have hconv : Convex ℝ C := actualCap_hypograph_convex₉ A.chart.ab hα hαπ
  have hc : cutUnion (T.cuts x) = cutInterior A.σ := by
    obtain ⟨κ,_,huniq⟩ := T.unique_cut_at_active hx
    ext w
    constructor
    · intro hw
      obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hw
      rwa [(huniq τ hτ).trans (huniq A.σ A.σmem).symm] at hwτ
    · intro hw
      exact mem_iUnion₂.mpr ⟨A.σ,A.σmem,hw⟩
  have hG : ∀ z ∈ J '' cutUnion (T.cuts x), z.re ∈ Ioo a b ∧ z.im = H z.re := by
    rw [hc]; exact A.chart.cut_on_cap_graph₉ hα hαπ
  have hnonneg : ∀ z ∈ J '' cutUnion (T.cuts x), 0 ≤ z.im := by
    rintro z ⟨w,hw,rfl⟩
    rw [hc] at hw
    exact (chart_ball_im₂ A.chart.pole_mem.1 ((A.chart.cut_zero hα hαπ).1 hw)).le
  have hlocC : ForwardInterior₈ K Q C E := by
    intro w hw hwC hwE d hd
    apply hlocal w hw _ hwE d hd
    intro h
    have hv : w.im < H w.re := hwC.2
    rw [← (hG w h).2] at hv
    exact lt_irrefl _ hv
  have hab : a < b := A.chart.ab
  let D := b-a
  have hD : 0 < D := sub_pos.mpr hab
  have hne : ∀ u ∈ Ioo a b, ∃ v : ℝ, (⟨u,v⟩:ℂ) ∈ Q := by
    intro u hu
    let s := (u-a)/D
    have hs : s ∈ Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hu.1) hD,
      (div_lt_iff₀ hD).mpr (by dsimp [D]; linarith [hu.2])⟩
    let l := circularCapHeight (capAngleParameter₅ (α-η)) s
    let h := circularCapHeight (capAngleParameter₅ α) s
    obtain ⟨hq,hwidth⟩ := fixed_cap_width₅ hη hηα hαπ
    have hlt : l < h := by
      have hh := hwidth s ⟨hs.1.le,hs.2.le⟩
      have ht : 0 < tentWidth s := lt_min hs.1 (sub_pos.mpr hs.2)
      exact sub_pos.mp ((mul_pos hq ht).trans_le hh)
    let v := (l+h)/2
    obtain ⟨w,hw,he⟩ := T.two_cap_band_in_shell₅ hlo hhi hα hαπ hgap hη hηlo hηα hx s hs v
      (by dsimp [v]; linarith) (by dsimp [v]; linarith)
    have hre : a+D*s=u := by dsimp [s]; field_simp [hD.ne'] <;> ring
    refine ⟨D*v,w,hw,?_⟩
    change J w = ⟨u,D*v⟩
    change J w = ⟨a+D*s,D*v⟩ at he
    rwa [hre] at he
  obtain ⟨M,hM⟩ := hbd.exists_norm_le
  have hbounded : ∀ u ∈ Ioo a b, BddBelow {v : ℝ | (⟨u,v⟩:ℂ) ∈ Q} := by
    intro u hu
    refine ⟨-M,fun v hv => ?_⟩
    have hh : |v| ≤ M := (Complex.abs_im_le_norm (⟨u,v⟩:ℂ)).trans (hM _ hv)
    exact (abs_le.mp hh).1
  obtain ⟨f,hf,he⟩ := graph_of_steep_cones_interval₉ K H hQ (fun _ hz => hsub hz) hne hbounded
    (fun z hz w hw hwH hd => steep_cone_subset_forward₈ hQ hreg hC hconv hsub hE hlocC hz ⟨hw,hwH⟩ hd)
  exact ⟨f,hf,he,forward_tip_lower_bounds₉ hQ hreg (fun _ hz => (hsub hz).1) hnonneg hE hlocal⟩

end
end Mo510489
