import Mo510489.PolygonWinding

/-!
# Winding of a finite closed polygon

The logarithmic sum is a continuous lift of the constant map into the
exponential covering off the edges. It is constant on each connected side.
-/

namespace Mo510489

open Set Filter
open scoped Topology BigOperators

noncomputable section

/-- Union of all closed edges of an indexed polygon. -/
def polygonTrace {n : ℕ} (v : Fin (n + 1) → ℂ) : Set ℂ :=
  ⋃ i : Fin n, segment ℝ (v i.castSucc) (v i.succ)

/-- The winding increment, before division by the exponential period. -/
def polygonLog {n : ℕ} (v : Fin (n + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ i : Fin n, edgeLog z (v i.castSucc) (v i.succ)

theorem isClosed_complex_segment (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

theorem continuousOn_edgeLog (a b : ℂ) :
    ContinuousOn (fun z => edgeLog z a b) (segment ℝ a b)ᶜ := by
  have hquot : ContinuousOn (fun z : ℂ => (b - z) / (a - z)) (segment ℝ a b)ᶜ := by
    apply (continuous_const.sub continuous_id).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn
    intro z hz
    apply sub_ne_zero.mpr
    intro e
    change a = z at e
    exact hz (e ▸ left_mem_segment ℝ a b)
  refine hquot.clog (fun z hz => ?_)
  simpa using edgeQuotient_mem_slitPlane hz (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)

theorem continuousOn_polygonLog {n : ℕ} (v : Fin (n + 1) → ℂ) :
    ContinuousOn (polygonLog v) (polygonTrace v)ᶜ := by
  unfold polygonLog
  apply continuousOn_finsetSum
  intro i _
  exact (continuousOn_edgeLog _ _).mono
    (fun _ hz hzseg => hz (mem_iUnion.mpr ⟨i, hzseg⟩))

theorem exp_polygonLog_eq_one {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hloop : v 0 = v (Fin.last n)) {p : ℂ} (hp : p ∉ polygonTrace v) :
    Complex.exp (polygonLog v p) = 1 := by
  by_cases hn : 0 < n
  · have hoff (i : Fin n) : p ∉ segment ℝ (v i.castSucc) (v i.succ) :=
      fun h => hp (mem_iUnion.mpr ⟨i, h⟩)
    let q (j : Fin (n + 1)) := v j - p
    have hq₁ (i : Fin n) : q i.castSucc ≠ 0 := sub_ne_zero.mpr
      (fun h => hoff i (h ▸ left_mem_segment ℝ (v i.castSucc) (v i.succ)))
    have hq₂ (i : Fin n) : q i.succ ≠ 0 := sub_ne_zero.mpr
      (fun h => hoff i (h ▸ right_mem_segment ℝ (v i.castSucc) (v i.succ)))
    have hq0 : q 0 ≠ 0 := hq₁ ⟨0, hn⟩
    have hprod : (∏ i : Fin n, q i.succ) = ∏ i : Fin n, q i.castSucc := by
      apply mul_left_cancel₀ hq0
      calc
        _ = ∏ j : Fin (n + 1), q j := (Fin.prod_univ_succ q).symm
        _ = _ := by rw [Fin.prod_univ_castSucc, ← show q 0 = q (Fin.last n) from congrArg (· - p) hloop,
          mul_comm]
    rw [polygonLog, Complex.exp_sum]
    calc
      _ = ∏ i : Fin n, q i.succ / q i.castSucc :=
        Finset.prod_congr rfl (fun i _ => Complex.exp_log (div_ne_zero (hq₂ i) (hq₁ i)))
      _ = 1 := by
        rw [Finset.prod_div_distrib, hprod, div_self (Finset.prod_ne_zero_iff.mpr fun i _ => hq₁ i)]
  · have he : n = 0 := by omega
    subst n
    simp [polygonLog]

/-- On a preconnected subset disjoint from the polygon, all winding
increments coincide. -/
theorem polygonLog_eq_on_preconnected {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hloop : v 0 = v (Fin.last n)) {S : Set ℂ} (hS : IsPreconnected S)
    (hdis : S ⊆ (polygonTrace v)ᶜ) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    polygonLog v y = polygonLog v x := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let lift (z : S) := polygonLog v z.val
  let exp (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have hc : Continuous lift := ((continuousOn_polygonLog v).mono hdis).domRestrict
  have heq : exp ∘ lift = exp ∘ (fun _ : S => polygonLog v x) := by
    funext z
    apply Subtype.ext
    change Complex.exp (polygonLog v z.val) = Complex.exp (polygonLog v x)
    rw [exp_polygonLog_eq_one hloop (hdis z.property), exp_polygonLog_eq_one hloop (hdis hx)]
  have h := Complex.isCoveringMap_exp.eq_of_comp_eq hc continuous_const heq ⟨x, hx⟩ rfl
  exact congrFun h ⟨y, hy⟩

/-- A trace that distinguishes the two connected sides by winding must
contain every frontier point approached from both sides. -/
theorem frontier_eq_polygonTrace_of_winding {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hloop : v 0 = v (Fin.last n)) {V E : Set ℂ} (hV : IsOpen V)
    (hpV : IsPreconnected V) (hpE : IsPreconnected E)
    (htrace : polygonTrace v ⊆ frontier V) (hE : E ⊆ (frontier V)ᶜ)
    (happroach : frontier V ⊆ closure E) {x y : ℂ} (hx : x ∈ V) (hy : y ∈ E)
    (hwind : polygonLog v x ≠ polygonLog v y) : frontier V = polygonTrace v := by
  apply subset_antisymm _ htrace
  intro z hz
  by_contra hoff
  have hVC : V ⊆ (polygonTrace v)ᶜ :=
    fun _ hu hc => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hV) (htrace hc) hu
  have hEC : E ⊆ (polygonTrace v)ᶜ := hE.trans (compl_subset_compl.mpr htrace)
  have hcV : z ∈ closure V := frontier_subset_closure hz
  have hcE : z ∈ closure E := happroach hz
  have hzval {S : Set ℂ} (hS : IsPreconnected S) (hsub : S ⊆ (polygonTrace v)ᶜ)
      (hzS : z ∈ closure S) {a : ℂ} (ha : a ∈ S) : polygonLog v z = polygonLog v a := by
    have : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.mp hzS
    have he : (fun _ : ℂ => polygonLog v a) =ᶠ[𝓝[S] z] polygonLog v :=
      eventually_mem_nhdsWithin.mono (fun _ hb => (polygonLog_eq_on_preconnected hloop hS hsub ha hb).symm)
    exact tendsto_nhds_unique (((continuousOn_polygonLog v) z hoff).mono hsub)
      (tendsto_const_nhds.congr' he)
  exact hwind ((hzval hpV hVC hcV hx).symm.trans (hzval hpE hEC hcE hy))

/-- The line through the midpoint of an oriented edge, perpendicular to it. -/
def edgeTransverse (a b : ℂ) (t : ℝ) : ℂ :=
  a + (b - a) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)

theorem continuous_edgeTransverse (a b : ℂ) : Continuous (edgeTransverse a b) := by
  unfold edgeTransverse
  fun_prop

theorem edgeTransverse_zero_mem_openSegment (a b : ℂ) :
    edgeTransverse a b 0 ∈ openSegment ℝ a b := by
  have h : edgeTransverse a b 0 = AffineMap.lineMap (k := ℝ) a b (1 / 2 : ℝ) := by
    unfold edgeTransverse
    rw [AffineMap.lineMap_apply_module]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_sub, Complex.ofReal_zero, zero_mul, add_zero]
    ring
  rw [h, openSegment_eq_image_lineMap]
  exact mem_image_of_mem _ (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)

theorem edgeTransverse_notMem_segment {a b : ℂ} (hab : a ≠ b) {t : ℝ} (ht : t ≠ 0) :
    edgeTransverse a b t ∉ segment ℝ a b := by
  rw [segment_eq_image_lineMap]
  rintro ⟨s, _, hs⟩
  have hline : AffineMap.lineMap (k := ℝ) a b s = a + (b - a) * (s : ℂ) := by
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hline, edgeTransverse] at hs
  have heq := mul_left_cancel₀ (sub_ne_zero.mpr hab.symm) (add_left_cancel hs)
  have him := congrArg Complex.im heq
  exact ht (by simpa [Complex.mul_im] using him.symm)

/-- A finite union of closed edges is locally a single segment at an edge
midpoint missed by the other edges. Both transverse half-lines leave the union. -/
theorem eventually_edgeTransverse_notMem_finite_union {ι : Type*} {s : Finset ι}
    (A : ι → Set ℂ) (hclosed : ∀ j ∈ s, IsClosed (A j))
    {i : ι} {a b : ℂ} (hab : a ≠ b) (hAi : A i ⊆ segment ℝ a b)
    (hmiss : ∀ j ∈ s, j ≠ i → edgeTransverse a b 0 ∉ A j) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, edgeTransverse a b t ∉ ⋃ j ∈ s, A j) ∧
    (∀ᶠ t : ℝ in 𝓝[<] 0, edgeTransverse a b t ∉ ⋃ j ∈ s, A j) := by
  classical
  let rest := ⋃ j ∈ s.erase i, A j
  have hrest : IsClosed rest := (s.erase i).finite_toSet.isClosed_biUnion
    (fun j hj => hclosed j (Finset.mem_erase.mp hj).2)
  have hm : edgeTransverse a b 0 ∉ rest := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨hjs, hja⟩ := mem_iUnion.mp hj
    exact hmiss j (Finset.mem_erase.mp hjs).2 (Finset.mem_erase.mp hjs).1 hja
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, edgeTransverse a b t ∉ rest :=
    (continuous_edgeTransverse a b).continuousAt.eventually (hrest.isOpen_compl.mem_nhds hm)
  have off (t : ℝ) (ht : t ≠ 0) (htr : edgeTransverse a b t ∉ rest) :
      edgeTransverse a b t ∉ ⋃ j ∈ s, A j := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨hjs, hja⟩ := mem_iUnion.mp hj
    by_cases heq : j = i
    · subst j
      exact edgeTransverse_notMem_segment hab ht (hAi hja)
    · exact htr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨heq, hjs⟩, hja⟩⟩)
  constructor
  · filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with t ht hf
    exact off t (ne_of_gt ht) hf
  · filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with t ht hf
    exact off t (ne_of_lt ht) hf

private def transverseQuotient (t : ℝ) : ℂ :=
  ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) / (-1 / 2 - (t : ℂ) * Complex.I)

private theorem edgeTransverse_quotient {a b : ℂ} (hab : a ≠ b) (t : ℝ) :
    (b - edgeTransverse a b t) / (a - edgeTransverse a b t) = transverseQuotient t := by
  unfold edgeTransverse transverseQuotient
  rw [show b - (a + (b - a) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
    (b - a) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) by ring]
  rw [show a - (a + (b - a) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
    (b - a) * ((-1 / 2 : ℂ) - (t : ℂ) * Complex.I) by ring]
  exact mul_div_mul_left _ _ (sub_ne_zero.mpr hab.symm)

private theorem transverseQuotient_zero : transverseQuotient 0 = -1 := by
  norm_num [transverseQuotient]

private theorem transverseQuotient_im (t : ℝ) :
    (transverseQuotient t).im = t / ((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
  unfold transverseQuotient
  rw [Complex.div_im]
  simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

private theorem continuousAt_transverseQuotient : ContinuousAt transverseQuotient 0 := by
  unfold transverseQuotient
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  norm_num

private theorem tendsto_transverse_edgeLog_pos {a b : ℂ} (hab : a ≠ b) :
    Tendsto (fun t => (edgeLog (edgeTransverse a b t) a b).im)
      (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
  have h := continuousAt_transverseQuotient.continuousWithinAt (s := Ioi (0 : ℝ))
  have hmap : MapsTo transverseQuotient (Ioi (0 : ℝ)) {z : ℂ | 0 ≤ z.im} := fun t ht => by
    rw [mem_ofPred, transverseQuotient_im]
    exact div_nonneg ht.le (by positivity)
  have ht := h.tendsto_nhdsWithin hmap
  rw [transverseQuotient_zero] at ht
  have harg := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := (-1 : ℂ)) (by norm_num) (by simp)
  simpa only [Function.comp_def, edgeLog, Complex.log_im, edgeTransverse_quotient hab]
    using harg.comp ht

private theorem tendsto_transverse_edgeLog_neg {a b : ℂ} (hab : a ≠ b) :
    Tendsto (fun t => (edgeLog (edgeTransverse a b t) a b).im)
      (𝓝[<] (0 : ℝ)) (𝓝 (-Real.pi)) := by
  have h := continuousAt_transverseQuotient.continuousWithinAt (s := Iio (0 : ℝ))
  have hmap : MapsTo transverseQuotient (Iio (0 : ℝ)) {z : ℂ | z.im < 0} := fun t ht => by
    rw [mem_ofPred, transverseQuotient_im]
    exact div_neg_of_neg_of_pos ht (by positivity)
  have ht := h.tendsto_nhdsWithin hmap
  rw [transverseQuotient_zero] at ht
  have harg := Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z := (-1 : ℂ)) (by norm_num) (by simp)
  simpa only [Function.comp_def, edgeLog, Complex.log_im, edgeTransverse_quotient hab]
    using harg.comp ht

/-- At an interior edge midpoint away from the other edges, the imaginary
part of the polygon's log sum has transverse limits differing by `2π`. -/
theorem polygonLog_transverse_jump {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n)
    (hne : v i.castSucc ≠ v i.succ)
    (hoff : ∀ j : Fin n, j ≠ i →
      edgeTransverse (v i.castSucc) (v i.succ) 0 ∉ segment ℝ (v j.castSucc) (v j.succ)) :
    ∃ k : ℝ,
      Tendsto (fun t => (polygonLog v (edgeTransverse (v i.castSucc) (v i.succ) t)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (k + Real.pi)) ∧
      Tendsto (fun t => (polygonLog v (edgeTransverse (v i.castSucc) (v i.succ) t)).im)
        (𝓝[<] (0 : ℝ)) (𝓝 (k - Real.pi)) := by
  classical
  let q := edgeTransverse (v i.castSucc) (v i.succ)
  let f (t : ℝ) : ℂ := ∑ j ∈ Finset.univ.erase i, edgeLog (q t) (v j.castSucc) (v j.succ)
  have hc : ContinuousAt f 0 := by
    apply tendsto_finsetSum
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    have hcont := continuousOn_edgeLog (v j.castSucc) (v j.succ)
    have ho : IsOpen (segment ℝ (v j.castSucc) (v j.succ))ᶜ :=
      (isClosed_complex_segment _ _).isOpen_compl
    exact ((hcont.continuousAt (ho.mem_nhds (hoff j hn))).comp
      (continuous_edgeTransverse _ _).continuousAt).tendsto
  have hsplit (t : ℝ) :
      (polygonLog v (q t)).im = (f t).im + (edgeLog (q t) (v i.castSucc) (v i.succ)).im := by
    rw [polygonLog, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Complex.add_im]
  have him : ContinuousAt (fun t => (f t).im) 0 := Complex.continuous_im.continuousAt.comp hc
  refine ⟨(f 0).im, ?_, ?_⟩
  · exact (him.continuousWithinAt.tendsto.add (tendsto_transverse_edgeLog_pos hne)).congr'
      (Eventually.of_forall (fun t => (hsplit t).symm))
  · rw [sub_eq_add_neg]
    exact (him.continuousWithinAt.tendsto.add (tendsto_transverse_edgeLog_neg hne)).congr'
      (Eventually.of_forall (fun t => (hsplit t).symm))

/-- If a transverse line through one cycle edge leaves the frontier on
both sides, that cycle fills the entire boundary of the enclosed region. -/
theorem frontier_eq_polygonTrace_of_transverse {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hloop : v 0 = v (Fin.last n)) {V E : Set ℂ} (hV : IsOpen V)
    (hpV : IsConnected V) (hpE : IsConnected E)
    (htrace : polygonTrace v ⊆ frontier V) (hE : E ⊆ (frontier V)ᶜ)
    (happroach : frontier V ⊆ closure E) (hcover : (frontier V)ᶜ ⊆ V ∪ E)
    (i : Fin n) (hne : v i.castSucc ≠ v i.succ)
    (hoff : ∀ j : Fin n, j ≠ i →
      edgeTransverse (v i.castSucc) (v i.succ) 0 ∉ segment ℝ (v j.castSucc) (v j.succ))
    (hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, edgeTransverse (v i.castSucc) (v i.succ) t ∉ frontier V)
    (hneg : ∀ᶠ t : ℝ in 𝓝[<] 0, edgeTransverse (v i.castSucc) (v i.succ) t ∉ frontier V) :
    frontier V = polygonTrace v := by
  obtain ⟨x, hx⟩ := hpV.nonempty
  obtain ⟨y, hy⟩ := hpE.nonempty
  apply frontier_eq_polygonTrace_of_winding hloop hV hpV.isPreconnected hpE.isPreconnected
    htrace hE happroach hx hy
  intro heq
  have hconst (z : ℂ) (hz : z ∉ frontier V) : polygonLog v z = polygonLog v x := by
    rcases hcover hz with hzV | hzE
    · exact polygonLog_eq_on_preconnected hloop hpV.isPreconnected
        (fun _ hu hc => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hV) (htrace hc) hu) hx hzV
    · rw [heq]
      exact polygonLog_eq_on_preconnected hloop hpE.isPreconnected
        (hE.trans (compl_subset_compl.mpr htrace)) hy hzE
  let g (t : ℝ) := (polygonLog v (edgeTransverse (v i.castSucc) (v i.succ) t)).im
  have htpos : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (polygonLog v x).im) :=
    tendsto_const_nhds.congr' (hpos.mono (fun t ht => (congrArg Complex.im (hconst _ ht)).symm))
  have htneg : Tendsto g (𝓝[<] (0 : ℝ)) (𝓝 (polygonLog v x).im) :=
    tendsto_const_nhds.congr' (hneg.mono (fun t ht => (congrArg Complex.im (hconst _ ht)).symm))
  obtain ⟨k, hkpos, hkneg⟩ := polygonLog_transverse_jump v i hne hoff
  have h₁ := tendsto_nhds_unique htpos hkpos
  have h₂ := tendsto_nhds_unique htneg hkneg
  linarith [Real.pi_pos]

end

end Mo510489
