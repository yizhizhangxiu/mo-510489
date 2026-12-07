import Mo510489.FrontierDegree
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.LocallyFinite

/-!
# Parametrization of cycles of embedded arcs

Each edge has a unit interval of parameters before rescaling to the
interval of the registered statement. Straight edges give the polygonal case.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

private def cyclicArcAt {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve) (t : ℝ) : Plane :=
  if h : ⌊t⌋₊ < n then
    let i : Fin n := ⟨⌊t⌋₊, h⟩
    f i (t - i.val)
  else
    v (Fin.last n)

private theorem cyclicArcAt_on_halfOpen {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve) (i : Fin n)
    {t : ℝ} (ht : t ∈ Ico (i.val : ℝ) (i.val + 1)) :
    cyclicArcAt v f t = f i (t - i.val) := by
  have hfloor : ⌊t⌋₊ = i.val := (Nat.floor_eq_iff
    ((Nat.cast_nonneg i.val).trans ht.1)).mpr ⟨ht.1, by simpa only [Nat.cast_succ] using ht.2⟩
  unfold cyclicArcAt
  rw [dif_pos (hfloor ▸ i.isLt)]
  simp only [hfloor]

private theorem cyclicArcAt_last {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve) :
    cyclicArcAt v f (n : ℝ) = v (Fin.last n) := by
  simp [cyclicArcAt]

private theorem cyclicArcAt_on_closed {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve)
    (h₀ : ∀ i, f i 0 = v i.castSucc) (h₁ : ∀ i, f i 1 = v i.succ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (i.val : ℝ) (i.val + 1)) :
    cyclicArcAt v f t = f i (t - i.val) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact cyclicArcAt_on_halfOpen v f i ⟨ht.1, hlt⟩
  · rw [add_sub_cancel_left, h₁]
    by_cases hi : i.val + 1 < n
    · let j : Fin n := ⟨i.val + 1, hi⟩
      have hj : (j.val : ℝ) = i.val + 1 := by simp [j]
      have hm : ((i.val : ℝ) + 1) ∈ Ico (j.val : ℝ) (j.val + 1) := by rw [hj]; exact ⟨le_rfl, by linarith⟩
      rw [cyclicArcAt_on_halfOpen v f j hm, ← hj, sub_self, h₀]
      exact congrArg v (Fin.ext rfl)
    · have hn : i.val + 1 = n := by omega
      have ht' : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn
      rw [ht', cyclicArcAt_last]
      exact congrArg v (Fin.ext hn.symm)

private theorem exists_edge_interval {n : ℕ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) n) :
    ∃ i : Fin n, t ∈ Ico (i.val : ℝ) (i.val + 1) := by
  refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht.1).mpr ht.2⟩, Nat.floor_le ht.1, ?_⟩
  simpa only [Nat.cast_succ] using Nat.lt_floor_add_one t

private theorem iUnion_edge_intervals {n : ℕ} (hn : 0 < n) :
    (⋃ i : Fin n, Icc (i.val : ℝ) (i.val + 1)) = Icc (0 : ℝ) n := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    have hin : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨(Nat.cast_nonneg i.val).trans hi.1, hi.2.trans hin⟩
  · intro ht
    rcases lt_or_eq_of_le ht.2 with h | rfl
    · obtain ⟨i, hi⟩ := exists_edge_interval (n := n) ⟨ht.1, h⟩
      exact mem_iUnion.mpr ⟨i, hi.1, hi.2.le⟩
    · let i : Fin n := ⟨n - 1, by omega⟩
      have h : (i.val : ℝ) + 1 = n := by exact_mod_cast (show i.val + 1 = n by dsimp [i]; omega)
      exact mem_iUnion.mpr ⟨i, by rw [← h]; exact ⟨by linarith, le_rfl⟩⟩

private theorem continuousOn_cyclicArcAt {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → Plane)
    (f : Fin n → Curve) (h₀ : ∀ i, f i 0 = v i.castSucc) (h₁ : ∀ i, f i 1 = v i.succ)
    (hf : ∀ i, Continuous (f i)) : ContinuousOn (cyclicArcAt v f) (Icc (0 : ℝ) n) := by
  rw [← iUnion_edge_intervals hn]
  apply (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_Icc)
  intro i
  have hc : Continuous fun t : ℝ => f i (t - i.val) :=
    (hf i).comp (continuous_id.sub continuous_const)
  exact hc.continuousOn.congr (fun _ ht => cyclicArcAt_on_closed v f h₀ h₁ i ht)

private theorem image_cyclicArcAt_on_edge {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve)
    (h₀ : ∀ i, f i 0 = v i.castSucc) (h₁ : ∀ i, f i 1 = v i.succ) (i : Fin n) :
    cyclicArcAt v f '' Icc (i.val : ℝ) (i.val + 1) = f i '' interval := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - i.val, ⟨by linarith [ht.1], by linarith [ht.2]⟩, (cyclicArcAt_on_closed v f h₀ h₁ i ht).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have ht : (i.val : ℝ) + u ∈ Icc (i.val : ℝ) (i.val + 1) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨_, ht, by rw [cyclicArcAt_on_closed v f h₀ h₁ i ht, add_sub_cancel_left]⟩

private theorem injOn_cyclicArcAt {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve)
    (h₀ : ∀ i, f i 0 = v i.castSucc) (hf : ∀ i, Function.Injective (f i))
    (hv : Function.Injective (v ∘ Fin.castSucc))
    (hdis : ∀ i j : Fin n, i ≠ j →
      Disjoint (f i '' Ioo 0 1) (f j '' interval)) :
    InjOn (cyclicArcAt v f) (Ico (0 : ℝ) n) := by
  intro t ht u hu htu
  obtain ⟨i, hi⟩ := exists_edge_interval ht
  obtain ⟨j, hj⟩ := exists_edge_interval hu
  rw [cyclicArcAt_on_halfOpen v f i hi, cyclicArcAt_on_halfOpen v f j hj] at htu
  by_cases hij : i = j
  · subst j
    have heq := hf i htu
    linarith
  have at_start {a b : Fin n} {x y : ℝ} (ha : x ∈ Ico (a.val : ℝ) (a.val + 1))
      (hb : y ∈ Ico (b.val : ℝ) (b.val + 1)) (hne : a ≠ b)
      (hxy : f a (x - a.val) = f b (y - b.val)) : (a.val : ℝ) = x := by
    rcases lt_or_eq_of_le ha.1 with hlt | heq
    · exfalso
      have hinside : x - a.val ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [ha.2]⟩
      have hclosed : y - b.val ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have hx := mem_image_of_mem (f a) hinside
      have hy := mem_image_of_mem (f b) hclosed
      rw [hxy] at hx
      exact disjoint_left.mp (hdis a b hne) hx hy
    · exact heq
  have hti := at_start hi hj hij htu
  have huj := at_start hj hi (Ne.symm hij) htu.symm
  rw [← hti, ← huj] at htu
  simp only [sub_self, h₀] at htu
  exact (hij (hv htu)).elim

/-- A cyclic list of embedded edges with disjoint interiors and distinct
starting vertices gives a simple parametrization on the unit interval. -/
theorem exists_cyclicArc_parametrization {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → Plane)
    (f : Fin n → Curve) (h₀ : ∀ i, f i 0 = v i.castSucc) (h₁ : ∀ i, f i 1 = v i.succ)
    (hc : ∀ i, Continuous (f i)) (hf : ∀ i, Function.Injective (f i))
    (hloop : v 0 = v (Fin.last n)) (hv : Function.Injective (v ∘ Fin.castSucc))
    (hdis : ∀ i j : Fin n, i ≠ j →
      Disjoint (f i '' Ioo 0 1) (f j '' interval)) :
    ∃ (γ : Curve) (t : Fin (n + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧
      (∀ i, γ (t i) = v i) ∧
      (∀ i : Fin n, γ '' Icc (t i.castSucc) (t i.succ) = f i '' interval) ∧
      γ '' interval = ⋃ i : Fin n, f i '' interval := by
  let k : ℝ := n
  have hk : 0 < k := Nat.cast_pos.mpr hn
  let t (i : Fin (n + 1)) := (i.val : ℝ) / k
  let scale (x : ℝ) := k * x
  let γ : Curve := cyclicArcAt v f ∘ scale
  have hmono : StrictMono t := fun _ _ hi =>
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hi) hk
  have hscale : StrictMono scale := fun _ _ h => mul_lt_mul_of_pos_left h hk
  have hmul (a : ℝ) : scale (a / k) = a := by
    dsimp [scale]
    field_simp [hk.ne']
  have hscale_image (a b : ℝ) : scale '' Icc (a / k) (b / k) = Icc a b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hmul a ▸ hscale.monotone hx.1, hmul b ▸ hscale.monotone hx.2⟩
    · intro hy
      exact ⟨y / k, ⟨div_le_div_of_nonneg_right hy.1 hk.le,
        div_le_div_of_nonneg_right hy.2 hk.le⟩, hmul y⟩
  have hscale_unit : scale '' interval = Icc 0 (n : ℝ) := by
    simpa only [interval, zero_div, div_self hk.ne'] using hscale_image 0 k
  have hscale_maps : MapsTo scale interval (Icc 0 (n : ℝ)) := fun x hx =>
    hscale_unit ▸ mem_image_of_mem scale hx
  have hstart (i : Fin n) : cyclicArcAt v f (i.val : ℝ) = v i.castSucc := by
    rw [cyclicArcAt_on_halfOpen v f i ⟨le_rfl, by linarith⟩, sub_self, h₀]
  have hvertices (i : Fin (n + 1)) : γ (t i) = v i := by
    change cyclicArcAt v f (scale ((i.val : ℝ) / k)) = v i
    rw [hmul]
    by_cases hi : i.val < n
    · exact hstart ⟨i.val, hi⟩
    · have heq : i = Fin.last n := Fin.ext (by change i.val = n; have := i.isLt; omega)
      subst i
      exact cyclicArcAt_last v f
  have hzero : t 0 = 0 := by simp [t]
  have hone : t (Fin.last n) = 1 := by simp [t, k, hk.ne']
  refine ⟨γ, t, hmono, hzero, hone, ?_, ?_, ?_, hvertices, ?_, ?_⟩
  · exact (continuousOn_cyclicArcAt hn v f h₀ h₁ hc).comp
      ((continuous_const.mul continuous_id).continuousOn) hscale_maps
  · intro x hx y hy hxy
    have hmap : MapsTo scale (Ico 0 1) (Ico 0 (n : ℝ)) := fun u hu =>
      ⟨by simpa [scale] using hscale.monotone hu.1, by simpa [scale] using hscale hu.2⟩
    exact hscale.injective (injOn_cyclicArcAt v f h₀ hf hv hdis (hmap hx) (hmap hy) hxy)
  · rw [← hzero, ← hone, hvertices, hvertices, hloop]
  · intro i
    simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
    change (fun x => cyclicArcAt v f (scale x)) '' Icc ((i.val : ℝ) / k) ((i.val + 1) / k) = _
    rw [← image_image (f := scale) (g := cyclicArcAt v f), hscale_image, image_cyclicArcAt_on_edge v f h₀ h₁]
  · change (fun x => cyclicArcAt v f (scale x)) '' interval = _
    rw [← image_image (f := scale) (g := cyclicArcAt v f), hscale_unit, ← iUnion_edge_intervals hn, image_iUnion]
    exact iUnion_congr (image_cyclicArcAt_on_edge v f h₀ h₁)

/-- The straight-edged case of the cyclic arc parametrization. -/
theorem exists_polygon_parametrization {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → Plane)
    (hloop : v 0 = v (Fin.last n)) (hv : Function.Injective (v ∘ Fin.castSucc))
    (he : ∀ i : Fin n, v i.castSucc ≠ v i.succ)
    (hdis : ∀ i j : Fin n, i ≠ j →
      Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (segment ℝ (v j.castSucc) (v j.succ))) :
    ∃ (γ : Curve) (t : Fin (n + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧
      (∀ i, γ (t i) = v i) ∧
      (∀ i : Fin n, γ '' Icc (t i.castSucc) (t i.succ) = segment ℝ (v i.castSucc) (v i.succ)) ∧
      γ '' interval = ⋃ i : Fin n, segment ℝ (v i.castSucc) (v i.succ) := by
  let f (i : Fin n) : Curve := AffineMap.lineMap (v i.castSucc) (v i.succ)
  have hc (i : Fin n) : Continuous (f i) := by
    dsimp [f, AffineMap.lineMap_apply_module]
    fun_prop
  have hdis' (i j : Fin n) (hij : i ≠ j) : Disjoint (f i '' Ioo 0 1) (f j '' interval) := by
    simpa only [f, interval, ← openSegment_eq_image_lineMap, ← segment_eq_image_lineMap] using hdis i j hij
  simpa only [f, interval, ← segment_eq_image_lineMap] using
    exists_cyclicArc_parametrization hn v f (fun i => AffineMap.lineMap_apply_zero _ _)
      (fun i => AffineMap.lineMap_apply_one _ _) hc (fun i => AffineMap.lineMap_injective ℝ (he i)) hloop hv hdis'

/-- A cycle of the finite frontier graph is parametrized by a simple closed
polygonal curve contained in the original frontier. -/
theorem frontierCycle_has_simple_parametrization {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p : frontierVertices edges} {w : (frontierGraph edges).Walk p p} (hw : w.IsCycle) :
    ∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' interval ⊆ F ∧
      ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (γ (t i.castSucc)) (γ (t i.succ))) := by
  obtain ⟨v, hm, hloop, hinj, _, he, hdis⟩ := frontierCycle_indexed_segments hedges hF hw
  obtain ⟨γ, t, ht, ht0, ht1, hc, hi, hl, hvertices, himages, himage⟩ :=
    exists_polygon_parametrization (by omega) v hloop hinj (fun i => (he i).1) hdis
  refine ⟨γ, w.length, t, hm, ht, ht0, ht1, hc, hi, hl, ?_, ?_⟩
  · rw [himage]
    exact iUnion_subset (fun i => (he i).2)
  · intro i x hx
    rw [hvertices, hvertices, ← himages]
    exact mem_image_of_mem _ hx

end

end Mo510489
