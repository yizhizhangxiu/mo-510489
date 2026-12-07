import Mo510489.PolygonParametrization
import Mo510489.PolygonCycleWinding

/-!
# The polygonal boundary of the filled enclosure

At an interior point of one graph edge, the entire frontier agrees locally
with that edge. The jump of winding across it distinguishes the connected
interior and exterior and forces the graph cycle to cover the frontier.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

private theorem point_off_grid_of_mem_openSegment {L : Fin 2 → Finset ℝ}
    {a b x : Plane} (he : IsGridEdge L a b) (hx : x ∈ openSegment ℝ a b) :
    x ∉ gridVertices L := by
  obtain ⟨_, _, i, hi, _, hgap⟩ := he
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  intro hg
  apply hgap _ (hg i)
  change (AffineMap.lineMap (k := ℝ) a b t) i ∈ Ioo (a i) (b i)
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith only [mul_pos ht.1 (sub_pos.mpr hi)],
    by nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hi)]⟩

/-- Every cycle of a grid frontier separating a connected open interior
from a connected open exterior traces the entire boundary. -/
theorem frontierCycle_covers_frontier {L : Fin 2 → Finset ℝ} {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    {V : Set Plane} (ho : IsOpen V) (hcon : IsConnected V) (hext : IsConnected (closure V)ᶜ)
    (hregular : closure (closure V)ᶜ = Vᶜ) (hF : frontier V = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p : frontierVertices edges} {w : (frontierGraph edges).Walk p p} (hw : w.IsCycle) :
    ∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' interval = frontier V ∧
      ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (γ (t i.castSucc)) (γ (t i.succ))) := by
  obtain ⟨v, hm, hloop, hinj, hv, he, hdis⟩ := frontierCycle_indexed_segments hedges hF hw
  let e := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  let aff := Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv.toAffineEquiv.toAffineMap
  let z := e ∘ v
  let U := e '' V
  let E := (closure U)ᶜ
  let A (f : Plane × Plane) := e '' segment ℝ f.1 f.2
  have hs (a b : Plane) : e '' segment ℝ a b = segment ℝ (e a) (e b) :=
    image_segment ℝ aff a b
  have hs' (a b : Plane) : e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    image_openSegment ℝ aff a b
  have hU : IsOpen U := e.isOpenMap V ho
  have hcu : IsConnected U := hcon.image e e.continuous.continuousOn
  have hEimage : E = e '' (closure V)ᶜ := by
    change (closure (e '' V))ᶜ = _
    rw [e.image_compl, e.image_closure]
  have hcE : IsConnected E := hEimage.symm ▸ hext.image e e.continuous.continuousOn
  have huF : frontier U = ⋃ f ∈ edges, A f := by
    change frontier (e '' V) = _
    rw [← e.image_frontier, hF, image_iUnion]
    exact iUnion_congr (fun _ => image_iUnion)
  have hc : polygonTrace z = e '' (⋃ i : Fin w.length, segment ℝ (v i.castSucc) (v i.succ)) := by
    rw [polygonTrace, image_iUnion]
    exact iUnion_congr (fun i => (hs (v i.castSucc) (v i.succ)).symm)
  have htrace : polygonTrace z ⊆ frontier U := by
    rw [hc, ← e.image_frontier]
    exact image_mono (iUnion_subset fun i => (he i).2)
  have hreg : closure E = Uᶜ := by
    rw [hEimage, ← e.image_closure, hregular, e.image_compl]
  have happroach : frontier U ⊆ closure E := by
    rw [hreg, hU.frontier_eq]
    exact fun _ hz => hz.2
  have hcover : (frontier U)ᶜ ⊆ U ∪ E := by
    intro x hx
    by_cases hu : x ∈ U
    · exact Or.inl hu
    · exact Or.inr (fun hcl => hx (hU.frontier_eq.symm ▸ ⟨hcl, hu⟩))
  let i : Fin w.length := ⟨0, by omega⟩
  let a := z i.castSucc
  let b := z i.succ
  have hab : a ≠ b := fun h => (he i).1 (e.injective h)
  obtain ⟨f, hf, hEdge, hA, hAo⟩ : ∃ f ∈ edges, IsGridEdge L f.1 f.2 ∧
      A f = segment ℝ a b ∧ e '' openSegment ℝ f.1 f.2 = openSegment ℝ a b := by
    have ha := w.adj_getVert_succ i.isLt
    have ha' : (frontierGraph edges).Adj
        (w.getVert i.castSucc.val) (w.getVert i.succ.val) := ha
    have he' : (w.getVert i.castSucc.val).val ≠ (w.getVert i.succ.val).val :=
      fun h => ha'.1 (Subtype.ext h)
    rcases ha'.2 with h | h
    · refine ⟨_, h, (hedges _ h).resolve_left (fun h' => he' h'.1), ?_, ?_⟩
      · simpa only [A, a, b, z, Function.comp_apply, hv] using hs _ _
      · simpa only [a, b, z, Function.comp_apply, hv] using hs' _ _
    · refine ⟨_, h, (hedges _ h).resolve_left (fun h' => he'.symm h'.1), ?_, ?_⟩
      · rw [segment_symm ℝ a b]
        simpa only [A, a, b, z, Function.comp_apply, hv] using hs _ _
      · rw [openSegment_symm ℝ a b]
        simpa only [a, b, z, Function.comp_apply, hv] using hs' _ _
  have hmid := edgeTransverse_zero_mem_openSegment a b
  obtain ⟨x, hx, heq⟩ : edgeTransverse a b 0 ∈ e '' openSegment ℝ f.1 f.2 := hAo.symm ▸ hmid
  have hmiss (j : Plane × Plane) (hj : j ∈ edges) (hn : j ≠ f) :
      edgeTransverse a b 0 ∉ A j := by
    rintro ⟨y, hy, hyq⟩
    have hxy := e.injective (heq.trans hyq.symm)
    subst y
    rcases hedges j hj with ⟨hjend, hjgrid⟩ | hjgrid
    · rw [← hjend, segment_same] at hy
      exact point_off_grid_of_mem_openSegment hEdge hx ((mem_singleton_iff.mp hy).symm ▸ hjgrid)
    · exact disjoint_left.mp (hEdge.disjoint_openSegment hjgrid (Ne.symm hn)) hx hy
  have hclosed (j : Plane × Plane) (_ : j ∈ edges) : IsClosed (A j) := by
    change IsClosed (e '' segment ℝ j.1 j.2)
    rw [hs]
    exact isClosed_complex_segment _ _
  obtain ⟨hpos, hneg⟩ := eventually_edgeTransverse_notMem_finite_union A hclosed hab hA.subset hmiss
  have hoff (j : Fin w.length) (hn : j ≠ i) :
      edgeTransverse a b 0 ∉ segment ℝ (z j.castSucc) (z j.succ) := by
    intro h
    have hm' : edgeTransverse a b 0 ∈ e '' openSegment ℝ (v i.castSucc) (v i.succ) := by
      rw [hs']
      exact hmid
    change edgeTransverse a b 0 ∈ segment ℝ (e (v j.castSucc)) (e (v j.succ)) at h
    rw [← hs] at h
    obtain ⟨u, hu, he'⟩ := hm'
    obtain ⟨q, hq, hq'⟩ := h
    exact disjoint_left.mp (hdis i j (Ne.symm hn)) hu (e.injective (he'.trans hq'.symm) ▸ hq)
  have hout : frontier U = polygonTrace z :=
    frontier_eq_polygonTrace_of_transverse (congrArg e hloop) hU hcu hcE htrace
      (compl_subset_compl.mpr frontier_subset_closure) happroach hcover i hab hoff
      (huF.symm ▸ hpos) (huF.symm ▸ hneg)
  have hwhole := e.injective.image_injective ((e.image_frontier V).trans (hout.trans hc))
  obtain ⟨γ, t, ht, ht0, ht1, hg, hi, hl, hvtx, himages, himage⟩ :=
    exists_polygon_parametrization (by omega) v hloop hinj (fun i => (he i).1) hdis
  refine ⟨γ, w.length, t, hm, ht, ht0, ht1, hg, hi, hl, himage.trans hwhole.symm, ?_⟩
  intro j u hu
  rw [hvtx, hvtx, ← himages]
  exact mem_image_of_mem _ hu

/-- Compact subsets of the original domain admit filled enclosures with an
entire boundary parametrized by a single simple polygonal loop. -/
theorem exists_relativelyCompact_simple_polygon_boundary
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Set Plane, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      IsConnected V ∧ IsConnected Vᶜ ∧
      ∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
        3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
        ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' interval = frontier V ∧
        ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
          (segment ℝ (γ (t i.castSucc)) (γ (t i.succ))) := by
  obtain ⟨V, _, _, ho, hKV, hVc, hVU, hcon, hext, hreg, hedges, hF, _, _, _, hw⟩ :=
    exists_relativelyCompact_cycle_frontier_enclosure hU hsc hK hKU
  exact ⟨V, ho, hKV, hVc, hVU, hcon, hreg ▸ hext.closure,
    frontierCycle_covers_frontier hedges ho hcon hext hreg hF hw⟩

/-- The compact enclosure construction reduces the polygon exhaustion to
simple connectedness of bounded planar domains with connected complement. -/
theorem jordanEnclosure_of_connected_complement
    (simplyConnected : ∀ V : Set Plane, IsOpen V → Bornology.IsBounded V → IsConnected V →
      IsConnected Vᶜ → OMA.S_mo_510489.IsSimplyConnected V)
    {U : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U) :
    JordanEnclosure U := by
  intro W _ _ hWc hWU
  obtain ⟨V, ho, hWV, hVc, hVU, hcon, hext, hcurve⟩ :=
    exists_relativelyCompact_simple_polygon_boundary hU hsc hWc hWU
  have hb := hVc.isBounded.subset (subset_closure : V ⊆ closure V)
  exact ⟨V, ⟨ho, hb, simplyConnected V ho hb hcon hext, hcurve⟩, hWV, hVc, hVU⟩

/-- With the planar simple-connectedness criterion and Bishop's normalized
geometry, the registered crosscut decomposition follows. -/
theorem crosscutDecomposition_of_connected_complement_and_bishop
    (simplyConnected : ∀ V : Set Plane, IsOpen V → Bornology.IsBounded V → IsConnected V →
      IsConnected Vᶜ → OMA.S_mo_510489.IsSimplyConnected V)
    (bishop : NormalizedBishopPolygonInput) : CrosscutDecomposition :=
  crosscutDecomposition_of_normalized_polygon_inputs
    (fun _ hU hsc _ => jordanEnclosure_of_connected_complement simplyConnected hU hsc) bishop

end

end Mo510489
