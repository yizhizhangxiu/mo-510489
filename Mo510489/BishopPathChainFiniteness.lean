import Mo510489.BishopFirstStopFinite
import Mo510489.BishopBranchLocalFiniteness
import Mo510489.BishopAntichainCuts
import Mo510489.BishopRecursiveLevels

/-! # Recursive centers along a fixed root-to-vertex path -/

namespace Mo510489

open Set Metric Filter SimpleGraph
open scoped Topology
open OMA.S_mo_510489 (Plane Curve)

noncomputable section

namespace EmbeddedArcGraph

variable {K : Set Plane} (E : EmbeddedArcGraph K)

/-- With no parallel arcs the standard parameterization covers the full geometric walk. -/
theorem walkParameter_image_eq (hno : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C))
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {u v : E.Vertex} (p : E.graph.Walk u v) :
    walkParameter H p '' Icc 0 (p.length : ℝ) = E.walkImage p := by
  apply subset_antisymm (image_subset_iff.mpr fun _ ht => walkParameter_mem_walkImage H p ht)
  induction p with
  | nil =>
    rintro w (⟨v,hv,rfl⟩ | hw)
    · simp only [Walk.support_nil, List.mem_singleton] at hv
      subst v
      exact ⟨0,⟨le_rfl,by simp⟩,rfl⟩
    · obtain ⟨j,_⟩ := mem_iUnion.mp hw
      exact (List.not_mem_nil j.property).elim
  | @cons a b z h p ih =>
    have hlen : ((p.cons h).length : ℝ) = (p.length : ℝ)+1 := by simp
    have htail {w : Plane} (hw : w ∈ E.walkImage p) :
        w ∈ walkParameter H (p.cons h) '' Icc 0 ((p.cons h).length : ℝ) := by
      obtain ⟨t,ht,rfl⟩ := ih hw
      refine ⟨t+1, ⟨by linarith [ht.1], by rw [hlen]; linarith [ht.2]⟩, ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht'
      · simp [walkParameter,(H h).last]
      · simp [walkParameter,show ¬ t+1 ≤ 1 by linarith]
    rintro w (⟨u,hu,rfl⟩ | hw)
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨0,⟨le_rfl,by positivity⟩,walkParameter_zero H _⟩
      · exact htail (E.vertex_mem_walkImage hu)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      rcases List.mem_cons.mp j.property with hjh | hjp
      · have hjEq : j.val = (H h).edge := E.edge_eq_of_same_endpoints hno
          (Sym2.eq_iff.mp (hjh.trans (H h).endpoints.symm))
        rw [hjEq, ← (H h).closed_image] at hj
        obtain ⟨t,ht,rfl⟩ := hj
        exact ⟨t,⟨ht.1, by rw [hlen]; linarith [ht.2,Nat.cast_nonneg (α := ℝ) p.length]⟩,
          if_pos ht.2⟩
      · exact htail (Or.inr (mem_iUnion.mpr ⟨⟨j.val,hjp⟩,hj⟩))

end EmbeddedArcGraph

/-- A simple walk with an interior root can visit the omitted boundary only at
its terminal vertex, even when the traversal ends at a boundary leaf. -/
theorem walkImage_subset_medialAxis_insert_end {P : Set Plane}
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {r z : E.Vertex} (hr : r.val ∈ P) {p : E.graph.Walk r z} (hp : p.IsPath) :
    E.walkImage p ⊆ insert z.val (medialAxis P) := by
  have hv {u : E.Vertex} (hu : u ∈ p.support) : u.val ∈ insert z.val (medialAxis P) := by
    by_cases he : u = z
    · exact Or.inl (congrArg Subtype.val he)
    have hP : u.val ∈ P := by
      by_contra hn
      have hne : u ≠ r := fun h => hn (h ▸ hr)
      have hsub : (E.graph.neighborSet u).Subsingleton := fun _ h₁ _ h₂ => (hleaf u hn).unique h₁ h₂
      exact hp.isTrail.not_mem_support_of_subsingleton_neighborSet hne he hsub hu
    apply Or.inr
    exact Eq.mpr (congrArg (fun S : Set Plane => u.val ∈ S) hmed) (Or.inl ⟨u.property,hP⟩)
  rintro _ (⟨u,hu,rfl⟩ | h)
  · exact hv hu
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  rcases (E.mem_closedArc_iff j.val _).mp hj with he | he | hi
  · exact he ▸ hv (p.fst_mem_support_of_mem_edges j.property)
  · exact he ▸ hv (p.snd_mem_support_of_mem_edges j.property)
  · exact Or.inr (hmed.symm ▸ Or.inr (mem_iUnion.mpr ⟨j.val,hi⟩))

/-- Every prefix ending at an interior medial center stays in the actual medial axis. -/
theorem walkParameter_prefix_medial {P : Set Plane} {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {r z : E.Vertex} (hr : r.val ∈ P) {p : E.graph.Walk r z} (hp : p.IsPath)
    {t : ℝ} (ht : t ∈ Icc 0 (p.length : ℝ)) (hm : EmbeddedArcGraph.walkParameter H p t ∈ medialAxis P) :
    MapsTo (EmbeddedArcGraph.walkParameter H p) (Icc 0 t) (medialAxis P) := by
  intro s hs
  have hs' : s ∈ Icc 0 (p.length : ℝ) := ⟨hs.1,hs.2.trans ht.2⟩
  rcases walkImage_subset_medialAxis_insert_end hmed hleaf hr hp
    (EmbeddedArcGraph.walkParameter_mem_walkImage H p hs') with he | h
  · have hlen := EmbeddedArcGraph.walkParameter_injective H hp hs' ⟨by positivity,le_rfl⟩
      (he.trans (EmbeddedArcGraph.walkParameter_end H p).symm)
    exact (hs.2.antisymm (hlen ▸ ht.2)) ▸ hm
  · exact h

/-- A strict separating parent of a visited child occurs at a strictly smaller
parameter of the same walk. The prefix need only lie in the domain up to the child. -/
theorem exists_parent_on_walk_prefix {P : Set Plane} {E : EmbeddedArcGraph (closure (medialAxis P))}
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {r z : E.Vertex} (p : E.graph.Walk r z) {t : ℝ} (ht : t ∈ Icc 0 (p.length : ℝ))
    (hm : MapsTo (EmbeddedArcGraph.walkParameter H p) (Icc 0 t) (medialAxis P))
    {c : Plane} (hne : c ≠ EmbeddedArcGraph.walkParameter H p t)
    (hsep : EmbeddedArcGraph.walkParameter H p t ∉ connectedComponentIn (medialAxis P \ {c}) r.val) :
    ∃ s ∈ Ico 0 t, EmbeddedArcGraph.walkParameter H p s = c := by
  let g := EmbeddedArcGraph.walkParameter H p
  obtain ⟨_,hl⟩ := EmbeddedArcGraph.walkParameter_lipschitz H p
  have hc : IsPreconnected (g '' Icc 0 t) :=
    isPreconnected_Icc.image g (hl.continuousOn.mono (Icc_subset_Icc_right ht.2))
  have hmem : c ∈ g '' Icc 0 t := by
    by_contra hn
    have hsub : g '' Icc 0 t ⊆ medialAxis P \ {c} := fun w hw =>
      ⟨hm.image_subset hw,fun (he : w = c) => hn (he ▸ hw)⟩
    apply hsep
    exact hc.subset_connectedComponentIn ⟨0,⟨le_rfl,ht.1⟩,EmbeddedArcGraph.walkParameter_zero H p⟩
      hsub ⟨t,⟨ht.1,le_rfl⟩,rfl⟩
  obtain ⟨s,hs,he⟩ := hmem
  exact ⟨s,⟨hs.1,lt_of_le_of_ne hs.2 (fun hst => hne (hst ▸ he.symm))⟩,he⟩

/-- With at most one parameter per depth, every missed depth ends the path chain.
If no depth is missed, each point belongs to a single strictly increasing sequence. -/
theorem finite_levels_or_strict_parameter_chain (D : ℕ → Set ℝ) (step : ℝ → ℝ → Prop)
    (hsing : ∀ n, (D n).Subsingleton)
    (hprev : ∀ n t, t ∈ D (n+1) → ∃ s ∈ D n, s < t ∧ step s t) :
    (⋃ n, D n).Finite ∨ ∃ t : ℕ → ℝ, (∀ n, D n = {t n}) ∧ StrictMono t ∧
      ∀ n, step (t n) (t (n+1)) := by
  classical
  by_cases h : ∀ n, (D n).Nonempty
  · choose t ht using h
    have hh n : t n < t (n+1) ∧ step (t n) (t (n+1)) := by
      obtain ⟨s,hs,hh⟩ := hprev n _ (ht (n+1))
      exact hsing n hs (ht n) ▸ hh
    exact Or.inr ⟨t,fun n => (hsing n).eq_singleton_of_mem (ht n),
      strictMono_nat_of_lt_succ (fun n => (hh n).1),fun n => (hh n).2⟩
  · push Not at h
    obtain ⟨N,hN⟩ := h
    have hempty (n : ℕ) (hn : N ≤ n) : ¬ (D n).Nonempty := by
      induction n, hn using Nat.le_induction with
      | base => rw [hN]; exact Set.not_nonempty_empty
      | succ k _ ih =>
        rintro ⟨t,ht⟩
        obtain ⟨s,hs,_⟩ := hprev k t ht
        exact ih ⟨s,hs⟩
    apply Or.inl
    apply ((finite_Iio N).biUnion (fun n _ => (hsing n).finite)).subset
    intro t ht
    obtain ⟨n,hn⟩ := mem_iUnion.mp ht
    exact mem_iUnion₂.mpr ⟨n,lt_of_not_ge (fun h => hempty n h ⟨t,hn⟩),hn⟩

/-- A finite or infinite strictly advancing chain on a compact parameter interval
visits a positive clearance floor at only finitely many parameter values. -/
theorem finite_high_clearance_parameters {P : Set Plane} (hp : JordanPolygon P) {g : Curve}
    {b : ℝ} (hg : ContinuousOn g (Icc 0 b)) (D : ℕ → Set ℝ)
    (hD : ∀ n, D n ⊆ Icc 0 b)
    (hsing : ∀ n, (D n).Subsingleton) {κ C : ℝ} (hκ : 0 < κ)
    (hprev : ∀ n t, t ∈ D (n+1) → ∃ s ∈ D n, s < t ∧ ContactChordStep P κ C (g s) (g t))
    {d : ℝ} (hd : 0 < d) :
    ((⋃ n, D n) ∩ {t | d ≤ clearance P (g t)}).Finite := by
  classical
  rcases finite_levels_or_strict_parameter_chain D _ hsing hprev with hf | ⟨t,he,ht,hstep⟩
  · exact hf.inter_of_left _
  have htD n : t n ∈ D n := he n ▸ mem_singleton _
  have htI n := hD n (htD n)
  have hbdd : BddAbove (range t) := ⟨b,by rintro _ ⟨n,rfl⟩; exact (htI n).2⟩
  let u := ⨆ n, t n
  have hlim : Tendsto t atTop (𝓝 u) := tendsto_atTop_ciSup ht.monotone hbdd
  have hI : u ∈ Icc 0 b := isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall htI)
  have hglim : Tendsto (fun n => g (t n)) atTop (𝓝 (g u)) :=
    (hg u hI).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall htI⟩)
  have hout := notMem_of_tendsto_contact_chord_steps hp hκ hstep hglim
  have h0 : clearance P (g u) = 0 := infDist_zero_of_mem hout
  have hcl : Tendsto (fun n => clearance P (g (t n))) atTop (𝓝 0) :=
    h0 ▸ ((continuous_infDist_pt Pᶜ).tendsto _).comp hglim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hcl.eventually_lt_const hd)
  apply ((finite_Iio N).image t).subset
  rintro a ⟨ha,had⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp ha
  have hat : a = t n := by simpa only [he n,mem_singleton_iff] using hn
  subst a
  exact ⟨n,lt_of_not_ge (fun h => (hN n h).not_ge had),rfl⟩

/-- A single root-facing antichain meets each parameterized simple tree walk in
at most one parameter, including when the center is the root itself. -/
theorem antichain_parameters_subsingleton {P : Set Plane} (hp : JordanPolygon P)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (htree : E.graph.IsTree)
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {r z : E.Vertex} {p : E.graph.Walk r z} (hpw : p.IsPath)
    {B : Set Plane} (hB : RootFacingMedialAntichain P r.val B) :
    {t ∈ Icc 0 (p.length : ℝ) | EmbeddedArcGraph.walkParameter H p t ∈ B}.Subsingleton := by
  let g := EmbeddedArcGraph.walkParameter H p
  have hinj := EmbeddedArcGraph.walkParameter_injective H hpw
  have excl {s t : ℝ} (hs : s ∈ Icc 0 (p.length : ℝ)) (ht : t ∈ Icc 0 (p.length : ℝ))
      (hsg : g s ∈ B) (htg : g t ∈ B) (hst : s < t) : False := by
    have hy := hB _ hsg _ htg (fun he => hst.ne (hinj hs ht he))
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst s
      have hz : g 0 = r.val := EmbeddedArcGraph.walkParameter_zero H p
      exact (connectedComponentIn_nonempty_iff.mp ⟨_,hy⟩).2 hz.symm
    · exact E.walkParameter_earlier_separates_later subset_closure htree
        (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) H hpw h hst ht.2 hy
  rintro s ⟨hs,hsg⟩ t ⟨ht,htg⟩
  exact le_antisymm (le_of_not_gt (excl ht hs htg hsg)) (le_of_not_gt (excl hs ht hsg htg))

/-- For outward recursion, sibling incomparability alone implies at most one
parameter at each depth. Recover the common parent inside the strict prefix and
use that deleting a later sibling leaves the prefix to the parent intact. -/
theorem walk_level_subsingleton_of_sibling_antichain {P : Set Plane} (hp : JordanPolygon P)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (htree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {r z : E.Vertex} (hr : r.val ∈ P) {p : E.graph.Walk r z} (hpw : p.IsPath)
    (level : ℕ → Set Plane) (child : Plane → Set Plane) (h₀ : level 0 ⊆ {r.val})
    (haxis : ∀ n, level n ⊆ medialAxis P) (hanti : ∀ c, RootFacingMedialAntichain P c (child c))
    (hprev : ∀ n y, y ∈ level (n+1) → ∃ c ∈ level n, y ∈ child c ∧ c ≠ y ∧
      y ∉ connectedComponentIn (medialAxis P \ {c}) r.val) (n : ℕ) :
    {t ∈ Icc 0 (p.length : ℝ) | EmbeddedArcGraph.walkParameter H p t ∈ level n}.Subsingleton := by
  let g := EmbeddedArcGraph.walkParameter H p
  have hinj := EmbeddedArcGraph.walkParameter_injective H hpw
  obtain ⟨_,hLip⟩ := EmbeddedArcGraph.walkParameter_lipschitz H p
  induction n with
  | zero =>
    rintro s ⟨hs,hsg⟩ t ⟨ht,htg⟩
    exact hinj hs ht ((show g s = r.val from h₀ hsg).trans (show g t = r.val from h₀ htg).symm)
  | succ n ih =>
    have parent {t : ℝ} (ht : t ∈ Icc 0 (p.length : ℝ)) (hy : g t ∈ level (n+1)) :
        ∃ a ∈ Ico 0 t, g a ∈ level n ∧ g t ∈ child (g a) := by
      obtain ⟨c,hc,hchild,hne,hsep⟩ := hprev n _ hy
      obtain ⟨a,ha,he⟩ := exists_parent_on_walk_prefix H p ht
        (walkParameter_prefix_medial hmed hleaf H hr hpw ht (haxis _ hy)) hne hsep
      change g a = c at he
      exact ⟨a,ha,he.symm ▸ hc,he.symm ▸ hchild⟩
    have excl {s t : ℝ} (hs : s ∈ Icc 0 (p.length : ℝ)) (ht : t ∈ Icc 0 (p.length : ℝ))
        (hsg : g s ∈ level (n+1)) (htg : g t ∈ level (n+1)) (hst : s < t) : False := by
      obtain ⟨a,ha,hap,hsa⟩ := parent hs hsg
      obtain ⟨b,hb,hbp,htb⟩ := parent ht htg
      have haI : a ∈ Icc 0 (p.length : ℝ) := ⟨ha.1,ha.2.le.trans hs.2⟩
      have hab : a = b := ih ⟨haI,hap⟩ ⟨⟨hb.1,hb.2.le.trans ht.2⟩,hbp⟩
      subst b
      have htC := hanti _ _ hsa _ htb (fun he => hst.ne (hinj hs ht he))
      let S := medialAxis P \ {g s}
      have hsub : g '' Icc 0 a ⊆ S := by
        rintro _ ⟨v,hv,rfl⟩
        exact ⟨walkParameter_prefix_medial hmed hleaf H hr hpw haI (haxis n hap) hv,
          fun he => (hv.2.trans_lt ha.2).ne (hinj ⟨hv.1,hv.2.trans haI.2⟩ hs he)⟩
      have hconn : IsPreconnected (g '' Icc 0 a) :=
        isPreconnected_Icc.image g (hLip.continuousOn.mono (Icc_subset_Icc_right haI.2))
      have haC : g a ∈ connectedComponentIn S r.val := hconn.subset_connectedComponentIn
        ⟨0,⟨le_rfl,ha.1⟩,EmbeddedArcGraph.walkParameter_zero H p⟩ hsub ⟨a,⟨ha.1,le_rfl⟩,rfl⟩
      have hzC : g t ∈ connectedComponentIn S r.val := (connectedComponentIn_eq haC).symm ▸ htC
      exact E.walkParameter_earlier_separates_later subset_closure htree
        (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) H hpw (ha.1.trans_lt ha.2) hst ht.2 hzC
    rintro s ⟨hs,hsg⟩ t ⟨ht,htg⟩
    exact le_antisymm (le_of_not_gt (excl ht hs htg hsg)) (le_of_not_gt (excl hs ht hsg htg))

/-- An infinite branch may have infinitely many stops near a boundary leaf, but
only finitely many points of any depth at a given positive clearance lie on a walk. -/
theorem finite_level_centers_on_walk_above_clearance {P : Set Plane} (hp : JordanPolygon P)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (htree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {r z : E.Vertex} (hr : r.val ∈ P) {p : E.graph.Walk r z} (hpw : p.IsPath)
    (level : ℕ → Set Plane) (haxis : ∀ n, level n ⊆ medialAxis P)
    (hanti : ∀ n, RootFacingMedialAntichain P r.val (level n)) {κ C : ℝ} (hκ : 0 < κ)
    (hprev : ∀ n y, y ∈ level (n+1) → ∃ c ∈ level n, c ≠ y ∧
      y ∉ connectedComponentIn (medialAxis P \ {c}) r.val ∧ ContactChordStep P κ C c y)
    {d : ℝ} (hd : 0 < d) :
    (((⋃ n, level n) ∩ E.walkImage p) ∩ {z | d ≤ clearance P z}).Finite := by
  let g := EmbeddedArcGraph.walkParameter H p
  let D n := {t ∈ Icc 0 (p.length : ℝ) | g t ∈ level n}
  obtain ⟨_,hLip⟩ := EmbeddedArcGraph.walkParameter_lipschitz H p
  have hfin := finite_high_clearance_parameters hp hLip.continuousOn D (fun _ _ ht => ht.1)
    (fun n => antichain_parameters_subsingleton hp htree H hpw (hanti n)) hκ (C := C) (by
      intro n t ht
      obtain ⟨c,hc,hne,hsep,hstep⟩ := hprev n _ ht.2
      obtain ⟨s,hs,he⟩ := exists_parent_on_walk_prefix H p ht.1
        (walkParameter_prefix_medial hmed hleaf H hr hpw ht.1 (haxis _ ht.2)) hne hsep
      change g s = c at he
      refine ⟨s,⟨⟨hs.1,hs.2.le.trans ht.1.2⟩,he.symm ▸ hc⟩,hs.2,?_⟩
      change ContactChordStep P κ C (g s) (g t)
      rwa [he]) hd
  apply (hfin.image g).subset
  rintro y ⟨⟨hy,hw⟩,hd'⟩
  rw [← E.walkParameter_image_eq (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) H p] at hw
  obtain ⟨t,ht,rfl⟩ := hw
  obtain ⟨n,hn⟩ := mem_iUnion.mp hy
  exact ⟨t,⟨mem_iUnion.mpr ⟨n,ht,hn⟩,hd'⟩,rfl⟩

/-- Global positive-clearance finiteness follows by the finite cover by root-to-vertex
walks. Neither a global bound on depth nor an interior terminal-vertex hypothesis is needed. -/
theorem JordanPolygon.finite_level_centers_above_clearance {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P)
    (level : ℕ → Set Plane) (haxis : ∀ n, level n ⊆ medialAxis P)
    (hanti : ∀ n, RootFacingMedialAntichain P root (level n)) {κ C : ℝ} (hκ : 0 < κ)
    (hprev : ∀ n y, y ∈ level (n+1) → ∃ c ∈ level n, c ≠ y ∧
      y ∉ connectedComponentIn (medialAxis P \ {c}) root ∧ ContactChordStep P κ C c y)
    {d : ℝ} (hd : 0 < d) :
    ((⋃ n, level n) ∩ {z | d ≤ clearance P z}).Finite := by
  classical
  obtain ⟨E,htree,hmed,hsel,hleaf,hQ⟩ := hp.exists_medialAxis_tree_with_quadratic {root}
  let r : E.Vertex := ⟨root,hsel root (by simp) hr⟩
  choose p hpath using fun v : E.Vertex => htree.connected.exists_isPath r v
  let H {u v : E.Vertex} (h : E.graph.Adj u v) := E.quadraticStepOfAdj hQ h
  have hf := finite_iUnion (fun v => finite_level_centers_on_walk_above_clearance hp htree hmed hleaf H
    (r := r) hr.1 (hpath v) level haxis hanti hκ hprev hd)
  apply hf.subset
  rintro y ⟨hy,hyd⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hy
  obtain ⟨v,hv⟩ := mem_iUnion.mp (E.cover_by_root_walks htree r p (subset_closure (haxis n hn)))
  exact mem_iUnion.mpr ⟨v,⟨⟨mem_iUnion.mpr ⟨n,hn⟩,hv⟩,hyd⟩⟩

/-- The union of all recursive levels is locally finite as a family of distinct
center singletons in the medial axis. -/
theorem JordanPolygon.locallyFinite_recursive_level_centers {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {root : Plane} (hr : root ∈ medialAxis P)
    (level : ℕ → Set Plane) (haxis : ∀ n, level n ⊆ medialAxis P)
    (hanti : ∀ n, RootFacingMedialAntichain P root (level n)) {κ C : ℝ} (hκ : 0 < κ)
    (hprev : ∀ n y, y ∈ level (n+1) → ∃ c ∈ level n, c ≠ y ∧
      y ∉ connectedComponentIn (medialAxis P \ {c}) root ∧ ContactChordStep P κ C c y) :
    let S := {x : medialAxis P | x.val ∈ ⋃ n, level n}
    LocallyFinite (fun c : S => ({c.val} : Set (medialAxis P))) := by
  intro S
  apply locallyFinite_centers_of_finite_branch_cover hp.1 hproper (fun _ : Unit => S)
  · exact fun x hx => mem_iUnion.mpr ⟨(),hx⟩
  · intro _ d hd
    have hf := hp.finite_level_centers_above_clearance hr level haxis hanti hκ hprev hd
    exact (hf.preimage (f := (Subtype.val : medialAxis P → Plane)) Subtype.val_injective.injOn).subset
      (fun _ h => ⟨h.1,h.2⟩)

/-- The actual outward first-stop recursion has locally finite centers across all
depths, using the same poles and children as its branch superlevel guarantees. -/
theorem JordanPolygon.exists_locallyFinite_outward_stop_recursion {P : Set Plane} (hp : JordanPolygon P)
    {r : Plane} (hr : r ∈ medialAxis P) (hproper : P ≠ univ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Q : (x : medialAxis P) → ↥(medialBranches P x.val) → Plane) (child : Plane → Set Plane),
      (∀ (x : medialAxis P) (B), IsBranchStopPole P x.val B.val (Q x B)) ∧
      (∀ x : medialAxis P, (child x.val).Finite ∧ RootFacingMedialAntichain P x.val (child x.val) ∧
        (∀ c ∈ child x.val, OutwardMedialStep P r x.val c ∧ ContactChordStep P κ 96 x.val c ∧
          c ∈ Subtype.val '' rootStopGeneration hp x.property hproper (Q x) κ) ∧
        ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P r x.val z.val →
          let q := Complex.orthonormalBasisOneI.repr.symm (Q x (medialBranchOf z))
          κ ≤ rootFarArcSineMax hp x.property hproper q z →
          ∃ c ∈ child x.val, MedialFirstHitPath hp x.property hproper q κ z.val c) ∧
      (∀ n, (medialStopLevel child r n).Finite ∧ medialStopLevel child r n ⊆ medialAxis P ∧
        RootFacingMedialAntichain P r (medialStopLevel child r n)) ∧
      (∀ d > 0, ((⋃ n, medialStopLevel child r n) ∩ {z | d ≤ clearance P z}).Finite) ∧
      LocallyFinite (fun c : {x : medialAxis P | x.val ∈ ⋃ n, medialStopLevel child r n} =>
        ({c.val} : Set (medialAxis P))) := by
  obtain ⟨Q,child,hQ,hchild,hlevel⟩ := hp.exists_outward_stop_recursion hr hproper hκ
  let level := medialStopLevel child r
  have haxis (n) : level n ⊆ medialAxis P := (hlevel n).2.1
  have hanti (n) : RootFacingMedialAntichain P r (level n) := (hlevel n).2.2
  have hprev n y (hy : y ∈ level (n+1)) : ∃ c ∈ level n, c ≠ y ∧
      y ∉ connectedComponentIn (medialAxis P \ {c}) r ∧ ContactChordStep P κ 96 c y := by
    obtain ⟨c,hc,hyc⟩ := mem_iUnion₂.mp hy
    obtain ⟨hstep,hchord,_⟩ := (hchild ⟨c,haxis n hc⟩).2.2.1 y hyc
    exact ⟨c,hc,Ne.symm hstep.1.2,hstep.2,hchord⟩
  exact ⟨Q,child,hQ,hchild,hlevel,fun _ hd =>
    hp.finite_level_centers_above_clearance hr level haxis hanti hκ hprev hd,
    hp.locallyFinite_recursive_level_centers hproper hr level haxis hanti hκ hprev⟩

end

end Mo510489
