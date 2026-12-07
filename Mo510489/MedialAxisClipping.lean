import Mo510489.MedialAxisConics
import Mo510489.PolynomialSignIntervals

/-!
# Clipping candidate bisectors to a polygonal medial axis

For polynomial coordinates of a parametrized curve, a finite sign test
decides the active projections, their ordering and equality, and
membership in each boundary segment.
-/

namespace Mo510489

open Set Metric Polynomial
open scoped InnerProductSpace
open OMA.S_mo_510489

noncomputable section

private abbrev Coordinates := Fin 2 → Polynomial ℝ

private def evalPlane (f : Coordinates) (t : ℝ) : Plane :=
  WithLp.toLp 2 (fun i => (f i).eval t)

@[simp] private theorem evalPlane_coord (f : Coordinates) (t : ℝ) (i : Fin 2) :
    evalPlane f t i = (f i).eval t := rfl

private theorem continuous_evalPlane (f : Coordinates) : Continuous (evalPlane f) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (f i).continuous)

private def projectionPoly (f : Coordinates) (a b : Plane) : Polynomial ℝ :=
  ((f 0 - C (a 0)) * C ((b - a) 0) + (f 1 - C (a 1)) * C ((b - a) 1)) *
    C ((‖b - a‖ ^ 2)⁻¹)

private theorem eval_projectionPoly (f : Coordinates) (a b : Plane) (t : ℝ) :
    (projectionPoly f a b).eval t = edgeProjectionParam (evalPlane f t) a b := by
  simp only [projectionPoly, edgeProjectionParam, PiLp.inner_apply, Fin.sum_univ_two,
    Real.inner_apply, PiLp.sub_apply, evalPlane_coord, eval_mul, eval_add, eval_sub, eval_C,
    div_eq_mul_inv]

private def projectionCase (q : ℝ) : Fin 3 :=
  if q ≤ 0 then 0 else if 1 ≤ q then 1 else 2

private def projectionCoordinates (f : Coordinates) (a b : Plane) (k : Fin 3) : Coordinates :=
  if k = 0 then fun i => C (a i)
  else if k = 1 then fun i => C (b i)
  else fun i => C (a i) + projectionPoly f a b * C ((b - a) i)

private theorem eval_projectionCoordinates (f : Coordinates) (a b : Plane) (t : ℝ) :
    evalPlane (projectionCoordinates f a b (projectionCase ((projectionPoly f a b).eval t))) t =
      closestOnEdge (evalPlane f t) a b := by
  rw [eval_projectionPoly]
  let q := edgeProjectionParam (evalPlane f t) a b
  change evalPlane (projectionCoordinates f a b (projectionCase q)) t =
    AffineMap.lineMap a b (max 0 (min 1 q))
  by_cases h₀ : q ≤ 0
  · rw [projectionCase, if_pos h₀, projectionCoordinates, if_pos rfl,
      min_eq_right (h₀.trans zero_le_one), max_eq_left h₀, AffineMap.lineMap_apply_zero]
    ext i
    simp
  · by_cases h₁ : 1 ≤ q
    · rw [projectionCase, if_neg h₀, if_pos h₁, projectionCoordinates, if_neg (by decide : (1 : Fin 3) ≠ 0),
        if_pos rfl, min_eq_left h₁, max_eq_right zero_le_one, AffineMap.lineMap_apply_one]
      ext i
      simp
    · rw [projectionCase, if_neg h₀, if_neg h₁, projectionCoordinates,
        if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 1),
        min_eq_right (le_of_not_ge h₁), max_eq_right (le_of_not_ge h₀), AffineMap.lineMap_apply_module']
      ext i
      simp [PiLp.add_apply, PiLp.smul_apply, eval_projectionPoly, q, add_comm]

private def distSqPoly (f g : Coordinates) : Polynomial ℝ :=
  (f 0 - g 0) ^ 2 + (f 1 - g 1) ^ 2

private theorem eval_distSqPoly (f g : Coordinates) (t : ℝ) :
    (distSqPoly f g).eval t = dist (evalPlane f t) (evalPlane g t) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [distSqPoly, PiLp.sub_apply]

private abbrev ProjectionCode (m : ℕ) := Fin m × Fin 3

private abbrev TestCode (m : ℕ) :=
  (Fin m × Bool) ⊕ (ProjectionCode m ⊕
    ((ProjectionCode m × ProjectionCode m) ⊕ (ProjectionCode m × ProjectionCode m × Fin 2)))

private def edgeParameter {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates) (i : Fin m) :
    Polynomial ℝ :=
  projectionPoly f (v i.castSucc) (v i.succ)

private def featureCoords {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates)
    (k : ProjectionCode m) : Coordinates :=
  projectionCoordinates f (v k.1.castSucc) (v k.1.succ) k.2

private def featureDist {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates)
    (k : ProjectionCode m) : Polynomial ℝ := distSqPoly f (featureCoords v f k)

private def testPoly {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates) :
    TestCode m → Polynomial ℝ
  | .inl (i, b) => if b then 1 - edgeParameter v f i else edgeParameter v f i
  | .inr (.inl k) => featureDist v f k
  | .inr (.inr (.inl (k, l))) => featureDist v f k - featureDist v f l
  | .inr (.inr (.inr (k, l, j))) => featureCoords v f k j - featureCoords v f l j

private def edgeTests {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates) :
    Finset (Polynomial ℝ) := by
  classical
  exact Finset.univ.image (testPoly v f)

private theorem mem_edgeTests {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates)
    (k : TestCode m) : testPoly v f k ∈ edgeTests v f := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_univ k)

private theorem activeProjection_stable {m : ℕ} (v : Fin (m + 1) → Plane) (f : Coordinates)
    {cuts left : Finset ℝ} {s t : ℝ} (hcuts : polynomialCuts (edgeTests v f) ⊆ cuts)
    (hs : s ∈ signInterval cuts left) (ht : t ∈ signInterval cuts left) (i : Fin m) :
    projectionCase ((edgeParameter v f i).eval s) = projectionCase ((edgeParameter v f i).eval t) := by
  have h₀ := (polynomial_sign_eq_on_interval_of_subset hcuts (mem_edgeTests v f (.inl (i, false))) hs ht).2
  have h₁ := (polynomial_sign_eq_on_interval_of_subset hcuts (mem_edgeTests v f (.inl (i, true))) hs ht).2
  simp only [testPoly, Bool.false_eq_true, ↓reduceIte] at h₀
  simp only [testPoly, ↓reduceIte, eval_sub, eval_one, sub_nonpos] at h₁
  simp only [projectionCase, h₀, h₁]

private theorem dist_zero_iff_mem_segment {x a b : Plane} :
    dist x (closestOnEdge x a b) = 0 ↔ x ∈ segment ℝ a b := by
  constructor
  · intro h
    rw [dist_eq_zero.mp h]
    exact closestOnEdge_mem _ _ _
  · intro hx
    have h := dist_closestOnEdge_le (x := x) hx
    rw [dist_self] at h
    exact h.antisymm dist_nonneg

private theorem projection_comparisons_on_cell {m : ℕ} (v : Fin (m+1) → Plane)
    (f : Coordinates) {cuts left : Finset ℝ} (hcuts : polynomialCuts (edgeTests v f) ⊆ cuts)
    {s t : ℝ} (hs : s ∈ signInterval cuts left) (ht : t ∈ signInterval cuts left) :
    let p (u : ℝ) (i : Fin m) := closestOnEdge (evalPlane f u) (v i.castSucc) (v i.succ)
    let d (u : ℝ) (i : Fin m) := dist (evalPlane f u) (p u i)
    (∀ i, d s i = 0 ↔ d t i = 0) ∧
      (∀ i j, d s i ≤ d s j ↔ d t i ≤ d t j) ∧
      (∀ i j, d s i = d s j ↔ d t i = d t j) ∧
      (∀ i j, p s i = p s j ↔ p t i = p t j) := by
  let I := signInterval cuts left
  let p (t : ℝ) (i : Fin m) :=
    closestOnEdge (evalPlane f t) (v i.castSucc) (v i.succ)
  let d (t : ℝ) (i : Fin m) := dist (evalPlane f t) (p t i)
  have tests {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (k : TestCode m) :=
    polynomial_sign_eq_on_interval_of_subset hcuts (mem_edgeTests v f k) hs ht
  let k (i : Fin m) : ProjectionCode m := (i, projectionCase ((edgeParameter v f i).eval s))
  have hql (i : Fin m) : evalPlane (featureCoords v f (k i)) s = p s i :=
    eval_projectionCoordinates f (v i.castSucc) (v i.succ) s
  have hqr (i : Fin m) : evalPlane (featureCoords v f (k i)) t = p t i := by
    have hh := activeProjection_stable v f hcuts hs ht i
    change evalPlane (projectionCoordinates f (v i.castSucc) (v i.succ)
      (projectionCase ((edgeParameter v f i).eval s))) t = p t i
    rw [hh]
    exact eval_projectionCoordinates f (v i.castSucc) (v i.succ) t
  have hdl (i : Fin m) : (featureDist v f (k i)).eval s = d s i ^ 2 := by
    rw [featureDist, eval_distSqPoly, hql]
  have hdr (i : Fin m) : (featureDist v f (k i)).eval t = d t i ^ 2 := by
    rw [featureDist, eval_distSqPoly, hqr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hh := (tests hs ht (.inr (.inl (k i)))).1
    change (featureDist v f (k i)).eval s = 0 ↔ (featureDist v f (k i)).eval t = 0 at hh
    rw [hdl, hdr] at hh
    change d s i = 0 ↔ d t i = 0
    simpa using hh
  · intro i j
    have hh := (tests hs ht (.inr (.inr (.inl (k i, k j))))).2
    change ((featureDist v f (k i) - featureDist v f (k j)).eval s ≤ 0) ↔
      ((featureDist v f (k i) - featureDist v f (k j)).eval t ≤ 0) at hh
    rw [eval_sub, eval_sub, hdl, hdl, hdr, hdr, sub_nonpos, sub_nonpos,
      sq_le_sq₀ dist_nonneg dist_nonneg, sq_le_sq₀ dist_nonneg dist_nonneg] at hh
    exact hh
  · intro i j
    have hh := (tests hs ht (.inr (.inr (.inl (k i, k j))))).1
    change ((featureDist v f (k i) - featureDist v f (k j)).eval s = 0) ↔
      ((featureDist v f (k i) - featureDist v f (k j)).eval t = 0) at hh
    rw [eval_sub, eval_sub, hdl, hdl, hdr, hdr, sub_eq_zero, sub_eq_zero,
      sq_eq_sq₀ dist_nonneg dist_nonneg, sq_eq_sq₀ dist_nonneg dist_nonneg] at hh
    exact hh
  · intro i j
    have hcoords (u : Fin 2) : (p s i) u = (p s j) u ↔ (p t i) u = (p t j) u := by
      have hh := (tests hs ht (.inr (.inr (.inr (k i, k j, u))))).1
      change ((featureCoords v f (k i) u - featureCoords v f (k j) u).eval s = 0) ↔
        ((featureCoords v f (k i) u - featureCoords v f (k j) u).eval t = 0) at hh
      rw [eval_sub, eval_sub, sub_eq_zero, sub_eq_zero] at hh
      simpa only [← evalPlane_coord, hql, hqr] using hh
    exact ⟨fun he => PiLp.ext fun u => (hcoords u).mp (congrArg (fun z : Plane => z u) he),
      fun he => PiLp.ext fun u => (hcoords u).mpr (congrArg (fun z : Plane => z u) he)⟩

private theorem medialAxis_const_on_signInterval {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    (f : Coordinates) (cuts left : Finset ℝ) (hcuts : polynomialCuts (edgeTests v f) ⊆ cuts) :
    ∀ s ∈ signInterval cuts left,
      ∀ t ∈ signInterval cuts left,
        evalPlane f s ∈ medialAxis P ↔ evalPlane f t ∈ medialAxis P := by
  let I := signInterval cuts left
  let p (t : ℝ) (i : Fin m) :=
    closestOnEdge (evalPlane f t) (v i.castSucc) (v i.succ)
  let d (t : ℝ) (i : Fin m) := dist (evalPlane f t) (p t i)
  have compare {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) := projection_comparisons_on_cell v f hcuts hs ht
  have boundary {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
      evalPlane f s ∈ frontier P ↔ evalPlane f t ∈ frontier P := by
    rw [hF]
    simp only [mem_iUnion, ← dist_zero_iff_mem_segment]
    exact exists_congr (compare hs ht).1
  have stays {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hsp : evalPlane f s ∈ P) :
      evalPlane f t ∈ P := by
    let S := evalPlane f '' I
    have hS : IsPreconnected S := (convex_signInterval _ _).isPreconnected.image _
      (continuous_evalPlane f).continuousOn
    have hsub : S ⊆ P := by
      apply hS.subset_of_closure_inter_subset ho ⟨evalPlane f s, mem_image_of_mem _ hs, hsp⟩
      rintro x ⟨hx, u, hu, rfl⟩
      by_contra hn
      have hb : evalPlane f u ∈ frontier P := ho.frontier_eq.symm ▸ ⟨hx, hn⟩
      exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) ((boundary hs hu).mpr hb) hsp
    exact hsub (mem_image_of_mem _ ht)
  have transfer {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
      (hm : evalPlane f s ∈ medialAxis P) : evalPlane f t ∈ medialAxis P := by
    have hp := stays hs ht hm.1
    have hsP : evalPlane f s ∈ P := hm.1
    obtain ⟨i, j, hne, heq, hmin⟩ :=
      (medialAxis_iff_minimal_edge_projections ho hproper hF hsP).mp hm
    obtain ⟨_, hle, hdd, hpp⟩ := compare hs ht
    exact (medialAxis_iff_minimal_edge_projections ho hproper hF hp).mpr
      ⟨i, j, fun he => hne ((hpp i j).mpr he), (hdd i j).mp heq,
        fun k => (hle i k).mp (hmin k)⟩
  exact fun s hs t ht => ⟨transfer hs ht, transfer ht hs⟩

/-- Exactly the projections attaining the smallest edge distance are contacts. -/
private theorem contact_iff_minimal_projection {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m+1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ P) (i : Fin m) :
    let p (j : Fin m) := closestOnEdge x (v j.castSucc) (v j.succ)
    p i ∈ medialContacts P x ↔ ∀ j, dist x (p i) ≤ dist x (p j) := by
  intro p
  have hfront (j : Fin m) : p j ∈ frontier P := hF.symm ▸
    mem_iUnion.mpr ⟨j, closestOnEdge_mem _ _ _⟩
  have hr := clearance_eq_infDist_frontier ho hproper hx
  have hb (j : Fin m) : clearance P x ≤ dist x (p j) := hr.trans_le (infDist_le_dist_of_mem (hfront j))
  constructor
  · intro h j
    exact ((dist_comm _ _).trans (mem_sphere.mp h.2)).trans_le (hb j)
  · intro h
    have hmin : dist x (p i) ≤ clearance P x := by
      rw [hr, le_infDist ⟨p i, hfront i⟩]
      intro y hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hF ▸ hy)
      exact (h j).trans (dist_closestOnEdge_le hj)
    exact ⟨hfront i, mem_sphere.mpr ((dist_comm _ _).trans (hmin.antisymm (hb i)))⟩

/-- A finite subdivision of any quadratic medial edge freezes both the
active polygon edges and all coincidences of their contact labels. -/
theorem HasQuadraticParam.exists_contact_partition {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m+1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {g : ℝ → Plane} (hg : HasQuadraticParam g) :
    let p (u : ℝ) (i : Fin m) := closestOnEdge (g u) (v i.castSucc) (v i.succ)
    ∃ cuts : Finset ℝ, ∀ left : Finset ℝ, ∀ s ∈ signInterval cuts left,
      ∀ t ∈ signInterval cuts left, g s ∈ P → g t ∈ P →
        (∀ i, p s i ∈ medialContacts P (g s) ↔ p t i ∈ medialContacts P (g t)) ∧
        (∀ i j, p s i = p s j ↔ p t i = p t j) := by
  obtain ⟨c, u, w, hw⟩ := hg
  let f : Coordinates := fun i => C (c i) + X * C (u i) + X^2 * C (w i)
  have he : g = evalPlane f := by
    funext t
    ext i
    rw [hw, evalPlane_coord]
    simp [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  subst g
  intro p
  refine ⟨polynomialCuts (edgeTests v f), fun left s hs t ht hsp htp => ?_⟩
  obtain ⟨_, hd, _, hp⟩ := projection_comparisons_on_cell v f (Subset.rfl) hs ht
  refine ⟨fun i => ?_, hp⟩
  apply (contact_iff_minimal_projection ho hproper hF hsp i).trans
  apply Iff.trans _ (contact_iff_minimal_projection ho hproper hF htp i).symm
  exact forall_congr' (hd i)

/-- Along each bisector, the medial axis is a finite union of open
parameter intervals and cut points. Any prescribed finite set of
parameters can be included among the cuts. -/
theorem exists_medialAxis_bisector_partition_refining {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ)) (k : BisectorCode m)
    (extra : Finset ℝ) :
    ∃ (cuts points : Finset ℝ) (cells : Finset (Finset ℝ)),
      extra ⊆ cuts ∧ points ⊆ cuts ∧ cells ⊆ cuts.powerset ∧
      (bisectorParam v k) ⁻¹' medialAxis P =
        (points : Set ℝ) ∪ ⋃ left ∈ cells, signInterval cuts left := by
  classical
  obtain ⟨f, hf⟩ := bisectorParam_has_polynomial_coordinates v k
  have heq : bisectorParam v k = evalPlane f := by
    funext t
    ext i
    exact hf t i
  rw [heq]
  let cuts := polynomialCuts (edgeTests v f) ∪ extra
  obtain ⟨points, cells, hp, hc, he⟩ := exists_signInterval_partition cuts
    (S := evalPlane f ⁻¹' medialAxis P) (fun left _ =>
      medialAxis_const_on_signInterval ho hproper hF f cuts left Finset.subset_union_left)
  exact ⟨cuts, points, cells, Finset.subset_union_right, hp, hc, he⟩

theorem exists_medialAxis_bisector_partition {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ)) (k : BisectorCode m) :
    ∃ (cuts points : Finset ℝ) (cells : Finset (Finset ℝ)),
      points ⊆ cuts ∧ cells ⊆ cuts.powerset ∧
      (bisectorParam v k) ⁻¹' medialAxis P =
        (points : Set ℝ) ∪ ⋃ left ∈ cells, signInterval cuts left := by
  obtain ⟨cuts, points, cells, _, hpoints, hcells, heq⟩ :=
    exists_medialAxis_bisector_partition_refining ho hproper hF k ∅
  exact ⟨cuts, points, cells, hpoints, hcells, heq⟩

/-- The medial axis is exactly a finite union of parametrized open
interval pieces and images of finitely many parameter points. -/
theorem JordanPolygon.exists_medialAxis_interval_pieces {P : Set Plane} (hp : JordanPolygon P) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Plane),
      let K := {k : BisectorCode m // Function.Injective (bisectorParam v k)}
      ∃ (cuts points : K → Finset ℝ) (cells : K → Finset (Finset ℝ)),
        (∀ i, points i ⊆ cuts i ∧ cells i ⊆ (cuts i).powerset) ∧
        medialAxis P = ⋃ i : K, (bisectorParam v i.val) ''
          ((points i : Set ℝ) ∪ ⋃ left ∈ cells i, signInterval (cuts i) left) := by
  classical
  obtain ⟨m, v, hF, hcover⟩ := hp.exists_medialAxis_bisector_cover
  have hproper : P ≠ univ := fun h => hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
  let K := {k : BisectorCode m // Function.Injective (bisectorParam v k)}
  have H (i : K) := exists_medialAxis_bisector_partition hp.1 hproper hF i.val
  choose cuts points cells hpoints hcells heq using H
  refine ⟨m, v, cuts, points, cells, fun i => ⟨hpoints i, hcells i⟩, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk, t, ht⟩ := hcover x hx
    let i : K := ⟨k, hk⟩
    have ht' : t ∈ (bisectorParam v i.val) ⁻¹' medialAxis P := by
      change bisectorParam v k t ∈ medialAxis P
      rwa [ht]
    exact mem_iUnion.mpr ⟨i, t, heq i ▸ ht', ht⟩
  · intro hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    change t ∈ (bisectorParam v i.val) ⁻¹' medialAxis P
    rwa [heq i]

/-- Injective candidates have bounded parameter sets over a bounded
region, because the inverse parameter is affine. -/
theorem isBounded_preimage_bisectorParam {P : Set Plane} (hb : Bornology.IsBounded P)
    {m : ℕ} {v : Fin (m + 1) → Plane} {k : BisectorCode m}
    (hinj : Function.Injective (bisectorParam v k)) :
    Bornology.IsBounded (bisectorParam v k ⁻¹' P) := by
  obtain ⟨u, c, h⟩ := bisectorParam_has_affine_inverse hinj
  let f := fun z : Plane => ⟪u, z⟫_ℝ + c
  have hc : Continuous f := by unfold f; fun_prop
  have hB : Bornology.IsBounded (f '' closure P) := (hb.isCompact_closure.image hc).isBounded
  apply hB.subset
  intro t ht
  exact ⟨bisectorParam v k t, subset_closure ht, h t⟩

/-- The interval pieces of a bounded polygon all have bounded parameter
ranges on their injective bisectors. -/
theorem isBounded_medialAxis_signInterval {P : Set Plane} (hb : Bornology.IsBounded P)
    {m : ℕ} {v : Fin (m + 1) → Plane} {k : BisectorCode m}
    (hinj : Function.Injective (bisectorParam v k)) {cuts left : Finset ℝ}
    (hsub : signInterval cuts left ⊆ bisectorParam v k ⁻¹' medialAxis P) :
    Bornology.IsBounded (signInterval cuts left) :=
  (isBounded_preimage_bisectorParam hb hinj).subset (fun _ ht => (hsub ht).1)

private def affineReadbackPoly (f : Coordinates) (u : Plane) (c : ℝ) : Polynomial ℝ :=
  C (u 0) * f 0 + C (u 1) * f 1 + C c

private theorem eval_affineReadbackPoly (f : Coordinates) (u : Plane) (c t : ℝ) :
    (affineReadbackPoly f u c).eval t = ⟪u, evalPlane f t⟫_ℝ + c := by
  simp only [affineReadbackPoly, eval_add, eval_mul, eval_C, PiLp.inner_apply, Fin.sum_univ_two,
    Real.inner_apply, evalPlane_coord]

private theorem polynomial_surjective_of_leftInverse {p q : Polynomial ℝ}
    (h : ∀ t, q.eval (p.eval t) = t) : Function.Surjective p.eval := by
  have hc : q.comp p = X := by
    apply Polynomial.eq_of_infinite_eval_eq
    have he : {t : ℝ | (q.comp p).eval t = X.eval t} = univ := by
      ext t
      simp [h]
    rw [he]
    exact Set.infinite_univ
  have hdeg : p.natDegree ≤ 1 := by
    have hd : q.natDegree * p.natDegree = 1 := by
      rw [← Polynomial.natDegree_comp, hc, Polynomial.natDegree_X]
    exact Nat.le_of_dvd Nat.zero_lt_one ⟨q.natDegree, by simpa [mul_comm] using hd.symm⟩
  obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
  have hne : a ≠ 0 := by
    intro ha
    have h₀ := h 0
    have h₁ := h 1
    simp [ha] at h₀ h₁
    linarith
  intro y
  refine ⟨(y - b) / a, ?_⟩
  simp only [eval_add, eval_mul, eval_C, eval_X]
  field_simp [hne]
  ring

/-- Distinct nondegenerate bisector traces meet in only finitely many
points. If both coordinate residuals vanish identically, the traces
coincide: the polynomial change of parameter has a polynomial left
inverse and is therefore affine and surjective. -/
theorem bisectorParam_range_eq_or_finite_inter {m : ℕ} {v : Fin (m + 1) → Plane}
    {k l : BisectorCode m} (hk : Function.Injective (bisectorParam v k))
    (hl : Function.Injective (bisectorParam v l)) :
    range (bisectorParam v k) = range (bisectorParam v l) ∨
      (range (bisectorParam v k) ∩ range (bisectorParam v l)).Finite := by
  let g := bisectorParam v k
  let h := bisectorParam v l
  obtain ⟨f, hf⟩ := bisectorParam_has_polynomial_coordinates v k
  obtain ⟨e, he⟩ := bisectorParam_has_polynomial_coordinates v l
  obtain ⟨ug, cg, hginv⟩ := bisectorParam_has_affine_inverse hk
  obtain ⟨uh, ch, hhinv⟩ := bisectorParam_has_affine_inverse hl
  have hg : g = evalPlane f := by funext t; ext i; exact hf t i
  have hh : h = evalPlane e := by funext t; ext i; exact he t i
  let p := affineReadbackPoly f uh ch
  let q := affineReadbackPoly e ug cg
  have hp (t : ℝ) : p.eval t = ⟪uh, g t⟫_ℝ + ch := by
    change (affineReadbackPoly f uh ch).eval t = _
    rw [eval_affineReadbackPoly, hg]
  have hq (t : ℝ) : q.eval t = ⟪ug, h t⟫_ℝ + cg := by
    change (affineReadbackPoly e ug cg).eval t = _
    rw [eval_affineReadbackPoly, hh]
  let r (i : Fin 2) := (e i).comp p - f i
  have hr (i : Fin 2) (t : ℝ) : (r i).eval t = h (p.eval t) i - g t i := by
    change ((e i).comp p - f i).eval t = _
    rw [eval_sub, eval_comp, hg, hh, evalPlane_coord, evalPlane_coord]
  by_cases hz : ∀ i, r i = 0
  · left
    have hmatch (t : ℝ) : h (p.eval t) = g t := by
      ext i
      apply sub_eq_zero.mp
      rw [← hr i t, hz i, eval_zero]
    have hsur : Function.Surjective p.eval := polynomial_surjective_of_leftInverse
      (q := q) (fun t => by rw [hq, hmatch]; exact hginv t)
    change range g = range h
    apply subset_antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨p.eval t, hmatch t⟩
    · rintro _ ⟨s, rfl⟩
      obtain ⟨t, rfl⟩ := hsur s
      exact ⟨t, (hmatch t).symm⟩
  · right
    classical
    push Not at hz
    obtain ⟨i, hi⟩ := hz
    apply (((r i).roots.toFinset.finite_toSet).image g).subset
    rintro z ⟨⟨t, ht⟩, ⟨s, hs⟩⟩
    change g t = z at ht
    change h s = z at hs
    have hps : p.eval t = s := by rw [hp, ht, ← hs]; exact hhinv s
    refine ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hi).mpr ?_), ht⟩
    change (r i).eval t = 0
    rw [hr, hps, ht, hs, sub_self]

/-- Repeated bisector traces can be identified, and all their mutual
intersection parameters can be made cut points. Distinct open pieces
then have disjoint images. -/
theorem JordanPolygon.exists_medialAxis_disjoint_interval_pieces_refining_with_quadratic {P : Set Plane}
    (hp : JordanPolygon P) (selected : Finset Plane) :
    ∃ (I : Type) (f : I → ℝ → Plane) (cuts points : I → Finset ℝ)
      (cells : I → Finset (Finset ℝ)), Finite I ∧
      (∀ i, Function.Injective (f i) ∧ Continuous (f i) ∧
        points i ⊆ cuts i ∧ cells i ⊆ (cuts i).powerset) ∧
      (∀ i, ∀ c ∈ cells i, Bornology.IsBounded (signInterval (cuts i) c)) ∧
      (∀ i j, i ≠ j → ∀ c ∈ cells i, Disjoint (f i '' signInterval (cuts i) c) (range (f j))) ∧
      (medialAxis P = ⋃ i : I, f i '' ((points i : Set ℝ) ∪ ⋃ c ∈ cells i, signInterval (cuts i) c)) ∧
      (∀ i t, f i t ∈ selected → t ∈ cuts i) ∧
      ∀ i, HasQuadraticParam (f i) := by
  classical
  obtain ⟨m, v, hF, hcover⟩ := hp.exists_medialAxis_bisector_cover
  have hproper : P ≠ univ := fun h => hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
  let K := {k : BisectorCode m // Function.Injective (bisectorParam v k)}
  let trace (k : K) := range (bisectorParam v k.val)
  let traces := range trace
  let I := traces
  have hfinite : traces.Finite := finite_range trace
  have : Finite I := hfinite.to_subtype
  let index (i : I) : K := i.property.choose
  let f (i : I) := bisectorParam v (index i).val
  have htrace (i : I) : range (f i) = i.val := i.property.choose_spec
  have hinj (i : I) : Function.Injective (f i) := (index i).property
  have hcont (i : I) : Continuous (f i) := by
    obtain ⟨c, hc⟩ := bisectorParam_has_polynomial_coordinates v (index i).val
    have he : f i = evalPlane c := by
      funext t
      ext j
      exact hc t j
    exact he.symm ▸ continuous_evalPlane c
  let crossing (i : I) : Set ℝ := ⋃ j : {j : I // j ≠ i}, (f i) ⁻¹' (range (f i) ∩ range (f j.val))
  have hcross (i : I) : (crossing i).Finite := by
    apply finite_iUnion
    intro j
    have hf := bisectorParam_range_eq_or_finite_inter (hinj i) (hinj j.val)
    have hd : range (f i) ≠ range (f j.val) := by
      rw [htrace, htrace]
      exact fun h => j.property (Subtype.ext h.symm)
    exact (hf.resolve_left hd).preimage (hinj i).injOn
  have hselected (i : I) : ((f i) ⁻¹' (selected : Set Plane)).Finite :=
    selected.finite_toSet.preimage (hinj i).injOn
  let extra (i : I) := (hcross i).toFinset ∪ (hselected i).toFinset
  have part (i : I) := exists_medialAxis_bisector_partition_refining hp.1 hproper hF (index i).val (extra i)
  choose cuts points cells hextra hpoints hcells heq using part
  refine ⟨I, f, cuts, points, cells, inferInstance,
    fun i => ⟨hinj i, hcont i, hpoints i, hcells i⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i c hc
    apply isBounded_medialAxis_signInterval hp.2.1 (hinj i)
    rw [heq i]
    exact fun t ht => Or.inr (mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, ht⟩⟩)
  · intro i j hij c _
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ hj
    have he : t ∈ extra i := Finset.mem_union.mpr (Or.inl ((hcross i).mem_toFinset.mpr
      (mem_iUnion.mpr ⟨⟨j, hij.symm⟩, ⟨mem_range_self t, hj⟩⟩)))
    exact notMem_cuts_of_mem_signInterval ht (hextra i he)
  · ext x
    constructor
    · intro hx
      obtain ⟨k, hk, hx'⟩ := hcover x hx
      let i : I := ⟨range (bisectorParam v k), ⟨⟨k, hk⟩, rfl⟩⟩
      have hrange : x ∈ range (f i) := (htrace i).symm ▸ hx'
      obtain ⟨t, ht⟩ := hrange
      have hpre : t ∈ (f i) ⁻¹' medialAxis P := by
        change f i t ∈ medialAxis P
        rwa [ht]
      exact mem_iUnion.mpr ⟨i, t, heq i ▸ hpre, ht⟩
    · intro hx
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
      change t ∈ (f i) ⁻¹' medialAxis P
      rwa [heq i]
  · intro i t ht
    exact hextra i (Finset.mem_union.mpr (Or.inr ((hselected i).mem_toFinset.mpr ht)))
  · intro i
    exact bisectorParam_hasQuadraticParam v (index i).val

theorem JordanPolygon.exists_medialAxis_disjoint_interval_pieces_refining {P : Set Plane}
    (hp : JordanPolygon P) (selected : Finset Plane) :
    ∃ (I : Type) (f : I → ℝ → Plane) (cuts points : I → Finset ℝ)
      (cells : I → Finset (Finset ℝ)), Finite I ∧
      (∀ i, Function.Injective (f i) ∧ Continuous (f i) ∧
        points i ⊆ cuts i ∧ cells i ⊆ (cuts i).powerset) ∧
      (∀ i, ∀ c ∈ cells i, Bornology.IsBounded (signInterval (cuts i) c)) ∧
      (∀ i j, i ≠ j → ∀ c ∈ cells i, Disjoint (f i '' signInterval (cuts i) c) (range (f j))) ∧
      (medialAxis P = ⋃ i : I, f i '' ((points i : Set ℝ) ∪ ⋃ c ∈ cells i, signInterval (cuts i) c)) ∧
      ∀ i t, f i t ∈ selected → t ∈ cuts i := by
  obtain ⟨I, f, cuts, points, cells, hfin, hf, hb, hd, he, hs, _⟩ :=
    hp.exists_medialAxis_disjoint_interval_pieces_refining_with_quadratic selected
  exact ⟨I, f, cuts, points, cells, hfin, hf, hb, hd, he, hs⟩

end

end Mo510489

