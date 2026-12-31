module

public import SigmaModel.Proofs.Exp.LargeStep.FoldSymmetry
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Reflected places and regions (Margins, L1378–L1405)
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.Margins

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem place_le (T : Periods G) (a b p : Lattice) (hp : T.proj p = 0) :
    T.placeDist a b ≤ euclNorm (a - b + 2 • p) / 2 := by
  unfold Periods.placeDist
  refine ciInf_le (f := fun z : {z : Lattice // T.proj z = 0} =>
    euclNorm (a - b + 2 • (z : Lattice)) / 2) ?_ ⟨p, hp⟩
  exact ⟨0, by rintro _ ⟨z, rfl⟩; exact div_nonneg (ObsTorus.euclNorm_nonneg _) (by norm_num)⟩

theorem place_reflect (T : Periods G) (c a b p q : Lattice)
    (hp : T.proj p = 0) (hq : T.proj q = 0) :
    T.placeDist (2 • c - a + 2 • p) (2 • c - b + 2 • q) = T.placeDist a b := by
  let : Nonempty {z : Lattice // T.proj z = 0} := ⟨⟨0,map_zero _⟩⟩
  apply le_antisymm
  · unfold Periods.placeDist
    apply le_ciInf
    intro z
    have h := place_le T (2 • c - a + 2 • p) (2 • c - b + 2 • q)
      (-z.1 - p + q) (by simp [z.2, hp, hq])
    rw [show (2 • c - a + 2 • p) - (2 • c - b + 2 • q) + 2 • (-z.1 - p + q) =
      -(a - b + 2 • z.1) by abel, ObsTorus.euclNorm_neg] at h
    exact h
  · unfold Periods.placeDist
    apply le_ciInf
    intro z
    have h := place_le T a b (-z.1 - p + q) (by simp [z.2, hp, hq])
    have he : a - b + 2 • (-z.1 - p + q) =
      -((2 • c - a + 2 • p) - (2 • c - b + 2 • q) + 2 • z.1) := by abel
    rwa [he, ObsTorus.euclNorm_neg] at h

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (X : StepOn 𝕜 n G G')

theorem mark_place_turn (hc : X.T.IsCoarse X.g X.T') (k : Mark G G') :
    ∃ p : Lattice, X.T.proj p = 0 ∧
      markPlace X.g (reflected X).T (reflected X).T' (markTurn X k) =
        2 • X.g.twiceCentre - markPlace X.g X.T X.T' k + 2 • p := by
  rcases k with e | Y | f
  · obtain ⟨p, hp, he⟩ := reflect_edge_lift X.T X.g.twiceCentre e
    refine ⟨p, hp, ?_⟩
    change edgePlace (liftEdge (reflected X).T (edgeTurn X e)) =
      2 • X.g.twiceCentre - edgePlace (liftEdge X.T e) + 2 • p
    rw [show liftEdge (reflected X).T (edgeTurn X e) =
      halfEdge (X.g.twiceCentre + p) unitStep (liftEdge X.T e) from he, edgePlace_half]
    abel
  · refine ⟨0, map_zero _, ?_⟩
    change X.g.blockPlace ((reflectPeriods X.T' 0).lift (-Y)) =
      2 • X.g.twiceCentre - X.g.blockPlace (X.T'.lift Y) + 2 • (0 : Lattice)
    rw [reflect_coarse_lift, blockPlace_half, nsmul_zero, add_zero]
  · obtain ⟨p, hp, he⟩ := reflect_edge_lift X.T' 0 f
    refine ⟨X.g.mat *ᵥ p, (hc _).mpr ⟨p, hp, rfl⟩, ?_⟩
    change X.g.coarsePlace (liftEdge (reflectPeriods X.T' 0) (coarseEdgeTurn X.T' f)) =
      2 • X.g.twiceCentre - X.g.coarsePlace (liftEdge X.T' f) + 2 • (X.g.mat *ᵥ p)
    rw [show liftEdge (reflectPeriods X.T' 0) (coarseEdgeTurn X.T' f) =
      halfEdge p unitStep (liftEdge X.T' f) by
        simpa only [map_zero, zero_add, coarseEdgeTurn] using he]
    funext i
    simp only [StepGrid.coarsePlace, edgePlace_half, Matrix.mulVec_sub, two_nsmul,
      Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply]
    ring

theorem site_place_turn (x : G) :
    (reflected X).T.sitePlace (siteTurn X x) = 2 • X.g.twiceCentre - X.T.sitePlace x := by
  unfold Periods.sitePlace
  change 2 • (reflectPeriods X.T X.g.twiceCentre).lift (halfSite (X.T.proj X.g.twiceCentre) x) =
    2 • X.g.twiceCentre - 2 • X.T.lift x
  rw [reflect_lift, nsmul_sub]

theorem row_place_turn (hc : X.T.IsCoarse X.g X.T') (r : RowOf G ⊕ G') :
    ∃ p : Lattice, X.T.proj p = 0 ∧
      rowPlace X.g (reflected X).T (reflected X).T' (Sum.map Prod.snd id (rowTurn X r)) =
        2 • X.g.twiceCentre - rowPlace X.g X.T X.T' (Sum.map Prod.snd id r) + 2 • p := by
  rcases r with ⟨i,e⟩ | Y
  · exact mark_place_turn X hc (.inl e)
  · exact mark_place_turn X hc (.inr (.inl Y))

theorem near_turn (hc : X.T.IsCoarse X.g X.T') (s : StepState n G G') (t : ℝ)
    (a p : Lattice) (hp : X.T.proj p = 0) :
    (reflected X).Near (turnState X s).m t (2 • X.g.twiceCentre - a + 2 • p) ↔
      X.Near s.m t a := by
  classical
  unfold StepOn.Near IsNear
  change (∃ k ∈ s.m.map (markTurn X).toEmbedding, X.T.placeDist _ _ ≤ t * X.M) ↔ _
  constructor
  · rintro ⟨k,hk,hd⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨q,hq,h⟩ := mark_place_turn X hc j
    change X.T.placeDist (2 • X.g.twiceCentre - a + 2 • p)
      (markPlace X.g (reflected X).T (reflected X).T' (markTurn X j)) ≤ t * X.M at hd
    rw [h, place_reflect X.T _ _ _ _ _ hp hq] at hd
    exact ⟨j,hj,hd⟩
  · rintro ⟨j,hj,hd⟩
    refine ⟨markTurn X j, Finset.mem_map.mpr ⟨j,hj,rfl⟩, ?_⟩
    obtain ⟨q,hq,h⟩ := mark_place_turn X hc j
    change X.T.placeDist (2 • X.g.twiceCentre - a + 2 • p)
      (markPlace X.g (reflected X).T (reflected X).T' (markTurn X j)) ≤ t * X.M
    rw [h, place_reflect X.T _ _ _ _ _ hp hq]
    exact hd

theorem mem_planeBall_norm (x c : Lattice) (R : ℝ) :
    x ∈ planeBall c R ↔ euclNorm (x - c) ≤ R := by
  classical
  rw [planeBall, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · intro i
    have hi := (ObsTorus.coord_abs_le (x - c) i).trans (h.trans (Nat.le_ceil R))
    change |((x i - c i : ℤ) : ℝ)| ≤ ↑⌈R⌉₊ at hi
    rw [Int.cast_sub] at hi
    change c i - (⌈R⌉₊ : ℤ) ≤ x i
    exact_mod_cast (show (c i : ℝ) - (⌈R⌉₊ : ℝ) ≤ x i by linarith [(abs_le.mp hi).1])
  · intro i
    have hi := (ObsTorus.coord_abs_le (x - c) i).trans (h.trans (Nat.le_ceil R))
    change |((x i - c i : ℤ) : ℝ)| ≤ ↑⌈R⌉₊ at hi
    rw [Int.cast_sub] at hi
    change x i ≤ c i + (⌈R⌉₊ : ℤ)
    exact_mod_cast (show (x i : ℝ) ≤ c i + (⌈R⌉₊ : ℝ) by linarith [(abs_le.mp hi).2])

theorem wide_turn (o Y : G') :
    -Y ∈ wide X.g (reflected X).T' X.M 1 {-o} ↔
      Y ∈ wide X.g X.T' X.M 1 {o} := by
  classical
  simp only [wide, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left,
    Finset.mem_image, mem_planeBall_norm]
  change (∃ z, euclNorm (z - (reflectPeriods X.T' 0).lift (-o)) ≤
    1 * X.M / X.g.side + 3 ∧ X.T'.proj z = -Y) ↔ _
  rw [reflect_coarse_lift]
  constructor <;> rintro ⟨z,hz,hp⟩ <;> refine ⟨-z, ?_, by simp [hp]⟩
  · rwa [show -z - X.T'.lift o = -(z - -X.T'.lift o) by abel, ObsTorus.euclNorm_neg]
  · rwa [show -z - -X.T'.lift o = -(z - X.T'.lift o) by abel, ObsTorus.euclNorm_neg]

theorem sites_turn (hg : X.g.IsLawful) (B : Finset G') (x : G) :
    siteTurn X x ∈ (reflected X).sites (B.map (Equiv.neg G').toEmbedding) ↔
      x ∈ X.sites B := by
  classical
  simp only [StepOn.sites, sitesOf, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨Y,hY,k,hk,hx⟩
    obtain ⟨Z,hZ,rfl⟩ := Finset.mem_map.mp hY
    refine ⟨Z,hZ,halfSite X.g.twiceCentre k,(half_block X hg k).2 hk, ?_⟩
    have h := reflect_siteOf X Z (halfSite X.g.twiceCentre k)
    have h' : halfSite X.g.twiceCentre (halfSite X.g.twiceCentre k) = k :=
      (halfSite X.g.twiceCentre).left_inv k
    rw [h'] at h
    exact (siteTurn X).injective (h.symm.trans hx)
  · rintro ⟨Y,hY,k,hk,rfl⟩
    exact ⟨-Y,Finset.mem_map.mpr ⟨Y,hY,rfl⟩,halfSite X.g.twiceCentre k,
      (half_block X hg k).2 hk,reflect_siteOf X Y k⟩

theorem free_turn (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (s : StepState n G G') (x : G) :
    siteTurn X x ∈ (reflected X).free (turnState X s).B (turnState X s).m ↔
      x ∈ X.free s.B s.m := by
  classical
  rw [StepOn.free, Finset.mem_filter, StepOn.free, Finset.mem_filter]
  change (siteTurn X x ∈ (reflected X).sites (s.B.map (Equiv.neg G').toEmbedding) ∧
    ¬ (reflected X).Near (turnState X s).m 3 ((reflected X).T.sitePlace (siteTurn X x))) ↔ _
  rw [sites_turn X hg, site_place_turn]
  have h := near_turn X hc s 3 (X.T.sitePlace x) 0 (map_zero _)
  simpa only [nsmul_zero, add_zero] using and_congr_right (fun _ => not_congr h)

theorem fixed_turn (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (s : StepState n G G') (x : G) :
    siteTurn X x ∈ (reflected X).fixed (turnState X s).B (turnState X s).m ↔
      x ∈ X.fixed s.B s.m := by
  classical
  rw [StepOn.fixed, Finset.mem_filter, StepOn.fixed, Finset.mem_filter]
  change (siteTurn X x ∈ (reflected X).sites (s.B.map (Equiv.neg G').toEmbedding) ∧
    (reflected X).Near (turnState X s).m 3 ((reflected X).T.sitePlace (siteTurn X x))) ↔ _
  rw [sites_turn X hg, site_place_turn]
  have h := near_turn X hc s 3 (X.T.sitePlace x) 0 (map_zero _)
  simpa only [nsmul_zero, add_zero] using and_congr_right (fun _ => h)

theorem edges_turn (hg : X.g.IsLawful) (B : Finset G') (e : EdgeOf G) :
    edgeTurn X e ∈ (reflected X).edges (B.map (Equiv.neg G').toEmbedding) ↔
      e ∈ X.edges B := by
  classical
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true, reflect_tip, reflect_base, sites_turn X hg]
  exact and_comm

theorem coarse_edges_turn (B : Finset G') (f : EdgeOf G') :
    coarseEdgeTurn X.T' f ∈ (reflected X).T'.bondsIn (B.map (Equiv.neg G').toEmbedding) ↔
      f ∈ X.T'.bondsIn B := by
  classical
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
    coarse_reflect_base, coarse_reflect_tip]
  simpa using (and_comm : X.T'.tip f ∈ B ∧ f.1 ∈ B ↔ f.1 ∈ B ∧ X.T'.tip f ∈ B)

theorem rows_turn (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (s : StepState n G G') (r : RowOf G ⊕ G') :
    rowTurn X r ∈ (reflected X).rows (turnState X s).B (turnState X s).m ↔
      r ∈ X.rows s.B s.m := by
  classical
  obtain ⟨p,hp,h⟩ := row_place_turn X hc r
  simp only [StepOn.rows, Finset.mem_filter]
  change (_ ∧ ¬ (reflected X).Near (turnState X s).m (5 / 2)
    (rowPlace X.g (reflected X).T (reflected X).T' (Sum.map Prod.snd id (rowTurn X r)))) ↔ _
  rw [h]
  have hn := near_turn X hc s (5/2)
    (rowPlace X.g X.T X.T' (Sum.map Prod.snd id r)) p hp
  rw [hn]
  rcases r with ⟨i,e⟩ | Y
  · simp [rowTurn, turnState, edges_turn X hg]
  · simp [rowTurn, turnState]

theorem isGood_turn (s : StepState n G G') (U : Finset G') (h : X.IsGood s U) :
    (reflected X).IsGood (turnState X s) (U.map (Equiv.neg G').toEmbedding) := by
  classical
  intro f hf hm
  let e := (coarseEdgeTurn X.T').symm f
  have he : coarseEdgeTurn X.T' e = f := (coarseEdgeTurn X.T').apply_symm_apply f
  rw [← he] at hf hm ⊢
  have hf' := (coarse_edges_turn X U e).1 hf
  have hm' : Sum.inr (Sum.inr e) ∉ s.m := by
    intro hm'
    apply hm
    exact Finset.mem_map.mpr ⟨Sum.inr (Sum.inr e),hm',rfl⟩
  change ‖(reflected X).T'.diff (fun Y => s.V (-Y)) (coarseEdgeTurn X.T' e)‖ < _
  rw [coarse_reflect_diff X, norm_neg]
  exact h e hf' hm'

/-- The equivalence between two finite subsets related by the given permutation. -/
noncomputable def finsetEquiv {A B : Type} {S : Finset A} {T : Finset B}
    (e : A ≃ B) (h : ∀ x, e x ∈ T ↔ x ∈ S) : S ≃ T :=
  { toFun x := ⟨e x, (h x).2 x.2⟩
    invFun x := ⟨e.symm x, (h _).1 (by simpa only [Equiv.apply_symm_apply] using x.2)⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x)
    right_inv x := Subtype.ext (e.apply_symm_apply x) }

end SigmaModel.Margins
