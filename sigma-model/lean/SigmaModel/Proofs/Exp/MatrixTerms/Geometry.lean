module

public import SigmaModel.Statements.Exp.Terms
import SigmaModel.Proofs.Exp.LocalTerms.Geometry
public import SigmaModel.Proofs.Obs.Loads.Cover
import SigmaModel.Proofs.Exp.PolynomialTerms.Load

/-!
# Geometry of ordinary matrix walks (L1610–L1614, L1621–L1634)

Each successive pair of centres lies in the same buffered support. The connected
union has a load proportional to the number of links.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open Classical ObsLoads ExpLocalTerms

variable {G : Type} [AddCommGroup G] (T : Periods G)

/-- A buffered collection of the vertices visited by a finite walk. -/
noncomputable def vertexBuffer {n : ℕ} (r : ℝ) (v : Fin (n + 1) → G) : Finset G :=
  Finset.univ.biUnion fun i => (planeBall (T.lift (v i)) r).image T.proj

/-- Neighbouring centres lie in intersecting balls, and each ball is connected. -/
theorem vertexBuffer_connected (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (v : Fin (n + 1) → G)
    (h : ∀ i : Fin n, (T.graphDist (v i.castSucc) (v i.succ) : ℝ) ≤ r) :
    T.Connected (vertexBuffer T r v) := by
  classical
  induction n with
  | zero =>
    simpa [vertexBuffer, Finset.univ_unique] using
      projected_ball_connected T (T.lift (v 0)) r
  | succ n ih =>
    let tail := fun i : Fin (n + 1) => v i.succ
    have ht := ih tail (fun i => h i.succ)
    have he : vertexBuffer T r v =
        (planeBall (T.lift (v 0)) r).image T.proj ∪ vertexBuffer T r tail := by
      ext x
      simp only [vertexBuffer, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_union, Fin.exists_fin_succ, tail]
    rw [he]
    apply LocRegionDifference.connected_union_of_common T
      (projected_ball_connected T (T.lift (v 0)) r) ht
      (v := v (0 : Fin (n + 1)).succ)
    · exact mem_ball_of_dist T (h 0)
    · apply Finset.mem_biUnion.mpr
      refine ⟨0, Finset.mem_univ _, Finset.mem_image.mpr ⟨T.lift (tail 0), ?_, ?_⟩⟩
      · exact centre_mem_ball _ hr
      · exact T.proj_lift _

/-- A finite sequence continued by its last vertex. -/
private def extendVertices {n : ℕ} (v : Fin (n + 1) → G) (j : ℕ) : G :=
  v ⟨min j n, by omega⟩

omit [AddCommGroup G] in
private theorem extendVertices_apply {n : ℕ} (v : Fin (n + 1) → G) (i : Fin (n + 1)) :
    extendVertices v i = v i := by
  unfold extendVertices
  congr 1
  exact Fin.ext (min_eq_left (by omega))

private theorem extendVertices_step {n d : ℕ} (v : Fin (n + 1) → G)
    (h : ∀ i : Fin n, T.graphDist (v i.castSucc) (v i.succ) ≤ d) :
    ∀ j, T.graphDist (extendVertices v j) (extendVertices v (j + 1)) ≤ d := by
  intro j
  by_cases hj : j < n
  · have h₁ : extendVertices v j = v (⟨j, hj⟩ : Fin n).castSucc := by
      exact extendVertices_apply v (⟨j, hj⟩ : Fin n).castSucc
    have h₂ : extendVertices v (j + 1) = v (⟨j, hj⟩ : Fin n).succ := by
      exact extendVertices_apply v (⟨j, hj⟩ : Fin n).succ
    rw [h₁, h₂]
    exact h _
  · have he : extendVertices v j = extendVertices v (j + 1) := by
      unfold extendVertices
      congr 1
      apply Fin.ext
      simp [min_eq_right (by omega : n ≤ j), min_eq_right (by omega : n ≤ j + 1)]
    rw [he, graphDist_self]
    exact Nat.zero_le _

/-- Load and possible origins of a buffered walk, using the support's own minimal load. -/
theorem vertexBuffer_load (n M K : ℕ) (r : ℝ) (v : Fin (n + 1) → G) (hM : 0 < M)
    (hr : 2 * r ≤ K * M)
    (h : ∀ i : Fin n, T.graphDist (v i.castSucc) (v i.succ) ≤ K * M) :
    T.load M (vertexBuffer T r v) ≤ (meshCost K + K + 1) * (n + 1) ∧
      ∀ y ∈ vertexBuffer T r v, T.graphDist (v 0) y ≤ K * M * (n + 1) := by
  let c := extendVertices v
  have hc := extendVertices_step T v h
  have hcov (y : G) (hy : y ∈ vertexBuffer T r v) :
      ∃ j ≤ n, T.graphDist (c j) y ≤ K * M := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hy
    refine ⟨i, by omega, ?_⟩
    change T.graphDist (extendVertices v i) y ≤ K * M
    rw [extendVertices_apply]
    exact_mod_cast (ball_dist T hi).trans hr
  refine ⟨load_le_of_centres T K M hM _ c n hc hcov, ?_⟩
  intro y hy
  obtain ⟨i, hi, hiy⟩ := hcov y hy
  have h₀ := graphDist_along T hc 0 i
  simp only [zero_add] at h₀
  have htri := (graphDist_triangle T (c 0) (c i) y).trans (Nat.add_le_add h₀ hiy)
  have hz : c 0 = v 0 := extendVertices_apply v 0
  rw [hz] at htri
  exact htri.trans (by
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)

section Blocks

variable {𝕜 G' : Type} [RCLike 𝕜] [AddCommGroup G'] {d : ℕ}
  (X : StepOn 𝕜 d G G')

/-- The visited blocks of a path in the fine lattice. -/
@[expose] noncomputable def visitedBlocks {k : ℕ} (v : Fin (k + 1) → G) : Finset G' :=
  Finset.univ.image fun i => X.T.blockOf X.g X.T' (v i)

theorem support_eq_buffer {k : ℕ} (v : Fin (k + 1) → G) (j : Fin 3) :
    X.supp (.term (.mat j) (X.T.blockOf X.g X.T' (v 0)) (visitedBlocks X v) 0) =
      vertexBuffer X.T' (20 * X.M / X.g.side + 3)
        (fun i => X.T.blockOf X.g X.T' (v i)) := by
  classical
  have h : X.T.blockOf X.g X.T' (v 0) ∈ visitedBlocks X v :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  simp only [StepOn.supp, StepLabel.IsMark, StepOn.place, Finset.insert_eq_of_mem h]
  unfold visitedBlocks wide vertexBuffer
  ext y
  simp

/-- Each finite-range link joins centres within the support-buffer radius. -/
theorem parent_step (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {x y : G}
    (hxy : X.T.dist x y ≤ X.range) :
    (X.T'.graphDist (X.T.blockOf X.g X.T' x) (X.T.blockOf X.g X.T' y) : ℝ) ≤
      20 * X.M / X.g.side + 3 := by
  obtain ⟨z, hz, hn⟩ := ObsTorus.exists_shortest X.T x y
  have hd : (X.T.graphDist x y : ℝ) ≤ 2 * X.T.dist x y :=
    (Nat.cast_le.mpr (graphDist_le X.T hz)).trans
      (by rw [← hn]; exact stepNorm_le_two z)
  have hs : 0 < (X.g.side : ℝ) := by exact_mod_cast hg.side_pos
  have hr : (X.range : ℝ) ≤ X.M := by
    exact_mod_cast Nat.div_le_self X.M (10 ^ 5)
  have hb := ExpPolynomialTerms.block_dist_le X.T hg hc x y
  have hl : 100 ≤ (X.M : ℝ) / X.g.side := by rwa [le_div_iff₀ hs]
  have hd' : (X.T.graphDist x y : ℝ) / X.g.side ≤ 2 * X.M / X.g.side :=
    div_le_div_of_nonneg_right (hd.trans (by linarith)) hs.le
  rw [mul_div_assoc] at hd' ⊢
  linarith

/-- Connected support, linear load, and a bound for the origin of a walk meeting a site. -/
theorem support_geometry (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hM' : 0 < X.M')
    (hMM' : (X.M : ℝ) ≤ 2 * X.M') {k : ℕ} (v : Fin (k + 1) → G) (j : Fin 3)
    (hv : ∀ i : Fin k, X.T.dist (v i.castSucc) (v i.succ) ≤ X.range) :
    let o := X.T.blockOf X.g X.T' (v 0)
    let P := visitedBlocks X v
    let S := X.supp (.term (.mat j) o P 0)
    X.T'.Connected S ∧
      X.T'.load X.M' S ≤ (meshCost 100 + 100 + 1) * (k + 1) ∧
      ∀ y ∈ S, X.T'.graphDist o y ≤ 100 * X.M' * (k + 1) := by
  dsimp only
  rw [support_eq_buffer]
  let r : ℝ := 20 * X.M / X.g.side + 3
  let z := fun i : Fin (k + 1) => X.T.blockOf X.g X.T' (v i)
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hlink (i : Fin k) : (X.T'.graphDist (z i.castSucc) (z i.succ) : ℝ) ≤ r :=
    parent_step X hg hc hM (hv i)
  have hdiv : (X.M : ℝ) / X.g.side ≤ X.M :=
    div_le_self (Nat.cast_nonneg _) hside
  have hM'₁ : (1 : ℝ) ≤ X.M' := by exact_mod_cast hM'
  have hr' : 2 * r ≤ (100 : ℝ) * X.M' := by
    dsimp [r]
    rw [mul_div_assoc]
    linarith
  refine ⟨vertexBuffer_connected X.T' k r hr z hlink, ?_⟩
  exact vertexBuffer_load X.T' k X.M' 100 r z hM' (by exact_mod_cast hr') (fun i => by
    exact_mod_cast (hlink i).trans (show r ≤ (100 : ℝ) * X.M' by linarith))

end Blocks

end SigmaModel.ExpMatrixTerms

