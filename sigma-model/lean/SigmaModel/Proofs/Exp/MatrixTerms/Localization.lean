module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Proofs.Exp.MatrixTerms.Products
public import SigmaModel.Proofs.Exp.MatrixTerms.Geometry
import SigmaModel.Proofs.Exp.CentreChords.AffineLocal

/-!
# Localization of matrix words on a step (L1604–L1614)

The regional covariance entries are kept fixed while the matrix indices are
restricted. The inclusion–exclusion coefficient therefore restricts the visited
blocks, with no change to the weight of an individual path.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open Classical
open scoped Matrix

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem freeIn_mem (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (R : Finset G') (x : G) :
    x ∈ X.freeIn s R ↔
      x ∈ X.free s.B s.m ∧ X.T.blockOf X.g X.T' x ∈ R := by
  rw [StepOn.freeIn, Finset.mem_inter, CentreChords.mem_sites_iff X hg hc]

/-- Restriction to a smaller set of blocks is precisely a subtype of the original free indices. -/
noncomputable def restrictionEquiv (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {P R : Finset G'} (h : R ⊆ P) :
    (X.freeIn s R : Type) ≃
      {x : X.freeIn s P // X.T.blockOf X.g X.T' x ∈ R} where
  toFun x :=
    ⟨⟨x, (freeIn_mem X s hg hc P x).mpr
      ⟨((freeIn_mem X s hg hc R x).mp x.property).1,
        h ((freeIn_mem X s hg hc R x).mp x.property).2⟩⟩,
      ((freeIn_mem X s hg hc R x).mp x.property).2⟩
  invFun x :=
    ⟨x.val, (freeIn_mem X s hg hc R x.val).mpr
      ⟨((freeIn_mem X s hg hc P x.val).mp x.val.property).1, x.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- The sum of a word on a restriction, with a weight at its endpoints. -/
noncomputable def wordAt (k : ℕ) (K : Fin k → Matrix G G ℝ) (a : G → G → ℝ)
    (R : Finset G') (x : X.freeIn s R) : ℝ :=
  ∑ y : X.freeIn s R, a x y * word k (fun i => (K i).submatrix Subtype.val Subtype.val) x y

theorem wordAt_sum (k : ℕ) (K : Fin k → Matrix G G ℝ) (a : G → G → ℝ)
    (o : G') (R : Finset G') :
    (∑ x : X.freeIn s R, if X.T.blockOf X.g X.T' x = o then wordAt X s k K a R x else 0) =
      ∑ v : Fin (k + 1) → X.freeIn s R, if X.T.blockOf X.g X.T' (v 0) = o then
        a (v 0) (v (Fin.last k)) * walkWeight K (fun i => v i) else 0 := by
  classical
  let b : X.freeIn s R → X.freeIn s R → ℝ := fun x y =>
    if X.T.blockOf X.g X.T' x = o then a x y else 0
  calc
    _ = ∑ x, ∑ y, b x y * word k (fun i => (K i).submatrix Subtype.val Subtype.val) x y := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : X.T.blockOf X.g X.T' x = o <;> simp [wordAt, b, h]
    _ = _ := by
      rw [word_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : X.T.blockOf X.g X.T' (v 0) = o <;>
        simp [b, h, walkWeight, Matrix.submatrix]

/-- Evaluate a path sum in a common finite ambient set of free vertices. -/
theorem sum_freeIn_restrict (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (k : ℕ) (R P : Finset G') (hR : R ⊆ P) (f : (Fin (k + 1) → G) → ℝ) :
    (∑ v : Fin (k + 1) → X.freeIn s R, f (fun i => v i)) =
      ∑ v : Fin (k + 1) → X.freeIn s P,
        if visitedBlocks X (fun i => v i) ⊆ R then f (fun i => v i) else 0 := by
  classical
  let p : X.freeIn s P → Prop := fun x => X.T.blockOf X.g X.T' x ∈ R
  let F : (Fin (k + 1) → X.freeIn s P) → ℝ := fun v => f (fun i => v i)
  calc
    _ = ∑ v : Fin (k + 1) → {x : X.freeIn s P // p x}, F (fun i => v i) := by
      exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => restrictionEquiv X s hg hc hR)
        _ _ (fun _ => rfl)
    _ = ∑ v : {v : Fin (k + 1) → X.freeIn s P // ∀ i, p (v i)}, F v := by
      exact Fintype.sum_equiv Equiv.subtypePiEquivPi.symm _ _ (fun _ => rfl)
    _ = ∑ v ∈ Finset.univ.filter (fun v => ∀ i, p (v i)), F v := by
      symm
      exact Finset.sum_subtype _ (by simp) F
    _ = ∑ v : Fin (k + 1) → X.freeIn s P, if ∀ i, p (v i) then F v else 0 :=
      Finset.sum_filter _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      have he : (∀ i, p (v i)) ↔ visitedBlocks X (fun i => v i) ⊆ R := by
        unfold p visitedBlocks
        constructor
        · intro h z hz
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          exact h i
        · intro h i
          exact h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      simp only [he, F]

theorem walkSum_word (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (k : ℕ) (K : Fin k → Matrix G G ℝ) (a : G → G → ℝ) (o : G') (P : Finset G') :
    X.walkSum s (wordAt X s k K a) o P =
      ∑ v : Fin (k + 1) → X.freeIn s P,
        if visitedBlocks X (fun i => v i) = P ∧ X.T.blockOf X.g X.T' (v 0) = o then
          a (v 0) (v (Fin.last k)) * walkWeight K (fun i => v i) else 0 := by
  classical
  let f : (Fin (k + 1) → G) → ℝ := fun v =>
    if X.T.blockOf X.g X.T' (v 0) = o then
      a (v 0) (v (Fin.last k)) * walkWeight K v else 0
  let Vtx := Fin (k + 1) → X.freeIn s P
  let vis : Vtx → Finset G' := fun v => visitedBlocks X (fun i => v i)
  let F : Vtx → ℝ := fun v => f (fun i => v i)
  unfold StepOn.walkSum
  simp_rw [wordAt_sum]
  calc
    _ = ∑ R ∈ P.powerset, (-1 : ℝ) ^ (P \ R).card *
        ∑ v : Vtx, if vis v ⊆ R then F v else 0 := by
      apply Finset.sum_congr rfl
      intro R hR
      congr 1
      exact sum_freeIn_restrict X s hg hc k R P (Finset.mem_powerset.mp hR) f
    _ = ∑ v : Vtx, if vis v = P then F v else 0 :=
      regroupFinite (W := Vtx) P Finset.univ vis F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hP : visitedBlocks X (fun i => v i) = P <;>
        by_cases ho : X.T.blockOf X.g X.T' (v 0) = o <;> simp [F, vis, f, hP, ho]

section Ordinary

/-- The precision and covariance kernels before restricting indices to a set of blocks. -/
@[expose] noncomputable def precisionLinks : Matrix G G ℝ := fun x y => X.prec x y

@[expose] noncomputable def covarianceLinks : Matrix G G ℝ := fun x y => X.covK s.B s.m x y

@[expose] noncomputable def chordLinks : Matrix G G ℝ :=
  chordMat (precisionLinks X) (X.parent s.V)

@[expose] noncomputable def traceLinks (j : ℕ) : Fin (2 * (j + 1)) → Matrix G G ℝ :=
  pairedLinks (covarianceLinks X s) (chordLinks X s) (j + 1)

@[expose] noncomputable def traceEndpoints (j : ℕ) (x y : G) : ℝ :=
  if x = y then (-1) ^ j / (2 * (j + 1)) else 0

@[expose] noncomputable def tangentLinks (z : G → Amb n) (j : ℕ) :
    Fin (2 * j + 3) → Matrix G G ℝ :=
  let B := endpointLink (precisionLinks X) (X.parent s.V) z
  Fin.cons B (finalLinks (covarianceLinks X s) (-chordLinks X s) Bᵀ j)

theorem trace_as_wordAt (j : ℕ) (R : Finset G') (x : X.freeIn s R) :
    traceTerm (X.walkC s R) (chordMat (X.walkA s R) (X.walkT s R)) j x =
      wordAt X s (2 * (j + 1)) (traceLinks X s j) (traceEndpoints j) R x := by
  classical
  rw [trace_word]
  have he (i : Fin (2 * (j + 1))) :
      (traceLinks X s j i).submatrix Subtype.val Subtype.val =
        pairedLinks (X.walkC s R) (chordMat (X.walkA s R) (X.walkT s R)) (j + 1) i := by
    unfold traceLinks
    rw [← pairedLinks_submatrix]
    rfl
  unfold wordAt
  simp_rw [he]
  simp only [traceEndpoints, Subtype.coe_inj, ite_mul, zero_mul, Finset.sum_ite_eq]
  simp

theorem tangent_as_wordAt (z : G → Amb n) (j : ℕ) (R : Finset G') (x : X.freeIn s R) :
    tangentTerm X.b (X.walkA s R) (X.walkC s R)
        (chordMat (X.walkA s R) (X.walkT s R)) (X.walkT s R) (fun y => z y) j x =
      wordAt X s (2 * j + 3) (tangentLinks X s z j) (fun _ _ => -(X.b / 2)) R x := by
  classical
  rw [tangent_word]
  let B : Matrix (X.freeIn s R) (X.freeIn s R) ℝ :=
    endpointLink (X.walkA s R) (X.walkT s R) (fun y => z y)
  let K : Fin (2 * j + 3) → Matrix (X.freeIn s R) (X.freeIn s R) ℝ :=
    Fin.cons B (finalLinks (X.walkC s R) (-chordMat (X.walkA s R) (X.walkT s R)) Bᵀ j)
  have he (i : Fin (2 * j + 3)) :
      (tangentLinks X s z j i).submatrix (Subtype.val : X.freeIn s R → G)
        (Subtype.val : X.freeIn s R → G) = K i := by
    unfold tangentLinks K
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro l
      simp only [Fin.cons_succ]
      rw [← finalLinks_submatrix]
      rfl
  unfold wordAt
  simp_rw [he, ← Finset.mul_sum]
  rfl

theorem matAt_words (j : ℕ) (R : Finset G') (x : X.freeIn s R) :
    X.matAt s R j x =
      wordAt X s (2 * (j + 1)) (traceLinks X s j) (traceEndpoints j) R x +
      (wordAt X s (2 * j + 3) (tangentLinks X s (X.coord s.V s.q) j)
        (fun _ _ => -(X.b / 2)) R x -
        wordAt X s (2 * j + 3) (tangentLinks X s (X.mu s) j)
          (fun _ _ => -(X.b / 2)) R x) := by
  unfold StepOn.matAt
  dsimp only
  rw [trace_as_wordAt, tangent_as_wordAt, tangent_as_wordAt]

end Ordinary

end SigmaModel.ExpMatrixTerms

