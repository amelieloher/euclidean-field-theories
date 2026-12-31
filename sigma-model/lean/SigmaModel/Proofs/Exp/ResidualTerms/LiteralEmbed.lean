module

public import SigmaModel.Proofs.Exp.ResidualTerms.Literal
public import SigmaModel.Proofs.Exp.ResidualTerms.Embedding

/-!
# The residual contractions commute with zero padding (L1604, L1621)

The same matrix expression can be used for every retained block subset, with
zeros at the absent endpoints. This is the link to the support coefficient algebra.
-/

public section

namespace SigmaModel.ResidualWalks

open scoped Matrix

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  (S : Finset J) (e : K ≃ S) {n : ℕ}

omit [Fintype J] [Fintype K] [DecidableEq K] in
private theorem embed_chord (A : Matrix K K ℝ) (T : J → Sph n) :
    chordMat (embed S e A) T = embed S e (chordMat A (fun i => T (e i))) := by
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [chordMat, embed, pad, hi, hj, Matrix.submatrix_apply]

omit [Fintype J] [Fintype K] [DecidableEq K] in
private theorem embed_tangent (A : Matrix K K ℝ) (T : J → Sph n) (z : J → Amb n) :
    tangentEntry (embed S e A) T z =
      embed S e (tangentEntry A (fun i => T (e i)) (fun i => z (e i))) := by
  unfold tangentEntry
  simp_rw [real_inner_smul_left]
  exact (embed_entry_mul S e A (fun i j => inner ℝ (tang (T i : Amb n) (T j)) (z i))).symm

omit [Fintype J] [Fintype K] [DecidableEq K] in
private theorem embed_direct (A : Matrix K K ℝ) (z : J → Amb n) :
    directEntry (embed S e A) z = embed S e (directEntry A (fun i => z (e i))) :=
  (embed_entry_mul S e A (fun i j => inner ℝ (z i) (z j))).symm

theorem scalar0_embed (U : ℝ → Matrix K K ℝ) (k : ℕ) :
    scalar0 (fun v => embed S e (U v)) k = embed S e (scalar0 U k) := by
  simp [scalar0, embed_smul, embed_pow_succ]

theorem scalar1_embed (C U : ℝ → Matrix K K ℝ) (v : ℝ) (k : ℕ) :
    scalar1 (fun v => embed S e (C v)) (fun v => embed S e (U v)) v k =
      embed S e (scalar1 C U v k) := by
  simp [scalar1, embed_mul, embed_pow_succ, embed_neg]

theorem traceDifference_embed (H A C : Matrix K K ℝ) (T : J → Sph n) (k : ℕ) :
    traceDifference (embed S e H) (embed S e A) (embed S e C) T k =
      embed S e (traceDifference H A C (fun i => T (e i)) k) := by
  simp [traceDifference, embed_chord, embed_smul, embed_mul, embed_pow_succ, embed_sub]

theorem tangentDifference_embed (H A C : Matrix K K ℝ) (T : J → Sph n) (z : J → Amb n)
    (k : ℕ) :
    tangentDifference (embed S e H) (embed S e A) (embed S e C) T z k =
      embed S e (tangentDifference H A C (fun i => T (e i)) (fun i => z (e i)) k) := by
  have hp (D M : Matrix K K ℝ) :
      embed S e D * ((-(embed S e C * embed S e M)) ^ k * embed S e C) * (embed S e D)ᵀ =
        embed S e (D * ((-(C * M)) ^ k * C) * Dᵀ) := by
    rw [embed_mul, embed_mul, embed_pow_mul, embed_neg, embed_mul, embed_transpose]
  simp only [tangentDifference, embed_tangent, embed_chord, embed_sub, hp]

theorem residualAt_embed (b : ℝ) (C U : ℝ → Matrix K K ℝ) (H A : Matrix K K ℝ)
    (T : J → Sph n) (ξ μ : J → Amb n) (i : K) :
    residualAt b (fun v => embed S e (C v)) (fun v => embed S e (U v))
      (embed S e H) (embed S e A) T ξ μ (e i) =
        residualAt b C U H A (fun j => T (e j)) (fun j => ξ (e j)) (fun j => μ (e j)) i := by
  unfold residualAt residualEndpoint
  simp only [scalar0_embed, scalar1_embed, traceDifference_embed, tangentDifference_embed,
    embed_eval]
  simp only [← embed_sub, embed_direct, embed_rowSum]

theorem residualAt_embed_absent (b : ℝ) (C U : ℝ → Matrix K K ℝ) (H A : Matrix K K ℝ)
    (T : J → Sph n) (ξ μ : J → Amb n) {i : J} (hi : i ∉ S) :
    residualAt b (fun v => embed S e (C v)) (fun v => embed S e (U v))
      (embed S e H) (embed S e A) T ξ μ i = 0 := by
  unfold residualAt residualEndpoint
  simp only [scalar0_embed, scalar1_embed, traceDifference_embed, tangentDifference_embed,
    ← embed_sub, embed_direct, embed_zero_left S e _ hi, Finset.sum_const_zero, tsum_zero,
    MeasureTheory.integral_zero, add_zero, sub_zero, mul_zero]

end SigmaModel.ResidualWalks
