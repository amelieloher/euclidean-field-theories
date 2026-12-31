module

public import SigmaModel.Proofs.Drift.MapFolding.SquareCorrectionFormula
public import SigmaModel.Proofs.Drift.MapFolding.FoldLinear
public import SigmaModel.Proofs.Drift.MapFolding.ScalarTensorFold
public import SigmaModel.Proofs.Drift.MapFolding.FoldingInput
import SigmaModel.Proofs.Drift.MapFolding.FoldedPositivity
import SigmaModel.Proofs.Drift.MapFolding.SummableSchur
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Combining all map terms at a fixed outer degree

DriftMapFolding.Stmt, L2435–L2438. Terms of order zero in the coupling
are either the scalar fold or exact tree folds.
-/

public section

open scoped Matrix ENNReal
open Filter

namespace SigmaModel.DriftMapFold

open Classical in
theorem square_map_folding_order {d L q : ℕ} [NeZero L]
    (hd : 0 < d) (hq : q = 1 ∨ q = 3 ∨ q = 5) {φ : ℝ → ℝ} {ag : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular ag)
    {c cs A B : ℝ} (hc : 0 < c) (hcs : 9 * c ≤ cs) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let g := ordinaryGrid φ L
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ) (T : DriftTensors d Lattice)
        (t : ℝ), |t| ≤ 1 → Summable (fun x => |κ x|) →
        g.IsCovariance κ C → T.K = convKer κ →
        Summable (fun x => |g.nextForm C x|) →
        (∀ x, g.nextForm C (-x) = g.nextForm C x) →
        (∀ x y, |C x y| ≤ A * (g.side : ℝ) ^ 2 *
          Real.exp (-cs * euclNorm (x - y) / g.side)) →
        (∀ x Y, |g.pred C x Y| +
          (g.side : ℝ) * (∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y|) ≤
            A * Real.exp (-cs * euclNorm (g.index x - Y))) →
        (∀ s : ℕ, ∀ [NeZero s], let P := Periods.square (L * s) (L * s)
          let Q := Periods.square s s
          let R := driftAverageMatrix g P Q
          let C' := (Matrix.of (T.fold P).K + Rᵀ * R)⁻¹
          C'.PosSemidef ∧ foldKernel P.lift P.proj C = C' ∧
          (foldKernel P.lift Q.proj (g.pred C) : Matrix _ _ ℝ) = C' * Rᵀ) →
        ∀ (b₂ : (Fin 2 → DriftVertexSlot d) → ℝ)
          (b₄ b₄' : (Fin 4 → DriftVertexSlot d) → ℝ) (b₆ : (Fin 6 → DriftVertexSlot d) → ℝ),
        CoarseVertexBound g (128 * c) B b₂ → CoarseVertexBound g (128 * c) B b₄ →
        CoarseVertexBound g (128 * c) B b₄' → CoarseVertexBound g (128 * c) B b₆ →
        (∀ s : ℕ, ∀ [NeZero s], let P := Periods.square (L * s) (L * s)
          let Q := Periods.square s s
          ∀ u v, driftActionTerms (driftAverageMatrix g P Q) (T.fold P) u v =
            (SigmaModel.DriftVertices.familySum g P Q b₂ u v +
              SigmaModel.DriftVertices.familySum g P Q b₄ u v,
             SigmaModel.DriftVertices.familySum g P Q b₄' u v +
              SigmaModel.DriftVertices.familySum g P Q b₆ u v)) →
        ∃ U, TensorFoldEstimate c (H * |t|)
          (fun s _ => driftSquareMap φ L s T t (q + 1)) U := by
  classical
  intro g
  have hq₆ : q + 1 ≤ 6 := by omega
  obtain ⟨H₂, hH₂, hz₂, he₂⟩ := moment_family_folding (d := d) (n := 2)
    (by decide) hq₆ hd hg hc hcs hA hB
  obtain ⟨H₄, hH₄, hz₄, he₄⟩ := moment_family_folding (d := d) (n := 4)
    (by decide) hq₆ hd hg hc hcs hA hB
  obtain ⟨H₆, hH₆, hz₆, he₆⟩ := moment_family_folding (d := d) (n := 6)
    (by decide) hq₆ hd hg hc hcs hA hB
  obtain ⟨H₂₂, hH₂₂, hz₂₂, he₂₂⟩ := pair_family_folding (d := d) (n := 2) (l := 2)
    (by decide) hq₆ hd hg hc hcs hA hB
  obtain ⟨H₂₄, hH₂₄, hz₂₄, he₂₄⟩ := pair_family_folding (d := d) (n := 2) (l := 4)
    (by decide) hq₆ hd hg hc hcs hA hB
  obtain ⟨H₄₂, hH₄₂, hz₄₂, he₄₂⟩ := pair_family_folding (d := d) (n := 4) (l := 2)
    (by decide) hq₆ hd hg hc hcs hA hB
  obtain ⟨H₄₄, hH₄₄, hz₄₄, he₄₄⟩ := pair_family_folding (d := d) (n := 4) (l := 4)
    (by decide) hq₆ hd hg hc hcs hA hB
  let H₁ := H₂ + H₄
  let Hpair := (H₂₂ + H₂₄) + (H₄₂ + H₄₄)
  let H₂' := H₄ + H₆ + |(-1 / 2 : ℝ)| * Hpair
  refine ⟨H₁ + H₂', by positivity, ?_⟩
  intro κ C T t ht₁ hκ hC hT hNext hEven hCov hPred hFinite
    b₂ b₄ b₄' b₆ hb₂ hb₄ hb₄' hb₆ hFamily
  have hCt := covariance_block_translate hg hκ hC
  have hKt := prediction_block_translate hg hκ hC
  have hS (s : ℕ) [NeZero s] :
      let P := Periods.square (L * s) (L * s)
      let C' := foldKernel P.lift P.proj C
      (Matrix.of (fun x y : Site (L * s) (L * s) × Fin d =>
        if x.2 = y.2 then C' x.1 y.1 else 0)).PosSemidef := by
    dsimp only
    have h := hFinite s
    rw [h.2.1]
    exact drift_noise_posSemidef _ h.1
  obtain ⟨T₂, h₂⟩ := he₂ C hCov hPred hCt hKt hS b₂ hb₂
  obtain ⟨T₄, h₄⟩ := he₄ C hCov hPred hCt hKt hS b₄ hb₄
  obtain ⟨T₄', h₄'⟩ := he₄ C hCov hPred hCt hKt hS b₄' hb₄'
  obtain ⟨T₆, h₆⟩ := he₆ C hCov hPred hCt hKt hS b₆ hb₆
  obtain ⟨T₂₂, h₂₂⟩ := he₂₂ C hCov hPred hCt hKt hS b₂ b₂ hb₂ hb₂
  obtain ⟨T₂₄, h₂₄⟩ := he₂₄ C hCov hPred hCt hKt hS b₂ b₄ hb₂ hb₄
  obtain ⟨T₄₂, h₄₂⟩ := he₄₂ C hCov hPred hCt hKt hS b₄ b₂ hb₄ hb₂
  obtain ⟨T₄₄, h₄₄⟩ := he₄₄ C hCov hPred hCt hKt hS b₄ b₄ hb₄ hb₄
  let a : ℝ := if q + 1 = 2 then t else if q + 1 = 4 then 1 else 0
  let b : ℝ := t ^ (3 - (q + 1) / 2)
  have hfirst := (h₂.add h₄ hH₂ hH₄).scale (by positivity) a
  have hpair := (h₂₂.add h₂₄ hH₂₂ hH₂₄).add
    (h₄₂.add h₄₄ hH₄₂ hH₄₄) (by positivity) (by positivity)
  have hsecond := ((h₄'.add h₆ hH₄ hH₆).add (hpair.scale (by positivity) (-1 / 2))
    (by positivity) (by positivity)).scale (by positivity) b
  have hall := hfirst.add hsecond (by positivity) (by positivity)
  have hHa : |a| * H₁ + |b| * H₂' ≤ (H₁ + H₂') * |t| := by
    rcases hq with h | h | h
    · subst q
      dsimp [a, b]
      rw [abs_of_nonneg (sq_nonneg t)]
      have ht₂ : t ^ 2 ≤ |t| := by nlinarith [sq_abs t, abs_nonneg t]
      nlinarith only [mul_le_mul_of_nonneg_right ht₂ (show 0 ≤ H₂' by positivity)]
    · subst q
      have hzero : H₁ = 0 := by simp [H₁, hz₂ (by decide), hz₄ (by decide)]
      simp [a, b, hzero, mul_comm]
    · subst q
      have hzero : H₂' = 0 := by
        simp [H₂', Hpair, hz₄ (by decide), hz₆ (by decide), hz₂₂ rfl, hz₂₄ rfl,
          hz₄₂ rfl, hz₄₄ rfl]
      simp [a, b, hzero, mul_nonneg (show 0 ≤ H₁ by positivity) (abs_nonneg t)]
  let Scalar (s : ℕ) [NeZero s] : DriftTensor d (Site s s) (q + 1) :=
    fun I w => if q + 1 = 2 then
      let P := Periods.square (L * s) (L * s)
      let Q := Periods.square s s
      let R := driftAverageMatrix g P Q
      let C' := (Matrix.of (T.fold P).K + Rᵀ * R)⁻¹
      driftDerivative (fun v => (∑ x, ∑ y,
        (1 - R * C' * Rᵀ : Matrix _ _ ℝ) x y * inner ℝ (v x) (v y)) / 2) I w
      else 0
  have hScalar : ∃ U, TensorFoldEstimate c 0 Scalar U := by
    by_cases h : q = 1
    · subst q
      have hs := scalar_square_folding (d := d) hg hκ hC hEven hNext T hT c
      refine ⟨fun I w => g.nextForm C (I 1 - I 0) * inner ℝ (w 0) (w 1), ?_⟩
      have he : Scalar = (fun s [inst : NeZero s] => driftSquareMap φ L s T 0 2) := by
        funext s inst I w
        simp only [Scalar, Nat.reduceAdd, ite_true, driftSquareMap, driftFiniteMap,
          zero_mul, Nat.reduceDiv, Nat.reduceSub, zero_pow (by decide : 2 ≠ 0), add_zero]
        rfl
      rw [he]
      exact hs
    · have he : Scalar = (fun _ _ _ _ => 0) := by
        funext s inst I w
        simp [Scalar, show q + 1 ≠ 2 by omega]
      rw [he]
      exact ⟨0, tensor_fold_zero d q c⟩
  obtain ⟨U, hU⟩ := hScalar
  have hfull := hU.add hall (by norm_num) (by positivity)
  have hfinal := hfull.enlarge (show 0 + (|a| * (H₂ + H₄) +
    |b| * ((H₄ + H₆) + |(-1 / 2 : ℝ)| * ((H₂₂ + H₂₄) + (H₄₂ + H₄₄)))) ≤
      (H₁ + H₂') * |t| by simpa only [zero_add, H₁, H₂', Hpair] using hHa)
  have he (s : ℕ) [NeZero s] (I : Fin (q + 1) → Site s s) (w : Fin (q + 1) → Amb d) :
      driftSquareMap φ L s T t (q + 1) I w = Scalar s I w +
        (a * (projectedMomentSquare (L := L) φ C (g.pred C) b₂ s I w +
          projectedMomentSquare (L := L) φ C (g.pred C) b₄ s I w) +
        b * (projectedMomentSquare (L := L) φ C (g.pred C) b₄' s I w +
          projectedMomentSquare (L := L) φ C (g.pred C) b₆ s I w + (-1 / 2) *
            ((projectedPairSquare (L := L) φ C (g.pred C) b₂ b₂ s I w +
              projectedPairSquare (L := L) φ C (g.pred C) b₂ b₄ s I w) +
              (projectedPairSquare (L := L) φ C (g.pred C) b₄ b₂ s I w +
              projectedPairSquare (L := L) φ C (g.pred C) b₄ b₄ s I w)))) := by
    have h := hFinite s
    have hh := square_correction_formula hd φ T t C (g.pred C) b₂ b₄ b₄' b₆
      (coarse_abs_summable (by positivity) hb₂) (coarse_abs_summable (by positivity) hb₄)
      (coarse_abs_summable (by positivity) hb₄') (coarse_abs_summable (by positivity) hb₆)
      I w h.2.1 h.2.2 (drift_noise_posSemidef _ h.1) (hFamily s)
    rw [hh]
    dsimp only [Scalar, a, b, g]
    ring
  let U' : DriftTensor d Lattice (q + 1) := fun I w =>
    U I w + (a * (T₂ I w + T₄ I w) + b * (T₄' I w + T₆ I w +
      (-1 / 2) * ((T₂₂ I w + T₂₄ I w) + (T₄₂ I w + T₄₄ I w))))
  refine ⟨U', ?_⟩
  have hEq : (fun s [inst : NeZero s] => driftSquareMap φ L s T t (q + 1)) =
      (fun s [inst : NeZero s] I w => Scalar s I w +
        (a * (projectedMomentSquare (L := L) φ C (g.pred C) b₂ s I w +
          projectedMomentSquare (L := L) φ C (g.pred C) b₄ s I w) +
        b * (projectedMomentSquare (L := L) φ C (g.pred C) b₄' s I w +
          projectedMomentSquare (L := L) φ C (g.pred C) b₆ s I w + (-1 / 2) *
            ((projectedPairSquare (L := L) φ C (g.pred C) b₂ b₂ s I w +
              projectedPairSquare (L := L) φ C (g.pred C) b₂ b₄ s I w) +
              (projectedPairSquare (L := L) φ C (g.pred C) b₄ b₂ s I w +
              projectedPairSquare (L := L) φ C (g.pred C) b₄ b₄ s I w))))) := by
    funext s inst I w
    exact he s I w
  rw [hEq]
  exact hfinal

end SigmaModel.DriftMapFold

