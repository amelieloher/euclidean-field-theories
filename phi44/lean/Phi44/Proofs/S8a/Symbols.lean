module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.Foundations.S7.ReferenceInvertible
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.S8a.Symbols.LongLine
import Phi44.Proofs.S8a.Symbols.Regularized

/-!
# Lemma 8.2, symbols of the reference

Paper lines 1708–1732. The constants for the derivatives, cleared symbol,
predictor and long line are absolute.
-/

open scoped ContDiff

namespace Phi44.Proofs

/-- Lemma 8.2 from the covariance alias formula and reference matrix positivity. -/
public theorem referenceSymbols_of (h1 : Phi44.GaussianReference.alias.Stmt)
    (h2 : Phi44.ReferenceMatrices.posDef.Stmt) (_h3 : Phi44.TorusFourier.Stmt)
    (_h4 : Phi44.RiemannSum.Stmt) : Phi44.ReferenceSymbols.Stmt := by
  obtain ⟨K, hK, hlong⟩ := Symbols.longline h1
  have hpredictor : 0 ≤ Symbols.predictorBound := by
    unfold Symbols.predictorBound
    have := Symbols.clearedLower_pos
    have := Symbols.tailConstant_nonneg
    have := Symbols.filterConstant_pos
    have := Symbols.clearedDerivBound_nonneg
    positivity
  have hd := Symbols.clearedDerivBound_nonneg
  let C := 28800 + Symbols.clearedDerivBound + Symbols.predictorBound + K
  have hC : 28800 ≤ C := by dsimp [C]; linarith only [hd, hpredictor, hK]
  have hD : Symbols.clearedDerivBound ≤ C := by dsimp [C]; linarith only [hpredictor, hK]
  have hJ : Symbols.predictorBound ≤ C := by dsimp [C]; linarith only [hd, hK]
  have hKC : K ≤ C := by dsimp [C]; linarith only [hd, hpredictor]
  refine ⟨Symbols.clearedLower, Symbols.clearedLower_pos, C, by linarith only [hC], ?_⟩
  intro b _ hb ho m ν hν
  refine ⟨?_, ?_, ?_, Symbols.covariance_integrable m hν ⟨le_rfl, zero_le_one⟩, ?_⟩
  · intro t ht q hq h0
    have hW := Symbols.momentum_mass_pos q ht.1 h0
    have ha (k : Fin 4 → Fin (b ^ m)) : 0 < aliasA (b ^ m) ν t q k :=
      (show 0 < ((∑ i, q i ^ 2) + t) / 8 by positivity).trans_le
        (Symbols.aliasA_lower hq k hν.1 ht.1)
    obtain ⟨hνj, htj, hsign⟩ := Symbols.derivative_bounds m hb ho hν ht hq h0
    refine ⟨Symbols.smooth_cov m q (fun k => (ha k).ne'), ?_, ?_, hsign⟩
    · exact (Symbols.covariance_le m hb ho hν ht hq h0).trans
        (div_le_div_of_nonneg_right (by linarith only [hC]) hW.le)
    · intro j hj
      have hcases : j = 1 ∨ j = 2 := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hj
      have hj₀ : j ≠ 0 := by rcases hcases with rfl | rfl <;> decide
      refine ⟨?_, hνj j hj₀⟩
      have ht₀ := htj 0
      simp only [iteratedDeriv_zero] at ht₀
      refine (add_le_add ht₀ (htj j)).trans ?_
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rcases hcases with rfl | rfl <;> norm_num <;> linarith only [hC]
  · intro t ht q hq
    obtain ⟨hDs, hJs, hlower, hDb, hJb⟩ := Symbols.regularized_bounds m hb ho hν ht hq
    exact ⟨hDs, hJs, hlower, hDb.trans hD, hJb.trans hJ⟩
  · intro t _
    exact Symbols.covariance_origin_nu m
  · intro N _ hN t ht
    have hν' : 0 < ν := by linarith only [hν.1]
    refine ⟨((h2 N).2 b m ν t hν' ht.1).2, ?_⟩
    intro x
    have hd' : 0 ≤ torusDist 0 x := Real.sqrt_nonneg _
    have hl : 0 ≤ t * Real.log (2 / t) :=
      mul_nonneg ht.1.le (Real.log_nonneg ((le_div_iff₀ ht.1).mpr (by linarith only [ht.2])))
    have he : 0 ≤ 1 / (N : ℝ) + t * Real.log (2 / t) + 1 / (t * (N : ℝ) ^ 4) :=
      add_nonneg (add_nonneg (by positivity) hl) (by positivity [ht.1])
    exact (hlong b hb ho m ν hν N hN t ht x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC (by linarith only [hd'])) he)

end Phi44.Proofs
