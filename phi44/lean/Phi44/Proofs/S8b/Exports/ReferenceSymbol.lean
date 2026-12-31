module

public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Proofs.S7.Ref.Form
import Phi44.Proofs.S7.Ref.RealSymbol
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.S8b.Exports.Dispersion

/-!
# Real reference symbol and variance bounds

The reference term in the covariance comparison at paper lines 2635,
2642 and 2662.
-/

namespace Phi44.Proofs

open Matrix Complex

/-- Identify the reference symbol with the positive real alias sum,
and bound it above and below by the free dispersion. -/
public theorem exports_reference_symbol {b N : ℕ} [NeZero b] [NeZero N]
    (ha : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (j : TorusSite N) :
    let A := refCov b m N ν t
    let W := (convSymbol A j).re
    let δ := omegaSymbol (torusMomentum j) + t
    (convSymbol A j = (W : ℂ)) ∧
    (∀ x, ∑ y, (A x y : ℂ) * formWave j y = (W : ℂ) * formWave j x) ∧
    0 < W ∧ (1 / 3072 : ℝ) / δ ≤ W ∧ W ≤ 36 / δ := by
  intro A W δ
  let a := tau b m + ∑ k : Fin 4 → Fin (b ^ m),
    aliasF (b ^ m) (torusMomentum j) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum j) k
  have he (x : TorusSite N) : ∑ y, (A x y : ℂ) * formWave j y = (a : ℂ) * formWave j x :=
    ha b hb ho N hN m ν hν t ht.1 j x
  have hw : formWave j 0 = 1 := by simp [formWave, wavePhase]
  have hsym : convSymbol A j = (a : ℂ) := by
    change (∑ y, (A 0 y : ℂ) * formWave j y) = _
    rw [he, hw, mul_one]
  have hW : W = a := by simp only [W, hsym, ofReal_re]
  have hbound : (1 / 3072 : ℝ) / δ ≤ a ∧ a ≤ 36 / δ :=
    refCov_symbol_bounds (gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave)
      torusFourier hb ho m hν ht j
  have hd : 0 < δ := add_pos_of_nonneg_of_pos
    ((by positivity : 0 ≤ (4 / Real.pi ^ 2) * momNorm j ^ 2).trans (exports_omega_bounds j).1) ht.1
  rw [hW]
  exact ⟨hsym, he, (div_pos (by norm_num) hd).trans_le hbound.1, hbound⟩

end Phi44.Proofs
