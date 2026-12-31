module

public import Phi44.Proofs.S8b.Exports.Alias
import Phi44.Proofs.S7.Ref.Form

/-!
# The smoothing multiplier in the observation chain

The smoothing (B=1+\Delta/64) from paper line 592 acts diagonally
on the bare waves in `e.waves`, paper line 2618.
-/

open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem exports_laplacian_symm (x y : TorusSite N) :
    laplacian N x y = laplacian N y x := by
  simp only [laplacian, Matrix.of_apply, eq_comm (a := y) (b := x)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : (y = x + unitSite i) ↔ (x = y - unitSite i) :=
    ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have h₂ : (y = x - unitSite i) ↔ (x = y + unitSite i) :=
    ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp only [h₁, h₂]
  exact add_comm _ _

private theorem exports_wave_laplacian (j : TorusSite N) (φ : TorusField N) :
    wave j (laplacian N *ᵥ φ) = -(omegaSymbol (torusMomentum j) : ℂ) * wave j φ := by
  have hw (x : TorusSite N) : ∑ y, (laplacian N y x : ℂ) * waveCoeff j y =
      -(omegaSymbol (torusMomentum j) : ℂ) * waveCoeff j x := by
    simp only [exports_laplacian_symm (x := _) (y := x), waveCoeff]
    calc
      _ = ((N : ℂ) ^ 2)⁻¹ * ∑ y, (laplacian N x y : ℂ) * formWave j y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        unfold formWave
        ring
      _ = _ := by rw [laplacian_formWave]; unfold formWave; ring
  calc
    _ = ∑ x, (∑ y, (laplacian N y x : ℂ) * waveCoeff j y) * (φ x : ℂ) := by
      simp only [wave, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by simp only [hw, wave, Finset.mul_sum, mul_assoc]

/-- Pulling a wave back through the initial smoothing multiplies it by (hat B). -/
public theorem exports_wave_smoothing (j : TorusSite N) (φ : TorusField N) :
    wave j (smoothing N *ᵥ φ) =
      ((1 - omegaSymbol (torusMomentum j) / 64 : ℝ) : ℂ) * wave j φ := by
  have hscale (r : ℝ) (ψ : TorusField N) : wave j (r • ψ) = (r : ℂ) * wave j ψ := by
    simp only [wave, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [smoothing, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, wave_add, hscale,
    exports_wave_laplacian]
  push_cast
  ring

/-- The normalized wave of the deterministic signal in the first two
observation operations, smoothing and block averaging. -/
public theorem exports_wave_blockAvg_smoothing {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s)
    (j : TorusSite N) (φ : TorusField (s * N)) :
    wave j (blockAvg s N *ᵥ (smoothing (s * N) *ᵥ φ)) =
      (s : ℂ)⁻¹ * ∑ k : Fin 4 → Fin s,
        (aliasF s (torusMomentum j) k : ℂ) *
        ((1 - omegaSymbol (torusMomentum (exportsAliasIndex j k)) / 64 : ℝ) : ℂ) *
        wave (exportsAliasIndex j k) φ := by
  simp only [exports_wave_blockAvg hs, exports_wave_smoothing, mul_assoc]

end Phi44.Proofs
