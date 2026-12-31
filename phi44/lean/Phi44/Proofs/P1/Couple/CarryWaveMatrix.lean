module

public import Phi44.Proofs.S1011.Cov.MomentSymbol
public import Phi44.Proofs.S1011.Cov.BlockWave
public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.S7.Ref.Form

/-! The covariance expression of `e.carry` on a normalized wave,
as used in paper lines 3328–3332. -/

namespace Phi44.Proofs

open Matrix MeasureTheory Complex

private theorem carry_block_planeWave (hPlane : GaussianReference.planeWave.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s)
    (j : TorusSite N) (k : Fin 4 → Fin s) :
    covariance_complexMatrix (blockAvg s N) *ᵥ covariance_planeWave (covariance_aliasIndex j k) =
      ((s : ℂ) * (aliasF s (torusMomentum j) k : ℂ)) • covariance_planeWave j := by
  funext y
  simpa only [covariance_complexMatrix, Matrix.map_apply, Matrix.mulVec, dotProduct,
    covariance_planeWave, wavePhase, covariance_aliasIndex_val, Nat.cast_mul, Pi.smul_apply,
    smul_eq_mul, show ∀ x : ℝ, Complex.ofRealHom x = (x : ℂ) from fun _ => rfl,
    ofReal_mul, ofReal_natCast] using hPlane s hs N j k y

/-- Acting by the covariance transport (D^{-1}T^m B C) yields the
normalized coarse wave times the signed coefficient in line 3332. -/
public theorem coupling_covariance_carry_wave (hPlane : GaussianReference.planeWave.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (mass g : ℝ)
    (hI : ∀ x y : TorusSite (s * N), Integrable (fun φ => φ x * φ y) (torusGibbs (s * N) mass g))
    (j : TorusSite N) (k : Fin 4 → Fin s) (D : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hD : IsUnit D.det) {V : ℝ} (hV : V ≠ 0)
    (hEig : covariance_complexMatrix D *ᵥ covariance_planeWave j =
      (V : ℂ) • covariance_planeWave j) :
    let l := covariance_aliasIndex j k
    let B := smoothing (s * N)
    let C := covariance_secondMoments (torusGibbs (s * N) mass g)
    let G := ∫ φ, ‖wave l φ‖ ^ 2 ∂torusGibbs (s * N) mass g
    let f := aliasF s (torusMomentum j) k
    let Bhat := 1 - omegaSymbol (torusMomentum l) / 64
    covariance_complexMatrix D⁻¹ *ᵥ (covariance_complexMatrix (blockAvg s N) *ᵥ
      (covariance_complexMatrix B *ᵥ (covariance_complexMatrix C *ᵥ waveCoeff l))) =
      ((Bhat * G * f / ((s : ℝ) * V) : ℝ) : ℂ) • waveCoeff j := by
  intro l B C G f Bhat
  have hn {n : ℕ} [NeZero n] (i : TorusSite n) :
      waveCoeff i = ((n : ℂ) ^ 2)⁻¹ • covariance_planeWave i := rfl
  have hC : covariance_complexMatrix C *ᵥ covariance_planeWave l =
      (G : ℂ) • covariance_planeWave l := covariance_spin_eigenvalue mass g hI l
  have hB : covariance_complexMatrix B *ᵥ covariance_planeWave l =
      (Bhat : ℂ) • covariance_planeWave l := covariance_smoothing_planeWave l
  have hInv : covariance_complexMatrix D⁻¹ *ᵥ covariance_planeWave j =
      ((V⁻¹ : ℝ) : ℂ) • covariance_planeWave j := by
    funext y
    exact inv_formWave D hD _ V hV (fun x => congrFun hEig x) y
  have hA : covariance_complexMatrix (blockAvg s N) *ᵥ covariance_planeWave l =
      ((s : ℂ) * (f : ℂ)) • covariance_planeWave j := carry_block_planeWave hPlane hs j k
  simp only [hn, Matrix.mulVec_smul, hC, hB, hA, hInv,
    smul_smul, Nat.cast_mul, ofReal_mul, ofReal_div, ofReal_inv, ofReal_natCast]
  congr 1
  have hs₀ : (s : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hN₀ : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hV₀ : (V : ℂ) ≠ 0 := by exact_mod_cast hV
  field_simp

end Phi44.Proofs
