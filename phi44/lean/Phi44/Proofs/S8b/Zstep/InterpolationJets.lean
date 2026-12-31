module

public import Phi44.Defs.S8a.Growth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44.Proofs.S8b.Zstep.ErrorIntegration
import Phi44.Proofs.S8b.Zstep.JetAlgebra

/-! # The three errors in the differentiated interpolation (paper lines 2223–2227) -/

open MeasureTheory
open scoped ContDiff Interval

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Add the two pair errors to the Taylor error in the expansion. Only the
orders needed for the averaged Hessian and the third derivative are read. -/
public theorem zstep_interpolation_error_jets {r z U A B : ℝ} {D Q F Cov R S : TorusField N → ℝ}
    {Cum : ℝ → TorusField N → ℝ}
    (hD : ContDiff ℝ 3 D) (hQ : ContDiff ℝ 3 Q) (hF : ContDiff ℝ 3 F)
    (hCov : ContDiff ℝ 3 Cov) (hR : ContDiff ℝ 3 R) (hS : ContDiff ℝ 3 S)
    (hCum : ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 3 (Cum u))
    (hInt : ∀ φ, IntervalIntegrable (fun u => (1 - u) * Cum u φ) volume 0 1)
    (hEq : ∀ φ, D φ = z * Q φ + F φ - z * Cov φ +
      ((∫ u in (0 : ℝ)..1, (1 - u) * Cum u φ) - z * R φ - S φ))
    (hU : 0 ≤ U) (hUj : ∀ j, 1 ≤ j → j ≤ 3 → ∀ u ∈ Set.Icc (0 : ℝ) 1, DerivBound r j (Cum u) U)
    (hAj : ∀ j, 1 ≤ j → j ≤ 3 → DerivBound r j R A)
    (hBj : ∀ j, 1 ≤ j → j ≤ 3 → DerivBound r j S B) :
    ∀ j, 1 ≤ j → j ≤ 3 →
      DerivBound r j (fun φ => D φ - (z * Q φ + F φ - z * Cov φ)) (U + |z| * A + B) := by
  let Err (φ : TorusField N) := D φ - (z * Q φ + F φ - z * Cov φ)
  let G (φ : TorusField N) := Err φ + z * R φ + S φ
  have hErr : ContDiff ℝ 3 Err :=
    hD.sub (((contDiff_const.mul hQ).add hF).sub (contDiff_const.mul hCov))
  have hG : ContDiff ℝ 3 G := (hErr.add (contDiff_const.mul hR)).add hS
  have hGEq (φ : TorusField N) : G φ = ∫ u in (0 : ℝ)..1, (1 - u) * Cum u φ := by
    unfold G Err
    rw [hEq φ]
    ring
  have hE (φ : TorusField N) : Err φ = G φ - z * R φ - S φ := by unfold G; ring
  intro j hj₀ hj
  have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have hGj := zstep_taylor_jet (fun _ => U) hCum hG hInt hGEq (fun _ _ _ => hU) hUj j hj₀ hj
  have hRj := zstep_jet_mul (hR.of_le hj') (hAj j hj₀ hj) z
  have hZR : ContDiff ℝ j (fun φ => z * R φ) := contDiff_const.mul (hR.of_le hj')
  have hGR := zstep_jet_sub (hG.of_le hj') hZR hGj hRj
  have hGS := zstep_jet_sub ((hG.of_le hj').sub hZR) (hS.of_le hj') hGR (hBj j hj₀ hj)
  change DerivBound r j Err _
  rw [funext hE]
  exact hGS

/-- The Taylor expansion's quadratic term contributes zero to the third
field derivative. The remaining three bounds add directly. -/
public theorem zstep_interpolation_third_bound {r z L A B : ℝ} {D Q F Cov : TorusField N → ℝ}
    (hD : ContDiff ℝ 3 D) (hQ : ContDiff ℝ 3 Q) (hF : ContDiff ℝ 3 F) (hCov : ContDiff ℝ 3 Cov)
    (hQ₃ : ∀ φ xs, derivEntry 3 Q φ xs = 0)
    (hF₃ : DerivBound r 3 F L) (hCov₃ : DerivBound r 3 Cov A)
    (hErr : DerivBound r 3 (fun φ => D φ - (z * Q φ + F φ - z * Cov φ)) B) :
    DerivBound r 3 D (L + |z| * A + B) := by
  let Base (φ : TorusField N) := z * Q φ + F φ - z * Cov φ
  let Err (φ : TorusField N) := D φ - Base φ
  have hBase : ContDiff ℝ 3 Base :=
    ((contDiff_const.mul hQ).add hF).sub (contDiff_const.mul hCov)
  have he : D = fun φ => Base φ + Err φ := by funext φ; exact (add_sub_cancel _ _).symm
  have hQzero : DerivBound r 3 Q 0 := by
    intro φ xs
    rw [hQ₃, abs_zero, zero_mul]
  have hqf := zstep_jet_add (contDiff_const.mul hQ) hF (zstep_jet_mul hQ hQzero z) hF₃
  have hbase := zstep_jet_sub ((contDiff_const.mul hQ).add hF) (contDiff_const.mul hCov)
    hqf (zstep_jet_mul hCov hCov₃ z)
  have hadd := zstep_jet_add hBase (hD.sub hBase) hbase hErr
  rw [he]
  simpa only [mul_zero, zero_add] using hadd

end Phi44.Proofs
