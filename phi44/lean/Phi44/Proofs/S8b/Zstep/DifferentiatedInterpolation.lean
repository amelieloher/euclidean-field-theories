module

public import Phi44.Statements.S8a.Interp
import Phi44.Proofs.S8b.Zstep.Interpolation
import Phi44.Proofs.S8b.Zstep.InterpolationJets
import Phi44.Proofs.S8b.Zstep.JetAlgebra

/-! # Applying the cumulant bounds in the differentiated interpolation -/

open MeasureTheory
open scoped ContDiff Interval

namespace Phi44.Proofs

variable {N P : ℕ} [NeZero N] [NeZero P]

/-- At fixed scale, the two nonleading covariances and the integrated
third cumulant control the error in the expansion (paper lines 2223–2227). -/
public theorem zstep_differentiated_interpolation
    {μ : ℝ → TorusField P → Measure (TorusField N)}
    {D Q F V₄ V : TorusField N → ℝ} {D' : TorusField P → ℝ}
    {z q ρ C LD LQ LF L₄ LV LR : ℝ}
    (hD : ContDiff ℝ 2 D) (hQ : ContDiff ℝ 2 Q) (hF : ContDiff ℝ 2 F)
    (hV₄ : ContDiff ℝ 2 V₄) (hV : ContDiff ℝ 2 V)
    (hEqD : ∀ φ, D φ = z * Q φ + F φ)
    (hD' : ContDiff ℝ 3 D')
    (hMeanD : ∀ φ, q * D' φ = ∫ ψ, D ψ ∂μ 1 φ)
    (hMeanQ : ContDiff ℝ 3 (fun φ => ∫ ψ, Q ψ ∂μ 0 φ))
    (hMeanF : ContDiff ℝ 3 (fun φ => ∫ ψ, F ψ ∂μ 0 φ))
    (hInt : ∀ φ, IntervalIntegrable (fun u => (1 - u) * jointCumulant (μ u φ) ![D, V, V]) volume 0 1)
    (hInterp : ∀ φ, ∫ ψ, D ψ ∂μ 1 φ = (∫ ψ, D ψ ∂μ 0 φ) - jointCumulant (μ 0 φ) ![D, V] +
      ∫ u in (0 : ℝ)..1, (1 - u) * jointCumulant (μ u φ) ![D, V, V])
    (hDj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j D LD)
    (hQj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j Q LQ)
    (hFj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j F LF)
    (hV₄j : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j V₄ L₄)
    (hVj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j V LV)
    (hRj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j (fun φ => V φ - V₄ φ) LR)
    (hC : 0 ≤ C) (hLD : 0 ≤ LD) (hLV : 0 ≤ LV)
    (hPair : ∀ (X Y : TorusField N → ℝ) (A B : ℝ),
      ContDiff ℝ 2 X → ContDiff ℝ 2 Y →
      (∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j X A) →
      (∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j Y B) →
      (∀ φ, HasJointMoments (μ 0 φ) ![X, Y]) ∧ ContDiff ℝ 3 (fun φ => jointCumulant (μ 0 φ) ![X, Y]) ∧
        ∀ j, 1 ≤ j → j ≤ 3 → DerivBound (2 * ρ) j (fun φ => jointCumulant (μ 0 φ) ![X, Y]) (C * (A * B)))
    (hTriple : ∀ (X Y Z : TorusField N → ℝ) (A B L : ℝ),
      ContDiff ℝ 2 X → ContDiff ℝ 2 Y → ContDiff ℝ 2 Z →
      (∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j X A) →
      (∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j Y B) →
      (∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j Z L) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 3 (fun φ => jointCumulant (μ u φ) ![X, Y, Z]) ∧
        ∀ j, 1 ≤ j → j ≤ 3 →
          DerivBound (2 * ρ) j (fun φ => jointCumulant (μ u φ) ![X, Y, Z]) (C * (A * B * L))) :
    let Cov (φ : TorusField P) := jointCumulant (μ 0 φ) ![Q, V₄]
    let Err (φ : TorusField P) := q * D' φ - (z * (∫ ψ, Q ψ ∂μ 0 φ) + (∫ ψ, F ψ ∂μ 0 φ) - z * Cov φ)
    ContDiff ℝ 3 Cov ∧ ContDiff ℝ 3 Err ∧
      ∀ j, 1 ≤ j → j ≤ 3 →
        DerivBound (2 * ρ) j Cov (C * (LQ * L₄)) ∧
        DerivBound (2 * ρ) j Err (C * (LD * LV * LV) + |z| * (C * (LQ * LR)) + C * (LF * LV)) := by
  dsimp only
  let R (φ : TorusField N) := V φ - V₄ φ
  let EQ (φ : TorusField P) := ∫ ψ, Q ψ ∂μ 0 φ
  let EF (φ : TorusField P) := ∫ ψ, F ψ ∂μ 0 φ
  let Cov (φ : TorusField P) := jointCumulant (μ 0 φ) ![Q, V₄]
  let CR (φ : TorusField P) := jointCumulant (μ 0 φ) ![Q, R]
  let CF (φ : TorusField P) := jointCumulant (μ 0 φ) ![F, V]
  let Cum (u : ℝ) (φ : TorusField P) := jointCumulant (μ u φ) ![D, V, V]
  obtain ⟨hCQm, hCQsm, hCQb⟩ := hPair Q V₄ LQ L₄ hQ hV₄ hQj hV₄j
  obtain ⟨hCRm, hCRsm, hCRb⟩ := hPair Q R LQ LR hQ (hV.sub hV₄) hQj hRj
  obtain ⟨hCFm, hCFsm, hCFb⟩ := hPair F V LF LV hF hV hFj hVj
  have hCums := hTriple D V V LD LV LV hD hV hV hDj hVj hVj
  have hExp (φ : TorusField P) :
      q * D' φ = z * EQ φ + EF φ - z * Cov φ +
        ((∫ u in (0 : ℝ)..1, (1 - u) * Cum u φ) - z * CR φ - CF φ) := by
    rw [hMeanD]
    exact zstep_interpolation_expand (μ := fun u => μ u φ) z hEqD
      (fun ψ => (add_sub_cancel _ _).symm) (hCQm φ) (hCRm φ) (hCFm φ) (hInterp φ)
  have hc : ContDiff ℝ 3 (fun φ => q * D' φ) := contDiff_const.mul hD'
  have he := zstep_interpolation_error_jets hc hMeanQ hMeanF hCQsm hCRsm hCFsm
    (fun u hu => (hCums u hu).1) hInt hExp (by positivity)
    (fun j hj hj' u hu => (hCums u hu).2 j hj hj') hCRb hCFb
  exact ⟨hCQsm, hc.sub (((contDiff_const.mul hMeanQ).add hMeanF).sub (contDiff_const.mul hCQsm)),
    fun j hj hj' => ⟨hCQb j hj hj', he j hj hj'⟩⟩

end Phi44.Proofs
