module

public import Phi44.Proofs.S1314.Cubic.GradientEnergy
public import Phi44.Proofs.S1314.Cubic.ReferenceKernel
public import Phi44.Proofs.S1314.Cubic.ReferenceDensity
public import Phi44.Statements.S1011.TunedEnergies

/-!
# Comparing the localized gradient energies

The rescaled local derivative is the same function of the level field
for the two laws. The chain comparison applied to its star bound gives
the error in paper line 4819.
-/

open Matrix MeasureTheory
open scoped Matrix ENNReal

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- A comparison on local star-bounded observables transfers to the
two full gradient energies of a localized Wick tensor. -/
public theorem cubic_local_gradient_comparison
    (C : Matrix (TorusSite N) (TorusSite N) ℝ)
    (K : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    (hC : ∀ i j a, C (i + a) (j + a) = C i j)
    (hTr : ∀ i j k a, K (i + a, j + a, k + a) = K (i, j, k))
    (μ μ₀ : Measure (TorusField N))
    (hμ : ∀ a (F : TorusField N → ℝ), (∫ φ, F (fun i => φ (i + a)) ∂μ) = ∫ φ, F φ ∂μ)
    (hμ₀ : ∀ a (F : TorusField N → ℝ), (∫ φ, F (fun i => φ (i + a)) ∂μ₀) = ∫ φ, F φ ∂μ₀)
    {r B V d : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hV : 0 ≤ V) (hd : 0 ≤ d)
    (hK : ∀ p, |K p| ≤ B / (N : ℝ) ^ 2 * Real.exp (-r * cubicRelativeWeight p))
    (hCov : ∀ i j, |C i j| ≤ V)
    (hcmp : ∀ (F : TorusField N → ℝ) (f : TorusSite N → TorusSite N → ℝ), IsStarBound F f →
      |(∫ φ, F φ ∂μ) - ∫ φ, F φ ∂μ₀| ≤ d * starSum f)
    (hG : ∀ i, MemLp (fun φ => (sitePartial i (cubicWickTensor C K) φ : ℂ)) 2 μ)
    (hG₀ : ∀ i, MemLp (fun φ => (sitePartial i (cubicWickTensor C K) φ : ℂ)) 2 μ₀) :
    let G (φ : TorusField N) (i : TorusSite N) : ℂ := sitePartial i (cubicWickTensor C K) φ
    |(sqNormField μ G).toReal - (sqNormField μ₀ G).toReal| ≤
      d * (36 * B ^ 2 * (1 + V) * (coerciveExpMass r) ^ 4) := by
  intro G
  let F (φ : TorusField N) := ((N : ℝ) ^ 2 * sitePartial 0 (cubicWickTensor C K) φ) ^ 2
  obtain ⟨f, hf, hb⟩ := cubic_localized_gradient_star C K h₁ h₂ hr hB hV hK hCov 0
  rw [cubic_gradientEnergy_local C K h₁ h₂ hC hTr μ hμ hG,
    cubic_gradientEnergy_local C K h₁ h₂ hC hTr μ₀ hμ₀ hG₀]
  exact (hcmp F f hf).trans (mul_le_mul_of_nonneg_left hb hd)

end Phi44.Proofs
