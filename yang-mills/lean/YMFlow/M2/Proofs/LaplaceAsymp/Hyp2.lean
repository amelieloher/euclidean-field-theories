module

public import YMFlow.M2.Proofs.LaplaceAsymp.Hyp1
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Laplace.RQ10
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.SUChart.SUChart09

/-!
# The hypotheses of the Laplace estimate (2): the Taylor clause, with `y ∈ S_s` near the origin
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- Small Lie algebra elements exponentiate into the `absSU`-ball of radius `ε₁`. -/
theorem exists_delta_exp (hN : 1 ≤ N) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : Lie N, ‖X‖ < δ → absSU (expSU X) ≤ ε₁ := by
  have hc : ContinuousAt (fun X : Lie N => absSU (expSU X)) 0 :=
    (Lib.Misc.continuous_absSU.comp Lib.SUChart.continuous_expSU).continuousAt
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc ε₁ hε₁
  refine ⟨δ, hδ, fun X hX => ?_⟩
  have := h (x := X) (by rwa [dist_zero_right])
  rw [Lib.SUChart.expSU_zero', Lib.Critical.absSU_one hN, Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans this.le

/-- **The Taylor clause** of `LapHyp`, uniformly in `|B| ≤ r₀`. -/
theorem taylor_hyp (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (G : HaarChart N) (Lc : ℕ+) (n : ℕ) (hN : 1 ≤ N) {r₀ ε₁ : ℝ} (hr₀ : 0 ≤ r₀) (hε₁ : 0 < ε₁) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C₂ : ℝ, ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀) →
      ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ z : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N),
        s * (1 + ‖z‖) ≤ ρ → z ∈ regionSs K.b (K.fineSide Lc) N ε₁ s ∧
          |torusYs K W G s (emb z) B - ∑ j ∈ range (n + 1), s ^ j * torusYj K W G j (emb z) B| ≤
            C₂ * s ^ (n + 1) * (1 + ‖z‖) ^ (n + 3) := by
  obtain ⟨ρy, hρy, Cy, hCy, hT⟩ := ys_taylor K W G Lc n
  obtain ⟨δ, hδ, hexp⟩ := exists_delta_exp hN hε₁
  have hR : 1 ≤ 1 + r₀ := by linarith
  refine ⟨min (ρy / (1 + r₀)) (min (2 * ε₁) (δ / 2)), lt_min (by positivity) (lt_min (by positivity)
    (by positivity)), Cy * (1 + r₀) ^ (n + 3), fun B hB s hs0 hs1 z hz => ⟨fun f => ?_, ?_⟩⟩
  · have hz0 := norm_nonneg z
    have h1 : ‖s • Lib.SUChart.coordE (FreeT K.b (K.fineSide Lc)) N z f‖ ≤ s * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      exact mul_le_mul_of_nonneg_left (Lib.Laplace.norm_coordE_le z f) hs0.le
    have h2 : s * ‖z‖ < s * (1 + ‖z‖) := by nlinarith
    have h3 := hz.trans (min_le_right _ _)
    refine ⟨by linarith [min_le_left (2 * ε₁) (δ / 2)], hexp _ ?_⟩
    linarith [min_le_right (2 * ε₁) (δ / 2)]
  · have hBn : ‖B‖ ≤ r₀ := norm_le_of_forall hr₀ hB
    have hA := norm_emb_le (N := N) z
    have hz0 := norm_nonneg z
    have hle : 1 + ‖(emb z : Field (Torus (K.fineSide Lc)) (Lie N))‖ + ‖B‖ ≤ (1 + r₀) * (1 + ‖z‖) := by
      nlinarith
    have hsm : s * (‖(emb z : Field (Torus (K.fineSide Lc)) (Lie N))‖ + ‖B‖) ≤ ρy := by
      have h4 : s * (1 + ‖z‖) ≤ ρy / (1 + r₀) := hz.trans (min_le_left _ _)
      rw [le_div_iff₀ (by linarith)] at h4
      have h5 : ‖(emb z : Field (Torus (K.fineSide Lc)) (Lie N))‖ + ‖B‖ ≤ (1 + r₀) * (1 + ‖z‖) := by
        linarith
      calc s * (‖(emb z : Field (Torus (K.fineSide Lc)) (Lie N))‖ + ‖B‖) ≤
            s * ((1 + r₀) * (1 + ‖z‖)) := mul_le_mul_of_nonneg_left h5 hs0.le
        _ ≤ ρy := by linarith
    have h0 : 0 ≤ 1 + ‖(emb z : Field (Torus (K.fineSide Lc)) (Lie N))‖ + ‖B‖ := by positivity
    refine (hT s hs0 hs1 _ B hsm).trans ?_
    calc Cy * s ^ (n + 1) * (1 + ‖(emb z : Field (Torus (K.fineSide Lc)) (Lie N))‖ + ‖B‖) ^ (n + 3)
        ≤ Cy * s ^ (n + 1) * ((1 + r₀) * (1 + ‖z‖)) ^ (n + 3) := by gcongr
      _ = Cy * (1 + r₀) ^ (n + 3) * s ^ (n + 1) * (1 + ‖z‖) ^ (n + 3) := by rw [mul_pow]; ring

end YMFlow.M2.Proofs.LaplaceAsymp
