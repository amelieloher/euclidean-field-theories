module

public import Phi44.Proofs.P1.OU.BackwardHeatUniform
public import Phi44.Proofs.P1.OU.SlowBracketContinuity
import Phi44.Proofs.P1.OU.RealBracketComparison

/-!
# Uniform bracket modulus along a heat piece

A bounded rate and coefficient budget give a uniform time modulus
for the real slow bracket, in the Gibbs L¹ norm.
-/

open Filter MeasureTheory Set

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- At fixed radius, the real bracket along a closed heat piece
is Lipschitz in the Gibbs L¹ norm with the given coefficient budget. -/
public theorem ou_heat_piece_real_bracket_modulus
    (hEx : ResponseFamily.ExistsUnique.Stmt) (hId : ResponseIdentities.Stmt)
    (hB : TorusSectorResponseBridge.Stmt) (hH : HResolventExistsUnique.Stmt)
    (mass g R : ℝ) (hg : 0 < g) {r : ℝ} (hr : 0 < r)
    (A : TorusSite L → ℝ → ℝ) (Z : TorusSite L → ℝ → TorusField L → ℂ)
    (G : TorusSite L → ℝ → TorusField L → TorusSite L → ℂ)
    (hF : ∀ j, IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) (A j) (Z j) (G j))
    (hα : ∀ j, 1 ≤ responseCoeff (torusGibbs L mass g) (wave j) (Z j r))
    (K : ℕ) (t : ℕ → ℝ) (ht : Monotone t) (d : TorusSite L → ℝ) {D Q : ℝ}
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hd : ∀ i, d i ∈ Icc 0 D)
    (c : ℕ → TorusSite L → ℂ)
    (hBudget : R ^ 2 * K * ∑ j ∈ Finset.range K, ∑ i, ‖c j i‖ ^ 2 ≤ Q ^ 2)
    (k : ℕ) {u v : ℝ} (hu : u ≤ t (k + 1)) (hv : v ≤ t (k + 1)) :
    let μ := torusGibbs L mass g
    let a := fun s i => ouHeatPiece t K (d i) (fun j => c j i) k s
    let U := fun s => ouScaledSlowGrad μ (a s) R (fun j => Z j r) (fun j => G j r)
    (∫ ψ, |(∑ x, (U u ψ x).re ^ 2) - ∑ x, (U v ψ x).re ^ 2| ∂μ) ≤ 2 * D * Q ^ 2 * |u - v| := by
  intro μ a U
  have he (s : ℝ) (hs : s ≤ t (k + 1)) : R ^ 2 * ∑ i, ‖a s i‖ ^ 2 ≤ Q ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (ou_heat_piece_budget Finset.univ K t ht d
      (fun i _ => (hd i).1) c k hs) (sq_nonneg R)).trans ?_
    simpa only [mul_assoc] using hBudget
  have hDiff : R ^ 2 * ∑ i, ‖(a u - a v) i‖ ^ 2 ≤ (D * |u - v| * Q) ^ 2 := by
    have hh := ou_heat_piece_difference_budget Finset.univ K t ht d hD (fun i _ => hd i) c k hu hv
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg R)).trans ?_
    calc
      _ = (D * |u - v|) ^ 2 * (R ^ 2 * K * ∑ j ∈ Finset.range K, ∑ i, ‖c j i‖ ^ 2) := by ring
      _ ≤ (D * |u - v|) ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_left hBudget (sq_nonneg _)
      _ = _ := by ring
  have hEu := (Real.sqrt_le_sqrt (he u hu)).trans_eq (Real.sqrt_sq hQ)
  have hEv := (Real.sqrt_le_sqrt (he v hv)).trans_eq (Real.sqrt_sq hQ)
  have hDv := (Real.sqrt_le_sqrt hDiff).trans_eq (Real.sqrt_sq (by positivity))
  have hCmp := ou_real_slow_bracket_modulus hEx hId hB hH mass g R hg hr (a u) (a v) A Z G hF hα
  exact hCmp.trans ((mul_le_mul hDv (add_le_add hEu hEv) (by positivity) (by positivity)).trans_eq (by ring))

end Phi44.Proofs
