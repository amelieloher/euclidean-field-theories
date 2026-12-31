module

public import Phi44.Proofs.S12.Average.IncrementHessian
public import Phi44.Proofs.S12.Average.WeightCommute
import Phi44.Proofs.S12.Average.IncrementSymmetry
import Phi44.Proofs.S12.Average.RowSum
import Phi44.Proofs.S12.Average.Increments
import Phi44.Proofs.S1314.TwoGrad.FieldPairing

/-!
# Input sizes for each row of a response increment

The unweighted gradient and weighted Hessian from Steps 1–2 supply
the two sizes used by the row argument. The dimension-four factor at
zero momentum is applied to those sizes (paper line 4295).
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

public theorem increment_row_amplitudes (hD : FlowDomain.Stmt) {D : TunedSetup} {g : ℝ} (hg : 0 < g)
    (T : TunedFlow D g) (M : ℕ) (k : TorusSite (D.side M))
    (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ) (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ)
    (hF : IsResponseFamily (T.gibbs M) (wave k) (waveCoeff k) A Z G)
    (j : ℕ) {δ B C : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (_hC : 0 ≤ C) :
    let Ch := depthChain D.b D.Q M (T.lam M) g
    let v := scaleIncrement (fun j => G (D.ell j)) (fun _ => waveCoeff k) j
    let R := D.ell j
    let μ := Ch.extLaw 0
    sqNormField μ v ≤ ENNReal.ofReal ((B * δ) ^ 2) →
    ∀ U : TorusField (D.side M) → TorusSite (D.side M) → TorusSite (D.side M) → ℂ,
    (∀ x, IsWeakGrad μ (fun φ => v φ x) (fun φ y => U φ x y)) →
    sqNormField μ (fun φ (p : TorusSite (D.side M) × TorusSite (D.side M)) =>
      ((max (torusDist p.1 p.2 / R - 1) 0) ^ 4 : ℝ) * U φ p.1 p.2) ≤
      ENNReal.ofReal ((C * (δ / R)) ^ 2) →
    ∃ a : TorusSite (D.side M) → ℝ,
      (∀ x, 0 < a x ∧ (∫ φ, v φ x ∂μ) = 0 ∧ cubicNorm μ (fun φ => v φ x) ≤ a x ∧
        ∀ Ux : rowSpace Ch 0, (∀ φ y, Ux.1 φ y = U φ x y) →
        instantaneousRowNorm Ch 0 (spatialWeight Ch 0
          (fun y => max (torusDist x y / R - 1) 0 ^ 4) Ux) ≤ a x / R) ∧
      (∑ x, a x ^ 2) ≤ (Real.sqrt (3 * (B ^ 2 + C ^ 2 + 1)) * δ) ^ 2 ∧
      (k = 0 → ∀ x, a x ≤ Real.sqrt (3 * (B ^ 2 + C ^ 2 + 1)) * δ / (D.side M : ℝ) ^ 2) := by
  intro Ch v R μ hv U hU hW
  let W (φ : TorusField (D.side M)) (x y : TorusSite (D.side M)) :=
    ((max (torusDist x y / R - 1) 0) ^ 4 : ℝ) * U φ x y
  let s (x : TorusSite (D.side M)) := cubicNorm μ (fun φ => v φ x)
  let u (x : TorusSite (D.side M)) := cubicFieldNorm μ (fun φ y => W φ x y)
  let a (x : TorusSite (D.side M)) := s x + R * u x + δ / (D.side M : ℝ) ^ 2
  let K := Real.sqrt (3 * (B ^ 2 + C ^ 2 + 1))
  have hR : 0 < R := pow_pos (Nat.cast_pos.mpr D.b_pos) _
  have hWm (x y : TorusSite (D.side M)) : MemLp (fun φ => W φ x y) 2 μ := ((hU x).2.1 y).const_mul _
  have hs₀ : cubicFieldNorm μ v ≤ B * δ :=
    (Real.sqrt_le_sqrt (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv)).trans_eq (by
      rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (mul_nonneg hB hδ.le)])
  have hs : ∑ x, s x ^ 2 ≤ (B * δ) ^ 2 := by
    rw [← cubic_fieldNorm_sq_sum (fun x => (hU x).1)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs₀ _
  have hu : ∑ x, u x ^ 2 ≤ (C * (δ / R)) ^ 2 := by
    change (∑ x, cubicFieldNorm (T.gibbs M) (fun φ y => W φ x y) ^ 2) ≤ _
    rw [field_norm_sq_rows (μ := T.gibbs M) (F := W) hWm, cubic_fieldNorm_sq]
    exact (ENNReal.le_ofReal_iff_toReal_le (TwoGrad.sqNormField_ne_top (μ := T.gibbs M)
      (fun p : TorusSite (D.side M) × TorusSite (D.side M) => hWm p.1 p.2)) (sq_nonneg _)).mp hW
  obtain ⟨hbgt, htot⟩ := torus_row_budgets hR.le hδ (s := s) (u := u)
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) hs hu hR.ne'
  let : IsProbabilityMeasure (T.gibbs M) := (hD D.b D.Q M (T.lam M) g hg).1.isProbabilityMeasure
  have hr (j : ℕ) : 0 < D.ell j := pow_pos (Nat.cast_pos.mpr D.b_pos) _
  have hmean (x : TorusSite (D.side M)) : (∫ φ, v φ x ∂μ) = 0 := by
    cases j with
    | zero => exact (increment_mean_zero hF (hr 0) x).1
    | succ j => exact (increment_mean_zero hF (hr (j + 1)) x).2 _ (hr j)
  refine ⟨a, fun x => ⟨(hbgt x).1, hmean x, (hbgt x).2.1, ?_⟩, htot, ?_⟩
  · intro Ux hUx
    have hh : (spatialWeight Ch 0 (fun y => max (torusDist x y / R - 1) 0 ^ 4) Ux).1 =
        fun φ y => W φ x y := by
      funext φ y
      have hy : levelEmbed (N := D.side M) 1 (y : TorusSite (D.side M)) = y := levelEmbed_one y
      change ((max (torusDist x (levelEmbed (N := D.side M) 1 (y : TorusSite (D.side M))) / R - 1) 0 ^ 4 : ℝ) : ℂ) *
        Ux.1 φ y = W φ x y
      exact congrArg₂ (fun d v : ℂ => d * v)
        (congrArg (fun z => ((max (torusDist x z / R - 1) 0 ^ 4 : ℝ) : ℂ)) hy) (hUx φ y)
    change cubicFieldNorm μ _ ≤ _
    rw [hh]
    exact (hbgt x).2.2
  · intro hk x
    subst k
    have heq (x y : TorusSite (D.side M)) : a x = a y := by
      have hh := increment_zero_row_symmetry hD (T.lam M) g hg hF D.ell hr j U hU x y
      have h₁ : s x = s y := by
        apply congrArg (fun z : ℝ≥0∞ => Real.sqrt z.toReal)
        exact hh.1
      have h₂ : u x = u y := by
        exact congrArg (fun z : ℝ≥0∞ => Real.sqrt z.toReal)
          (hh.2 fun d => ((max (d / R - 1) 0 ^ 4 : ℝ) : ℂ))
      dsimp only [a]
      rw [h₁, h₂]
    exact constant_torus_row_le (fun z => (hbgt z).1.le) (mul_nonneg (Real.sqrt_nonneg _) hδ.le) htot heq x

end Phi44.Proofs.Average
