module

public import SigmaModel.Proofs.Spin.Source.SharpRows
public import SigmaModel.Proofs.Spin.Contraction.PointLaw

/-!
# Selected rows on the actual prediction point
L3479–L3494. Push the restored input row to the fine auxiliary torus,
preserving its exponential mass and the entire normalized harmonic test.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction

/-- The pushed input row gives both the selected harmonic and any weighted
linear readout on the lifted auxiliary chart. -/
theorem point_input_row {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (hx : P.x.1 = P.o)
    (p : Lattice → ℝ) {c C : ℝ} (hc : 0 < c)
    (hp : StarLe c P.o p C) (hm : HasSum p 1) :
    let T := (spinAux L r).per 0
    ∃ q : (spinAux L r).Grp 0 → ℝ,
      (∑ y, q y) = 1 ∧
      (∑ y, Real.exp (c * T.dist (P.inLabel P.x) y) * |q y|) ≤ 1 + 2 * C ∧
      (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (f : (spinAux L r).Grp 0 → E),
        (∑ y, q y • f y) = ∑ x : S, spinSharp P.x r p x • f (P.inLabel x)) ∧
      ∀ (l : ℕ) (z : Src L r n),
        spinLinear (n := n) l (spinSharp P.x r p) (ambientConfig (P.q z)) =
          spinLinear l q (ambientConfig (spinChartReadAmbient P.pole
            (spinNoise P.D.b) P.D.σ z)) := by
  intro T
  have hbudget := sharp_exponential_mass (r := (r : ℝ)) P.x hc (by rwa [hx]) hm
  have hd (y : S) : c * T.dist (P.inLabel P.x) (P.inLabel y) ≤
      c * euclNorm (y.1 - P.x.1) := by
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    unfold PredictionPoint.inLabel
    rw [hx]
    exact inputLabel_dist_le P.grid P.o y.1
  obtain ⟨q, hqmass, hqbudget, hread⟩ := finite_row_pushforward (spinSharp P.x r p)
    P.inLabel (fun y => euclNorm (y.1 - P.x.1)) (T.dist (P.inLabel P.x))
    c (1 + 2 * C) hd hbudget
  refine ⟨q, hqmass.trans (SpinLinearBounds.sharp_mass P.x r hm), hqbudget, hread, ?_⟩
  intro l z
  unfold spinLinear
  rw [hread (ambientConfig (spinChartReadAmbient P.pole (spinNoise P.D.b) P.D.σ z))]
  rfl

end SigmaModel.SpinSource
