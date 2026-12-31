module

public import SigmaModel.Proofs.Spin.Contraction.PointRows

/-!
# Polynomial control of the score at a realized point
L3456. The uniform first jet of the reduced potential is applied to
the translated tangent direction. A sufficiently large strength makes
this score smaller than one power of the noise.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

namespace PredictionPoint

variable {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
variable (P : PredictionPoint L r n S S')

theorem point_score_bound {B Babs Bjet : ℝ} {k : ℕ}
    (hrows : P.RowBounds B Babs) (hBabs : 0 ≤ Babs) (hBjet : 0 ≤ Bjet)
    (hσ : 0 < P.D.σ) (hg : 0 < spinNoise P.D.b)
    (hjet : ∀ z, ‖fderiv ℝ P.potential (z, P.coords)‖ ≤
      Bjet * spinNoise P.D.b ^ 2 * P.D.σ ^ k)
    (hsmall : Bjet * ((1 + Babs) * (32 * 4 ^ 20)) *
      (spinNoise P.D.b * P.D.σ ^ (k + 20)) ≤ 1)
    (u : S' → Amb n) (hu : SpinVelocity P.Y P.b' P.V u) (z : Src L r n) :
    |P.score u z| ≤ spinNoise P.D.b := by
  let H := (32 * 4 ^ 20 : ℝ) * P.D.σ ^ 20
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hd : ‖P.dir u‖ ≤ H := by
    apply (pi_norm_le_iff_of_nonneg hH).2
    intro j
    exact (PiLp.norm_apply_le (P.dirAt u j.1) j.2).trans (hrows.dirSup u hu j.1)
  have ht : ‖P.translated u‖ ≤ Babs * H := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hBabs hH)).2
    intro j
    exact (PiLp.norm_apply_le (P.translatedAt u j.1) j.2).trans
      ((hrows.translatedSup u hu j.1).trans_eq (by dsimp only [H]; ring))
  have hnorm : ‖(P.translated u, P.dir u)‖ ≤ (1 + Babs) * H := by
    change max ‖P.translated u‖ ‖P.dir u‖ ≤ _
    exact max_le ((ht.trans (by nlinarith only [hH])))
      (hd.trans (by nlinarith only [mul_nonneg hBabs hH]))
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ P.potential (z, P.coords)).le_opNorm _).trans ?_
  calc
    _ ≤ (Bjet * spinNoise P.D.b ^ 2 * P.D.σ ^ k) * ((1 + Babs) * H) :=
      mul_le_mul (hjet z) hnorm (norm_nonneg _) (by positivity)
    _ = spinNoise P.D.b * (Bjet * ((1 + Babs) * (32 * 4 ^ 20)) *
      (spinNoise P.D.b * P.D.σ ^ (k + 20))) := by
      dsimp only [H]
      rw [pow_add]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsmall hg.le).trans_eq (mul_one _)

end PredictionPoint

end SigmaModel.SpinContraction
