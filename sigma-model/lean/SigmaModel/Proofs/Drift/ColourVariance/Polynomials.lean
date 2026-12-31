module

public import SigmaModel.Proofs.Drift.ColourVariance.Green
public import SigmaModel.Proofs.Drift.ColourVariance.WickMoments
import Mathlib.Tactic.Ring

/-!
# Microscopic Wick polynomials

Finite polynomial representatives of the two factors at L2539–2540.
-/

public section

open Finset MeasureTheory MvPolynomial
open SigmaModel.Bg

namespace SigmaModel.DriftColourVariance

noncomputable section

variable {d s : ℕ} [NeZero s]

/-- The second Wick component as a polynomial in the field coordinates. -/
@[expose] def chaosTwo (d s : ℕ) [NeZero s] : MvPolynomial (Site s s × Fin d) ℝ :=
  ∑ k : Site s s × Site s s × Fin d,
    C ((-1 / 2 : ℝ) * quadraticMatrix d s k.1 k.2.1) *
      quadratic (driftMicroscopicCov d s) (k.1, k.2.2) (k.2.1, k.2.2)

/-- The fourth Wick component as a polynomial in the field coordinates. -/
@[expose] def chaosFour (d s : ℕ) [NeZero s] : MvPolynomial (Site s s × Fin d) ℝ :=
  ∑ k : Site s s × Site s s × Fin d × Fin d,
    C ((-1 / 8 : ℝ) * laplaceMatrix s k.1 k.2.1) *
      quartic (driftMicroscopicCov d s)
        (k.1, k.2.2.1) (k.1, k.2.2.1) (k.2.1, k.2.2.2) (k.2.1, k.2.2.2)

theorem sum_sites_colours {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (f : A × A × B → R) :
    (∑ k, f k) = ∑ x, ∑ y, ∑ a, f (x, y, a) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _

theorem eval_chaosTwo (hs : 3 ≤ s) (z : Site s s × Fin d → ℝ) :
    (chaosTwo d s).eval z = driftMicroChaos₂ z := by
  have hS := (microscopicCov_posSemidef d hs).isHermitian.isSymm
  have he (x y : Site s s) (a : Fin d) :
      (quadratic (driftMicroscopicCov d s) (x, a) (y, a)).eval z =
        Bg.wickMonomial (driftMicroscopicCov d s)
          (![ (x, a), (y, a)] : Fin 2 → _) univ z :=
    eval_quadratic _ hS (![ (x, a), (y, a)] : Fin 2 → _) z
  simp only [chaosTwo, map_sum, eval_mul, eval_C, sum_sites_colours, he, driftMicroChaos₂,
    quadraticMatrix_apply, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

theorem eval_chaosFour (hs : 3 ≤ s) (z : Site s s × Fin d → ℝ) :
    (chaosFour d s).eval z = driftMicroChaos₄ z := by
  have hS := (microscopicCov_posSemidef d hs).isHermitian.isSymm
  have he (x y : Site s s) (a b : Fin d) :
      (quartic (driftMicroscopicCov d s) (x, a) (x, a) (y, b) (y, b)).eval z =
        Bg.wickMonomial (driftMicroscopicCov d s)
          (![ (x, a), (x, a), (y, b), (y, b)] : Fin 4 → _) univ z :=
    eval_quartic _ hS (![ (x, a), (x, a), (y, b), (y, b)] : Fin 4 → _) z
  simp only [chaosFour, map_sum, eval_mul, eval_C, sum_sites_colours,
    Fintype.sum_prod_type (α₁ := Fin d) (α₂ := Fin d), he, driftMicroChaos₄, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end

end SigmaModel.DriftColourVariance
