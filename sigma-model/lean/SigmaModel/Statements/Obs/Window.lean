module

public import SigmaModel.Defs.Obs.Tangent
public import SigmaModel.Statements.Bg.Kernels.Basic

/-!
# Covariance windows (paper, L1156-L1202)

l.obs.window. `V` is the plane or a torus, `E` the free set, `A` the precision on all of `V`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

/-- The hypotheses on the precision `A_0` in l.obs.window (L1165). -/
structure IsWindowPrecision {V : Type} (A d : V → V → ℝ) (c B a₀ r : ℝ) : Prop where
  /-- symmetric -/
  symm : ∀ x y, A x y = A y x
  /-- coercive -/
  coercive : ∀ (S : Finset V) (f : V → ℝ), c * ∑ x ∈ S, f x ^ 2 ≤ ∑ x ∈ S, ∑ y ∈ S,
      f x * A x y * f y
  /-- range -/
  range : ∀ x y, A x y ≠ 0 → d x y ≤ r
  /-- exponential sums -/
  bound : Bg.KernelBound d a₀ A B B

/-- **Bounds of the windows** (l.obs.window/covariance, L1164-L1168, proof L1177-L1189, L1199). `a`
is the rate of L1167 and `c`, `C₁`, `r₀` depend on `c_*, C_*, a_0` and the growth `K` of balls only.
The case `v = 0` gives the bound `‖A𝖢 - I‖_{2a} ≤ C₁ e^{-cr}` of L1247. The last conclusion is `cI ≤
𝖢 ≤ C₁I`. Uses `Bg.SymmetricCombesThomas`. -/
def WindowBounds.Stmt : Prop :=
  ∀ cs Cs a₀ K : ℝ, 0 < cs → 0 < Cs → 0 < a₀ → 0 < K → ∃ a c C₁ r₀ : ℝ, 0 < a ∧ 0 < c ∧ 0 < C₁ ∧
    ∀ (V : Type) [DecidableEq V] (A d : V → V → ℝ) (r : ℝ), IsSiteDist d K → r₀ ≤ r →
      IsWindowPrecision A d cs Cs a₀ r → ∀ E : Finset V,
        (∀ v : ℝ, 0 ≤ v →
          Bg.KernelBound d (2 * a) (windowCov A d E r v) (C₁ / (1 + v)) (C₁ / (1 + v)) ∧
          Bg.KernelBound d (2 * a) (windowDefect A d E r v) (C₁ * Real.exp (-c * r) / (1 + v))
            (C₁ * Real.exp (-c * r) / (1 + v))) ∧
        ∀ f : V → ℝ, let q := ∑ x ∈ E, ∑ y ∈ E, f x * windowCov A d E r 0 x y * f y
          c * ∑ x ∈ E, f x ^ 2 ≤ q ∧ q ≤ C₁ * ∑ x ∈ E, f x ^ 2

/-- **The logarithm of the determinant as a sum of local terms** (l.obs.window/logdet, L1169-L1175,
proof L1190-L1199). The determinant is that of `𝖢 = 𝖢_0` on `E`; for `E = ∅` all terms are zero
(L1202). The absolute sums per starting site at order `j + 1`, with the integration, are at most
`e^{-cr(j+1)}`; this gives the convergence of all sums. Uses `WindowBounds`, `Bg.LogDetSeries`,
`Bg.LogResolvent`. -/
def WindowLogDet.Stmt : Prop :=
  ∀ cs Cs a₀ K : ℝ, 0 < cs → 0 < Cs → 0 < a₀ → 0 < K → ∃ c r₀ : ℝ, 0 < c ∧
    ∀ (V : Type) [DecidableEq V] (A d : V → V → ℝ) (r : ℝ), IsSiteDist d K → r₀ ≤ r →
      IsWindowPrecision A d cs Cs a₀ r → ∀ E : Finset V,
        let one := fun x y : V => if x = y then (1 : ℝ) else 0
        let absK := fun (B : V → V → ℝ) x y => |B x y|
        let C := windowCov A d E r
        let U := windowDefect A d E r
        (∀ x ∈ E, ∀ j : ℕ,
          walkDiag E one (absK (U 0)) (j + 1) x ≤ Real.exp (-c * r * (j + 1)) ∧
          IntegrableOn (fun v => walkDiag E (absK (C v)) (absK (U v)) (j + 1) x) (Set.Ioi 0) ∧
          ∫ v in Set.Ioi (0 : ℝ), walkDiag E (absK (C v)) (absK (U v)) (j + 1) x ≤
            Real.exp (-c * r * (j + 1))) ∧
        (∀ x ∈ E, IntegrableOn (fun v => windowInv A d E r v x x - (1 + v)⁻¹) (Set.Ioi 0)) ∧
        0 < (Matrix.of fun x y : E => C 0 x y).det ∧
        Real.log (Matrix.of fun x y : E => C 0 x y).det = ∑ x ∈ E, (windowLog A d E r x +
          ∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) * walkDiag E one (U 0) (j + 1) x +
          ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ), walkDiag E (C v) (fun x y => -U v x y) (j + 1) x)

/-- **The windows test membership locally** (L1174-L1175, L1198): entries have range `r` and `2r`,
and depend on the free set only through its points within `2r` of the two indices. Along a walk this
is the bound `3r`. No smallness of `r` is needed. -/
def WindowLocal.Stmt : Prop :=
  ∀ (V : Type) [DecidableEq V] (A d : V → V → ℝ) (cs Cs a₀ K r v : ℝ), IsSiteDist d K → 0 ≤ r →
    0 < cs → 0 ≤ v → IsWindowPrecision A d cs Cs a₀ r → ∀ E E' : Finset V,
      (∀ y x, windowCov A d E r v y x ≠ 0 → d y x ≤ r) ∧ (∀ y x, windowDefect A d E r v y x ≠ 0 →
          d y x ≤ 2 * r) ∧
      ∀ y x, (∀ z, d z y ≤ 2 * r ∨ d z x ≤ 2 * r → (z ∈ E ↔ z ∈ E')) →
        windowCov A d E r v y x = windowCov A d E' r v y x ∧
        windowDefect A d E r v y x = windowDefect A d E' r v y x ∧
        (x ∈ E → windowLog A d E r x = windowLog A d E' r x)

end SigmaModel
