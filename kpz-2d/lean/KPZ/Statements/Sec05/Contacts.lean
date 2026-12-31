module

public import KPZ.Statements.Sec05.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Lemma 5.7: two contacts at once

Uses Proposition 5.4: in the proof of Lemma 5.7, `χ` is smooth, `Δχ = -wχ`, and
`|z| |∇ log χ| ≤ 1/4` for small `u`; all follow from `IsDiskProfile`, see its docstring.

Used in Step 2 of the proof of Proposition 5.13, with `k = 2n - 2`, `i = 2` centres of diffusion
`1/4`, at radius `2D`, after time `T`.

Pure analysis: no noise, no flow.
-/

@[expose] public noncomputable section

open MeasureTheory Laplacian
open scoped ENNReal

namespace KPZ

/-- The parabolic cylinder `𝒬_r = (-r², 0] × ∏_{j<k} B_r(y⁰_j) × B_r(0) × B_r(0)`, as a set of
points `(t, (y, z, z'))`. Lemma 5.7. -/
def contactCylinder {k : ℕ} (r : ℝ) (y₀ : Fin k → Plane) :
    Set (ℝ × (Fin k → Plane) × Plane × Plane) :=
  Set.Ioc (-r ^ 2) 0 ×ˢ ((Set.univ.pi fun j => Metric.ball (y₀ j) r) ×ˢ
    (Metric.ball (0 : Plane) r ×ˢ Metric.ball (0 : Plane) r))

/-- The spatial part `∏_{j<k} B_r(y⁰_j) × B_r(0) × B_r(0)` of `𝒬_r` (an open set). -/
def contactBalls {k : ℕ} (r : ℝ) (y₀ : Fin k → Plane) : Set ((Fin k → Plane) × Plane × Plane) :=
  (Set.univ.pi fun j => Metric.ball (y₀ j) r) ×ˢ
    (Metric.ball (0 : Plane) r ×ˢ Metric.ball (0 : Plane) r)

/-- The operator of Lemma 5.7 applied to `G` at `(t, (y, z, z'))`:
`¼ ∑_{j<i} Δ_{y_j} G + ½ ∑_{i≤j<k} Δ_{y_j} G + Δ_z G + Δ_{z'} G + (w(z) + w(z')) G`,
`w = vρ_d` not periodised. Each `Δ_{y_j}` is the Laplacian of the restriction of `G` to the
`j`-th plane. Positions are numbered from `0`, so the paper's `j ≤ i` (from `1`) is `j < i`. -/
def contactOperator (η : Mollifier) (d v : ℝ) {k : ℕ} (i : ℕ)
    (G : ℝ × (Fin k → Plane) × Plane × Plane → ℝ) (t : ℝ) (p : (Fin k → Plane) × Plane × Plane) :
    ℝ :=
  (∑ j : Fin k, (if (j : ℕ) < i then (1 / 4 : ℝ) else 1 / 2) *
      Δ (fun y : Plane => G (t, Function.update p.1 j y, p.2.1, p.2.2)) (p.1 j)) +
    Δ (fun z : Plane => G (t, p.1, z, p.2.2)) p.2.1 +
    Δ (fun z' : Plane => G (t, p.1, p.2.1, z')) p.2.2 +
    (pairPotential η d v p.2.1 + pairPotential η d v p.2.2) * G (t, p)

/-- **Lemma 5.7** (Two contacts at once).

"For every `k ≥ 0` there are `u₀, ω > 0` and `C`, depending only on `k` and `η`, such that the
following holds whenever `u ≤ u₀`. Let `0 < s ≤ r ≤ 1/16`, `0 ≤ i ≤ k` and `y⁰ ∈ (ℝ²)^k`, let
`𝒬_r = (-r², 0] × ∏_{j≤k} B_r(y⁰_j) × B_r(0) × B_r(0)`, and define `𝒬_s` likewise. If
`G(t, y, z, z')` is a bounded classical solution of
`∂_t G = (¼ ∑_{j≤i} Δ_{y_j} + ½ ∑_{i<j≤k} Δ_{y_j} + Δ_z + Δ_{z'} + w(z) + w(z')) G` in `𝒬_r`,
with `w` not periodised, then `U = G/(χ(z)χ(z'))` satisfies `osc_{𝒬_s} U ≤ C (s/r)^ω osc_{𝒬_r} U`."

Differences of form:
* `u = u_R` in the weak range (`WeakCoupling η u₀ d v`). `χ` is the minimiser of Proposition 5.4 at
  the same `d, v`, given through `IsDiskProfile` (which determines it on the unit disk;
  `DiskProblem.Stmt` provides it).
* "Bounded classical solution in `𝒬_r`": `G` is bounded and continuous on `𝒬_r` (which contains
  its top `t = 0`); for each `t ∈ (-r², 0)` it is `C²` in the open set of positions; and for
  `-r² < t < 0` the time derivative exists and equals the operator (`contactOperator`). The
  equation is not required at the top time `t = 0`, which is weaker than a classical solution
  on `(-r², 0]`, so the statement is stronger.
* The oscillation is the diameter of the image (`Metric.diam`), which is `sup - inf` for bounded
  subsets of `ℝ`; `U` is bounded on `𝒬_r` because `G` is and `χ ≥ 1` there. -/
def TwoContacts.Stmt : Prop :=
  ∀ η : Mollifier, ∀ k : ℕ, ∃ u₀ ω C : ℝ, 0 < u₀ ∧ 0 < ω ∧
    ∀ d v : ℝ, WeakCoupling η u₀ d v → ∀ χ : Plane → ℝ, IsDiskProfile η d v χ →
    ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ 1 / 16 → ∀ i : ℕ, i ≤ k → ∀ y₀ : Fin k → Plane,
    ∀ G : ℝ × (Fin k → Plane) × Plane × Plane → ℝ,
      Bornology.IsBounded (G '' contactCylinder r y₀) →
      ContinuousOn G (contactCylinder r y₀) →
      (∀ t ∈ Set.Ioo (-r ^ 2) 0, ContDiffOn ℝ 2 (fun p => G (t, p)) (contactBalls r y₀)) →
      (∀ t ∈ Set.Ioo (-r ^ 2) 0, ∀ p ∈ contactBalls r y₀,
        HasDerivAt (fun t' => G (t', p)) (contactOperator η d v i G t p) t) →
      let U := fun q : ℝ × (Fin k → Plane) × Plane × Plane => G q / (χ q.2.2.1 * χ q.2.2.2)
      Metric.diam (U '' contactCylinder s y₀) ≤
        C * (s / r) ^ ω * Metric.diam (U '' contactCylinder r y₀)

end KPZ
