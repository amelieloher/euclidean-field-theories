module

public import KPZ.Statements.Sec05.Contacts

/-!
# Paper 1, Lemma 5.7: two close pairs, with any constants `a_j ∈ [1/4, 1/2]`

Paper 1 (`paper-weak/sections/05-twopoint.tex:462-468`, `l.contacts`) states the oscillation decay
of Lemma 5.7 of the original paper (`KPZ.TwoContacts.Stmt`) for the operator
`∑_j a_j Δ_{y_j} + Δ_z + Δ_{z'} + w(z) + w(z')` with any constants `1/4 ≤ a_j ≤ 1/2`, where the combined paper
has `a_j = 1/4` for the first `i` positions and `1/2` for the others. The paper-1 statement is
therefore stronger; it is proved here from the one in the original paper by rescaling each `y_j` by
`√(2 a_j) ∈ [1/√2, 1]`.

The weak range "`u ≤ u⋆`" is encoded as `KPZ.WeakCoupling η u⋆ d v` with
`u = referenceCoupling η d v`, the disk-problem value; paper 1's `u_R` of (e.u) is the same number
in the weak range, and the printed hypothesis implies `KPZ.WeakCoupling` once `u⋆ ≤ v₁`
(`KPZ.Weak.weakCoupling_of_runningCoupling`, the bridge Theorems A and B of paper 1 use).
-/

@[expose] public noncomputable section

open Laplacian

namespace KPZ.Weak

/-- The operator of paper-1 Lemma 5.7 applied to `G` at `(t, (y, z, z'))`:
`∑_j a_j Δ_{y_j} G + Δ_z G + Δ_{z'} G + (w(z) + w(z')) G`, with `w = vρ_d` not periodised
(`paper-weak/sections/05-twopoint.tex:465`). Each `Δ_{y_j}` is the Laplacian of the restriction of
`G` to the `j`-th plane, as in `KPZ.contactOperator`. -/
def contactOperatorRates (η : Mollifier) (d v : ℝ) {k : ℕ} (a : Fin k → ℝ)
    (G : ℝ × (Fin k → Plane) × Plane × Plane → ℝ) (t : ℝ) (p : (Fin k → Plane) × Plane × Plane) :
    ℝ :=
  (∑ j : Fin k, a j * Δ (fun y : Plane => G (t, Function.update p.1 j y, p.2.1, p.2.2)) (p.1 j)) +
    Δ (fun z : Plane => G (t, p.1, z, p.2.2)) p.2.1 +
    Δ (fun z' : Plane => G (t, p.1, p.2.1, z')) p.2.2 +
    (pairPotential η d v p.2.1 + pairPotential η d v p.2.2) * G (t, p)

/-- **Lemma 5.7 of paper 1** (`l.contacts`, `paper-weak/sections/05-twopoint.tex:462-468`), "Two
close pairs".

"For every `ℓ ≥ 0` there are `u⋆, θ > 0` and `C`, depending only on `ℓ` and `ρ`, such that the
following holds for `u ≤ u⋆`. Let `0 < δ ≤ ϱ ≤ 1/16`, `y⁰ ∈ (ℝ²)^ℓ` and `1/4 ≤ a_j ≤ 1/2`, and let
`G(t, y, z, z')` be a bounded classical solution of
`∂_t G = (∑_{j=1}^ℓ a_j Δ_{y_j} + Δ_z + Δ_{z'} + w(z) + w(z')) G` in `𝒬_ϱ`. Then
`U = G/(χ(z)χ(z'))` satisfies `osc_{𝒬_δ} U ≤ C (δ/ϱ)^θ osc_{𝒬_ϱ} U`."

Lean form, as in `KPZ.TwoContacts.Stmt` (whose docstring explains each clause): `ℓ` is `k`;
`u = u_R` in the weak range is `KPZ.WeakCoupling η u⋆ d v`; `χ` is given through
`KPZ.IsDiskProfile`; the cylinder `𝒬_ϱ` is `KPZ.contactCylinder ϱ y⁰`; "bounded classical
solution" is boundedness and continuity on `𝒬_ϱ`, `C²` in space at each time `-ϱ² < t < 0`, and
the equation at those times; the oscillation is `Metric.diam` of the image. -/
def TwoClosePairs.Stmt : Prop :=
  ∀ η : Mollifier, ∀ k : ℕ, ∃ uStar θ C : ℝ, 0 < uStar ∧ 0 < θ ∧
    ∀ d v : ℝ, WeakCoupling η uStar d v → ∀ χ : Plane → ℝ, IsDiskProfile η d v χ →
    ∀ δ ϱ : ℝ, 0 < δ → δ ≤ ϱ → ϱ ≤ 1 / 16 → ∀ y₀ : Fin k → Plane, ∀ a : Fin k → ℝ,
    (∀ j, 1 / 4 ≤ a j ∧ a j ≤ 1 / 2) →
    ∀ G : ℝ × (Fin k → Plane) × Plane × Plane → ℝ,
      Bornology.IsBounded (G '' contactCylinder ϱ y₀) →
      ContinuousOn G (contactCylinder ϱ y₀) →
      (∀ t ∈ Set.Ioo (-ϱ ^ 2) 0, ContDiffOn ℝ 2 (fun p => G (t, p)) (contactBalls ϱ y₀)) →
      (∀ t ∈ Set.Ioo (-ϱ ^ 2) 0, ∀ p ∈ contactBalls ϱ y₀,
        HasDerivAt (fun t' => G (t', p)) (contactOperatorRates η d v a G t p) t) →
      let U := fun q : ℝ × (Fin k → Plane) × Plane × Plane => G q / (χ q.2.2.1 * χ q.2.2.2)
      Metric.diam (U '' contactCylinder δ y₀) ≤
        C * (δ / ϱ) ^ θ * Metric.diam (U '' contactCylinder ϱ y₀)

end KPZ.Weak
