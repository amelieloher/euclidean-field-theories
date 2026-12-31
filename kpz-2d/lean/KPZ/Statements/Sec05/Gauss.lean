module

public import KPZ.Statements.Sec05.Basic

/-!
# Lemma 5.5: a Gaussian form with pair potentials

The setting is in Section 5.2.

Used by: Proposition 5.6 (Step 1 of the proof: the supremum `λ(r, m)` of the form on the unit
sphere of `L²(γ)`, at `d ≤ r ≤ 1/2`, for the smooth functions `g(τ, ·)`).

Pure analysis: no noise, no flow.

Note on the proof: the density of `ζ_e` in Step 4 of the proof of Lemma 5.5 may be read with either
sign inside `𝒦_r`, since `𝒦_r` is even and the weight is radial; the conclusion is unaffected.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- The standard Gaussian measure `γ` on `(ℝ²)^n`: the product of `n` copies of the standard
planar Gaussian, whose density is `p_1(y) = (2π)⁻¹ e^{-|y|²/2}`.

Section 5.2: "standard Gaussian measure `γ` on `(ℝ²)^n`". -/
def stdGaussianConfig (n : ℕ) : Measure (Fin n → Plane) :=
  Measure.pi fun _ => (volume : Measure Plane).withDensity fun y => ENNReal.ofReal (heatKernel 1 y)

/-- `|∇f(Y)|²`, the squared Euclidean length of the gradient of `f` on `(ℝ²)^n`: the sum over
the positions `i` of the squared norm of the derivative in the `i`-th plane.

(The operator norm of `fderiv ℝ f Y` is taken for the sup norm of `Fin n → Plane`, so it is not
used here.) -/
def gradSq {n : ℕ} (f : (Fin n → Plane) → ℝ) (Y : Fin n → Plane) : ℝ :=
  ∑ i, ‖(fderiv ℝ f Y).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i)‖ ^ 2

/-- Pairs (value, gradient) in `L²(γ) × L²(γ; (ℝ²)^n)`. The norm of the second factor is the sup
norm over the positions; it gives the same closures as the Euclidean one. -/
abbrev GaussianJet (n : ℕ) :=
  Lp ℝ 2 (stdGaussianConfig n) × Lp (Fin n → Plane) 2 (stdGaussianConfig n)

/-- The pairs `(f, ∇f)` of the smooth functions `f` on `(ℝ²)^n` with compact support. The closure is
the Sobolev space `H¹(γ)` of Lemma 5.5, "`∫ (f² + |∇f|²) dγ < ∞`". -/
def smoothGaussianJets (n : ℕ) : Set (GaussianJet n) :=
  {q | ∃ f : (Fin n → Plane) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
    (q.1 : (Fin n → Plane) → ℝ) =ᵐ[stdGaussianConfig n] f ∧
    (q.2 : (Fin n → Plane) → (Fin n → Plane)) =ᵐ[stdGaussianConfig n]
      (fun Y i => gradient (fun y => f (Function.update Y i y)) (Y i))}

/-- The periodic Gaussian sum `𝒦_r(z) = ∑_{β ∈ lℤ²} e^{-|z - β|²/(4r²)}`.

Section 5.2. -/
def periodicGaussSum (l : ℝ≥0∞) (r : ℝ) (z : Plane) : ℝ :=
  ∑' β : lattice l, Real.exp (-‖z - (β : Plane)‖ ^ 2 / (4 * r ^ 2))

/-- **Lemma 5.5** (A Gaussian form with pair potentials).

"For every `n ≥ 2` there are `u₀ > 0` and `C`, depending only on `n` and `η`, such that whenever
`u ≤ u₀`, `d ≤ r ≤ 1/2`, `m ∈ (ℝ²)^n` and `∫ (f² + |∇f|²) dγ < ∞`,
`∫ (2V_{r,m} f² - |∇f|²) dγ ≤
((u_{rR}/2π) ∑_{i<j} 𝒦_r(m_i - m_j) + C u_{rR}² + C u_{rR} d²/r²) ∫ f² dγ`."
Here (Section 5.2) `V_{r,m}(Y) = r² V(m + rY)`, `V(X) = ∑_{i<j} w(x_i - x_j)` with
`w = vρ_d` periodised on `𝕋_l`, and `γ` is the standard Gaussian measure on `(ℝ²)^n`.

Differences of form:
* `u = u_R = referenceCoupling η d v`, in the weak range (`WeakCoupling η u₀ d v`, which contains
  "`u ≤ u₀`" and the standing range of Sections 5.1 and 5.2); `u_{rR}` is the coupling at
  radius `rR`, i.e. `referenceCoupling η (d / r) v` (cutoff `ε/(rR) = d/r`); `1 ≤ l < ∞`.
* The test runs over the Gaussian Sobolev space `H¹(γ)`, written as in `Defs/Disk.lean` as the
  closure of the pairs (value, gradient) of `C_c^∞` functions in `L²(γ) × L²(γ)`
  (`smoothGaussianJets`). For a smooth `f` with `f²`, `|∇f|²` integrable the pair `(f, ∇f)` lies in
  this closure, by cutoff. `|∇f|²` is the sum of the squared lengths of the partial gradients.
* The left side is a Bochner integral; `V` is bounded, so the integrand is integrable. -/
def GaussianPairForm.Stmt : Prop :=
  ∀ η : Mollifier, ∀ n : ℕ, 2 ≤ n → ∃ u₀ C : ℝ, 0 < u₀ ∧
    ∀ d v : ℝ, WeakCoupling η u₀ d v → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ r : ℝ, d ≤ r → r ≤ 1 / 2 → ∀ m : Fin n → Plane,
    ∀ q ∈ closure (smoothGaussianJets n),
      let ur := referenceCoupling η (d / r) v
      (∫ Y, (2 * (r ^ 2 * pairSumPotential η d v l (m + r • Y)) * q.1 Y ^ 2 -
          (∑ i, ‖q.2 Y i‖ ^ 2)) ∂stdGaussianConfig n) ≤
        (ur / (2 * Real.pi) * (∑ i, ∑ j ∈ Finset.Ioi i, periodicGaussSum l r (m i - m j)) +
          C * ur ^ 2 + C * ur * d ^ 2 / r ^ 2) *
          (∫ Y, q.1 Y ^ 2 ∂stdGaussianConfig n)

end KPZ
