module

public import KPZ.Defs.ValueAlong

/-!
# Masses and tests of path laws with the noise active on `[0, t]`

Section 8.2 ("The mixture of bridges may be replaced by any law on Hölder paths"), (8.2),
and the proof of Lemma 5.2, whose quantities these are (see below).

For a probability law `μ` on paths and a finite measure `Λ` on `n`-tuples of paths, with
`𝒲_t(X) = 𝒲_{[0,t]}(X)` and `c_t(X, X') = w^l(X_t - X'_t)`:
* `massAt t μ = M_μ(t) = ∫ 𝒲_t dμ`;
* `testAt t Λ G = A_t(G) = ∫ G(X) ∏_i 𝒲_t(X_i) Λ(dX)`;
* `pairAt t μ μ' = ∬ c_t 𝒲_t 𝒲_t dμ dμ'`, the bracket rate `d⟨M_μ, M_μ'⟩_t / dt`;
* `crossAt t Λ μ G = ∫ μ(dX') 𝒲_t(X') A_t(∑_i c_t(X_i, X') G)`, the rate `d⟨M_μ, A(G)⟩_t / dt`;
* `killing μ θ t = exp(-∑_a θ_a ∫_0^t pairAt r μ_a μ_a / M_{μ_a}(r)² dr)`.

In the proof of Lemma 5.2, with `λ_h` the law of the path from `x ~ m_S(h)` at time `0` that runs as
a bridge to `0` at time `S`: `e^{𝒴_t} = M_{λ_h}(t)`, `∫ f d m̄_t^{⊗n} = M(t)^{-n} A_t(f ∘ eval_t)`
for `Λ = λ_h^{⊗n}`, and `|m̄_t|²_w = pairAt / M²` (background statement `FlowMass`).

All are real Bochner integrals: where an integrand is not integrable (a null set of `ω` for each
`t`, by `Moments`) the value is `0`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The mass `M_μ(t) = ∫ 𝒲_{[0,t]}(X) μ(dX)` of a law `μ` on paths with the noise active on
`[0, t]`. (`lawMass … (Set.Icc 0 t) 0 t μ` of `Statements/PathMass.lean` in `[0, ∞]`.) -/
def massAt (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (μ : Measure Path) (ω : Ω) : ℝ :=
  ∫ X, weight η d v ξ (Set.Icc 0 t) X ω ∂μ

/-- `A_t(G) = ∫ G(X) ∏_i 𝒲_{[0,t]}(X_i) Λ(dX)` for a measure `Λ` on `n`-tuples of paths. -/
def testAt {n : ℕ} (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (Λ : Measure (Fin n → Path))
    (G : (Fin n → Path) → ℝ) (ω : Ω) : ℝ :=
  ∫ X, G X * ∏ i, weight η d v ξ (Set.Icc 0 t) (X i) ω ∂Λ

/-- `∬ w^l(X_t - X'_t) 𝒲_{[0,t]}(X) 𝒲_{[0,t]}(X') μ(dX) μ'(dX')`. -/
def pairAt (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (μ μ' : Measure Path) (ω : Ω) : ℝ :=
  ∫ X, ∫ X', torusPotential η d v l (X t - X' t) *
    (weight η d v ξ (Set.Icc 0 t) X ω * weight η d v ξ (Set.Icc 0 t) X' ω) ∂μ' ∂μ

/-- `∫ μ(dX') 𝒲_{[0,t]}(X') ∫ Λ(dX) (∑_i w^l(X_i(t) - X'_t)) G(X) ∏_i 𝒲_{[0,t]}(X_i)`. -/
def crossAt {n : ℕ} (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (Λ : Measure (Fin n → Path))
    (μ : Measure Path) (G : (Fin n → Path) → ℝ) (ω : Ω) : ℝ :=
  ∫ X', testAt η d v ξ t Λ (fun X => (∑ i, torusPotential η d v l (X i t - X' t)) * G X) ω *
    weight η d v ξ (Set.Icc 0 t) X' ω ∂μ

/-- `E_t = exp(-∑_a θ_a ∫_0^t pairAt r μ_a μ_a / M_{μ_a}(r)² dr)`: the killing by the brackets
`∫_0^t |m̄^a_r|²_w dr` of the normalised masses. -/
def killing {k : ℕ} (ξ : NoiseSpace l → Ω → ℝ) (μ : Fin k → Measure Path) (θ : Fin k → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-∑ a, θ a * ∫ r in (0 : ℝ)..t,
    pairAt η d v ξ r (μ a) (μ a) ω / massAt η d v ξ r (μ a) ω ^ 2)

end KPZ
