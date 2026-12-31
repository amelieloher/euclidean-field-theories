module

public import SigmaModel.Statements.Main

/-!
# u.inputs.slowWave: the slow average spin and the slow spin wave

P2:L87 (abstract), P2:L110 and P2:L141 (introduction), P2:L862 (end of the inputs). The argument is in
Paper 1, L149–L154. Both statements concern the tori of Theorem E of Paper 1 and of Theorem t.gap: every
integer side `R ≥ a r_β` at `β ≥ β₀(n, a)`. The constants depend on `n` and `a` only.

* `SlowAverageSpin.Stmt`: the average of one spin component over a square of side `⌊ε r_β⌋` keeps the
  fraction `c` of its initial correlation up to the time `4 ε² T_β`.
* `SlowSpinWave.Stmt`: some spin wave keeps the fraction `c` of its initial correlation up to the time
  `c T_β`.

A spin wave is "a Fourier coefficient of one component of the spin field" (P2:L101). We take the complex
Fourier mode `X_p` of the first component, `spinWave k` of Theorem D (L410–L415) with `p = 2πk/R`. By symmetry
the choice of the component does not matter. For complex `F` the correlation is `𝔼[conj F(q(0)) · F(q(t))]`.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

variable {R n : ℕ}

/-- The stationary autocorrelation `𝔼[conj F(q(0)) · F(q(t))] = ⟨F, e^{-tℒ} F⟩` for `t ≥ 0` (P2:L112–L115) of a
continuous function `F`, by the semigroup `heat μ`, as in `corrHarmonic`. The pairing is real and nonnegative
since `e^{-tℒ}` is self-adjoint and positive (`ModelHeatSemigroup.Stmt`), so the real part drops nothing. For
the process `IsLangevin` it is the correlation along the path (`PointTwoTime.Stmt`). -/
noncomputable def autoCorrelation {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (F : C(Config ι n, ℂ)) (t : ℝ) : ℝ :=
  (inner ℂ (ContinuousMap.toLp (E := ℂ) 2 μ ℂ F) (heat μ t (ContinuousMap.toLp (E := ℂ) 2 μ ℂ F))).re

/-- The `i`-th component of the average spin `q̄` in the square of side `m` with lower left corner `o`
(L149). -/
noncomputable def averageSpinMap (o : Site R R) (m : ℕ) (i : Fin n) : C(Config (Site R R) n, ℂ) where
  toFun q := (((square o m).card : ℝ)⁻¹ * ∑ x ∈ square o m, (q x : Amb n) i : ℝ)
  continuous_toFun := by fun_prop

/-- The spin wave `X_p`, `p = 2πk/R` (L412), as a continuous function. -/
noncomputable def spinWaveMap [NeZero R] (k : Site R R) : C(Config (Site R R) n, ℂ) where
  toFun := spinWave k
  continuous_toFun := by
    have h : Continuous (firstCoord : Amb n → ℝ) := by
      unfold firstCoord
      split_ifs <;> fun_prop
    unfold spinWave
    fun_prop

/-- **The slow average spin** (P2:L141, P2:L862; Paper 1, L149–L152). The constants `c, ε` are chosen before
`β` and the side `R ≥ a r_β`. The square of side `m = ⌊ε r_β⌋` is not empty and fits into the torus: it has
`m²` sites and `2m ≤ R`, by the choice `ε < a/2` of L149. The estimate holds for every position `o` of the
square and every component `i`; the sum over `i` is the statement for the vector `q̄(0) · q̄(t)`. The mean
vanishes, so the correlation is a covariance, and the initial correlation is the variance, which is positive.
The side `R ≥ 3` is not a hypothesis: it follows from `R ≥ a r_β` for `β ≥ β₀`. -/
def SlowAverageSpin.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ c ε β₀ : ℝ, 0 < c ∧ 0 < ε ∧ ε < a / 2 ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ (R : ℕ) [NeZero R], a * rBeta n β ≤ R →
      let μ := torusLaw β R R n
      let m := ⌊ε * rBeta n β⌋₊
      3 ≤ R ∧ 1 ≤ m ∧ 2 * m ≤ R ∧ ∀ (o : Site R R) (i : Fin n),
        (square o m).card = m ^ 2 ∧
        (∫ q, averageSpinMap o m i q ∂μ) = 0 ∧ 0 < varL2 μ (averageSpinMap o m i) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ 4 * ε ^ 2 * tBeta n β →
          c * varL2 μ (averageSpinMap o m i) ≤ autoCorrelation μ (averageSpinMap o m i) t

/-- **The slow spin wave** (P2:L87, P2:L110; Paper 1, L154). For each `a > 0` there is `c > 0` such that at
every `β ≥ β₀` and on every torus of integer side `R ≥ a r_β` some spin wave keeps the fraction `c` of its
initial correlation at all times `0 ≤ t ≤ c T_β`. The momentum `p = 2πk/R` may depend on `β` and `R`, but not
on `t`. The wave has mean zero and positive variance, which is its initial correlation. -/
def SlowSpinWave.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ c β₀ : ℝ, 0 < c ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ (R : ℕ) [NeZero R], a * rBeta n β ≤ R →
      let μ := torusLaw β R R n
      3 ≤ R ∧ ∃ k : Site R R,
        (∫ q, spinWave k q ∂μ) = 0 ∧ 0 < varL2 μ (spinWave k) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ c * tBeta n β →
          c * varL2 μ (spinWave k) ≤ autoCorrelation μ (spinWaveMap k) t

end SigmaModel
