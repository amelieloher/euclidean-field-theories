module

public import Phi44.Defs.S1011.Spectral
public import Phi44.Defs.S1011.Domains

/-!
# Lemma 10.2 (`l.slices`, paper line 3136): Poisson slices
-/

@[expose] public noncomputable section

open MeasureTheory

namespace Phi44

/-- The point `p' + t e₁` with `p' = (0, q₀, q₁, q₂)` on the plane `e₁·p' = 0` (paper, line 3128, `d = e₁`). -/
def axisSlicePoint (q : Fin 3 → ℝ) (t : ℝ) : Fin 4 → ℝ := ![t, q 0, q 1, q 2]

/-- The point `p' + t(e₁ + e₂)` with `p' = (q₀, -q₀, q₁, q₂)` on the plane `(e₁ + e₂)·p' = 0` (paper, line 3128,
`d = e₁ + e₂`). -/
def diagSlicePoint (q : Fin 3 → ℝ) (t : ℝ) : Fin 4 → ℝ := ![q 0 + t, -q 0 + t, q 1, q 2]

/-- The Poisson kernel `(1 - r²)/((1 - r)² + r ω(t))` with `ω(t) = 2 - 2cos t` (paper, e.slice, line 3140). -/
def poissonSliceKernel (r t : ℝ) : ℝ := (1 - r ^ 2) / ((1 - r) ^ 2 + r * (2 - 2 * Real.cos t))

/-- The slice `t ↦ Ĝ(p' + td)` is a Poisson integral of a finite measure `Θ ≥ 0` on `(-1, 1)` (e.slice): for almost every
`t` the kernel is `Θ`-integrable and `Ĝ(p' + td) = ∫ (1 - r²)/((1 - r)² + r ω(t)) dΘ(r)`. If `onRight`, then `Θ` is carried
by `[0, 1)`. -/
def IsPoissonSlice (slice : ℝ → ℝ) (onRight : Prop) : Prop :=
  ∃ Θ : Measure ℝ, IsFiniteMeasure Θ ∧ Θ (Set.Ioo (-1 : ℝ) 1)ᶜ = 0 ∧ (onRight → Θ (Set.Iio 0) = 0) ∧
    ∀ᵐ t : ℝ, Integrable (fun r => poissonSliceKernel r t) Θ ∧ slice t = ∫ r, poissonSliceKernel r t ∂Θ

/-- **Lemma 10.2** (`l.slices`, paper `phi44.tex` lines 3136–3142, proof 3072–3098, *Poisson slices*).

Paper (with line 3044: "`g` is sufficiently small", `Ĝ` the function of Theorem 9.4 extended `2π`-periodically): *Let
`d = e₁` or `d = e₁ + e₂`. For almost every `p'` with `d·p' = 0` there is a finite measure `Θ_{p'} ≥ 0` on `(-1, 1)`,
carried by `[0, 1)` if `d = e₁`, such that for almost every `t`
(e.slice) `Ĝ(p' + td) = ∫_{(-1,1)} (1 - r²)/((1 - r)² + r ω(t)) dΘ_{p'}(r)`.*

Form of the Lean statement.
* `Ĝ` is any version of the spectral density (`IsCriticalSpectralDensity`); two versions agree almost everywhere on
  `ℝ⁴`, hence (Fubini) for almost every `p'` almost everywhere on the slice, so the statement does not depend on the
  version. Existence of a version is Theorem 9.4 (v).
* "Almost every `p'` with `d·p' = 0`": the plane is parametrised linearly by `q ∈ ℝ³` (`axisSlicePoint`,
  `diagSlicePoint`); null sets of the plane are the images of null sets of `ℝ³`.
* The two directions are the two conjuncts. The equality includes the integrability of the kernel (no junk value).
* `IsCriticalSpectralDensity g` reads `twoPoint g`, hence `criticalLaw g` and `criticalMass g`, and the proof
  (reflection positivity of the critical field, lines 3144–3169) is about that field; the statement concludes
  `CriticalFieldDefined g` (Theorem 9.4 and the free-state backgrounds at line 2748), so that the Fourier coefficients of `Ĝ`
  are the covariances of the critical field.
* "`g` sufficiently small": `∃ g₀ > 0, ∀ g ∈ (0, g₀]`. The threshold comes from Theorem 9.4, which depends on the
  constants fixed in Sections 7–9; since nothing else in the statement depends on them, they
  are chosen inside the proof, and the statement has no other constant. -/
def PoissonSlices.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
    CriticalFieldDefined g ∧
    ∀ Ghat : (Fin 4 → ℝ) → ℝ, IsCriticalSpectralDensity g Ghat →
      (∀ᵐ q : Fin 3 → ℝ, IsPoissonSlice (fun t => Ghat (axisSlicePoint q t)) True) ∧
      (∀ᵐ q : Fin 3 → ℝ, IsPoissonSlice (fun t => Ghat (diagSlicePoint q t)) False)

end Phi44
