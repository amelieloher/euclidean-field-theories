module

public import SigmaModel.Statements.Bg.Oper.Spectrum
public import SigmaModel.Statements.Bg.Complex.Wave

/-!
# b.wave

`p.scr.decrease` averages the wave `cos(t r₀ (𝓗/β)^{1/2}) W` (L6050–L6072). The functions of the operator are those
of the form calculus; `WaveCalculus` says that they
give waves in the sense of `IsWave`. `SpectrumHeatWave` writes the heat flow of the form as an average of the
first-order waves, for p.range.heat/ii (L7486–L7491).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel.Bg

universe u v

open Spectrum

/-- Continuous extension of the sine propagator multiplier at the eigenvalue zero. -/
noncomputable def waveSine (ev t : ℝ) : ℝ :=
  if ev = 0 then t else Real.sin (t * Real.sqrt ev) / Real.sqrt ev

/-- The cosine and sine multipliers of the form calculus solve the free wave equation, with the norm bounds
one and the elapsed time (L6050–L6072). -/
def WaveCalculus.Stmt : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : Submodule ℂ (WithLp 2 (E × K))) (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Spectrum.IsFormCalculus G P →
    let cosine := fun (t : ℝ) (r : ℝ≥0) => ((Real.cos (t * Real.sqrt r) : ℝ) : ℂ)
    let sine := fun (t : ℝ) (r : ℝ≥0) => ((waveSine r t : ℝ) : ℂ)
    (∀ t, Spectrum.IsSymbol (cosine t) ∧ Spectrum.IsSymbol (sine t) ∧
      ‖P (cosine t)‖ ≤ 1 ∧ ‖P (sine t)‖ ≤ |t|) ∧
    ∀ x v : E, IsWave G x v 0 fun t => P (cosine t) x + P (sine t) v

/-- The heat semigroup of the form as a Gaussian average of the first-order wave group, and its
gradient as the odd average, for p.range.heat/ii (L7486–L7491). The graph is that of T = (0, D*; D, 0). -/
def SpectrumHeatWave.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))) (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), IsFormCalculus G P →
    ∀ W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F),
      W 0 = 1 → (∀ s t, W (s + t) = W s * W t) → (∀ t, Isometry (W t)) →
      (∀ v, Continuous (fun t => W t v)) →
      (∀ (f z : E) (a d : F), WithLp.toLp 2 (f, d) ∈ G → GraphAdjoint G a z →
        ∀ t, HasDerivAt (fun s => W s (WithLp.toLp 2 (f, a)))
          (Complex.I • W t (WithLp.toLp 2 (z, d))) t) →
    ∀ t : ℝ, 0 < t → ∀ f : E,
      let γ := fun s : ℝ => Real.exp (-s ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t)
      Integrable (fun s => (γ s : ℂ) • W s (WithLp.toLp 2 (f, 0))) ∧
      Integrable (fun s => ((s * γ s : ℝ) : ℂ) • W s (WithLp.toLp 2 (f, 0))) ∧
      WithLp.toLp 2 (heat P t f, (0 : F)) = ∫ s, (γ s : ℂ) • W s (WithLp.toLp 2 (f, 0)) ∧
      ∃ d : F, WithLp.toLp 2 (heat P t f, d) ∈ G ∧
        WithLp.toLp 2 ((0 : E), d) =
          (-(Complex.I / (2 * t : ℝ))) • ∫ s, ((s * γ s : ℝ) : ℂ) • W s (WithLp.toLp 2 (f, 0))

end SigmaModel.Bg
