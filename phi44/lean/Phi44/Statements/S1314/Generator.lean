module

public import Phi44.Defs.P1b.Critical
public import Phi44.Statements.P1.SusceptibilityAsymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Lemma 13.2 (`l.generator`): the generator of the critical dynamics

* `IsGradResolvent μ s F U`: `U = (s + ∂*∂)^{-1}F` in `L²(μ)`, by the defining relation of the resolvent of the operator of the
  closed form `‖∂·‖²` (Lax–Milgram): `U ∈ dom ∂` with a gradient `V`, and `⟨∂W, V⟩ + s⟨W, U⟩ = ⟨W, F⟩` for every `W ∈ dom ∂`.
  `∂` is the closure `gradGraph μ`.
* `IsBoundedSmoothCylinder F S`: `F(φ) = f(φ(s₁), …, φ(sₙ))` with `f` smooth, all derivatives of order `≥ 1` bounded, and the
  sites in the finite set `S`.
* `cylinderGenerator g S F = 𝓛₀F = ∑_{x∈S}(∂_x²F − (∂_xH)∂_xF)` with `∂_xH = −Δφ(x) + λ_cφ(x) + gφ(x)³` (line 4490).
* `criticalGeneratorResolventExistsUnique g`: `(s + ∂*∂)^{-1}` exists on `L²(μ)` for `s > 0`; `criticalGeneratorCylinderCore g`:
  `𝓛₀ ⊂ −∂*∂` on the bounded smooth cylinder functions.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace ContDiff ENNReal

namespace Phi44

/-- `U = (s + ∂*∂)^{-1}F` in `L²(μ)` (form sense, module docstring). -/
def IsGradResolvent (μ : Measure Field) (s : ℝ) (F U : L2 μ) : Prop :=
  ∃ V : VecL2 μ, (U, V) ∈ gradGraph μ ∧
    ∀ W Wv, (W, Wv) ∈ gradGraph μ → ⟪Wv, V⟫_ℝ + s * ⟪W, U⟫_ℝ = ⟪W, F⟫_ℝ

/-- `F` is a smooth function of the spins in the finite set `S` whose derivatives of order `≥ 1` are bounded (line 4487). -/
def IsBoundedSmoothCylinder (F : Field → ℝ) (S : Finset Site) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Site) (f : (Fin n → ℝ) → ℝ), (∀ i, s i ∈ S) ∧ ContDiff ℝ ∞ f ∧
    (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C) ∧ F = fun φ => f fun i => φ (s i)

/-- `𝓛₀F = ∑_{x∈S} (∂_x²F − (∂_xH)∂_xF)` at the critical mass, `∂_xH(φ) = −Δφ(x) + λ_cφ(x) + gφ(x)³` (line 4490), for a
function `F` of the spins in `S`. -/
def cylinderGenerator (g : ℝ) (S : Finset Site) (F : Field → ℝ) (φ : Field) : ℝ :=
  ∑ x ∈ S, (spinPartial (fun ψ => spinPartial F x ψ) x φ +
    (latticeLaplacian φ x - criticalMass g * φ x - g * φ x ^ 3) * spinPartial F x φ)

/-- `𝔼[G(φ(0))F(φ(t))]` for functions `F, G` of the field and a process `φ`. -/
def timePairing {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → Ω → Field) (P : Measure Ω) (G F : Field → ℝ) (t : ℝ) : ℝ :=
  ∫ w, G (φ 0 w) * F (φ t w) ∂P

/-- `(s + ∂*∂)^{-1}` exists on `L²(μ)`, `μ` the critical law: for every `F ∈ L²(μ)` and `s > 0` there is exactly one
`U` with `IsGradResolvent μ s F U` (Lax–Milgram for the closed form `s‖U‖² + ‖∂U‖²` on the graph `gradGraph μ`). Used
unconditionally at lines 5031–5038 (the variational formula for the resolvent of `𝓛 = −∂*∂` in the proof of Theorem `t.BL`). -/
def criticalGeneratorResolventExistsUnique (g : ℝ) : Prop :=
  ∀ (F : L2 (criticalLaw g)) (s : ℝ), 0 < s →
    ∃! U : L2 (criticalLaw g), IsGradResolvent (criticalLaw g) s F U

/-- `𝓛₀ ⊂ −∂*∂` on the bounded smooth cylinder functions (line 4491: "`𝓛` is a self-adjoint extension of the operator
`𝓛₀ = ∑_x(∂_x² − (∂_xH)∂_x)` on the functions of the lemma, and so is `−∂*∂`"): every such `F` and `𝓛₀F =
cylinderGenerator g S F` have representatives `U, V` in `L²(μ)`, and `U = (1 + ∂*∂)^{-1}(U − V)`, i.e. `U ∈ dom ∂*∂` and
`−∂*∂U = V`. -/
def criticalGeneratorCylinderCore (g : ℝ) : Prop :=
  let μ := criticalLaw g
  ∀ (S : Finset Site) (F : Field → ℝ), IsBoundedSmoothCylinder F S →
    ∃ U V : L2 μ,
      (fun x => U x) =ᵐ[μ] F ∧ (fun x => V x) =ᵐ[μ] cylinderGenerator g S F ∧
      IsGradResolvent μ 1 (U - V) U

/-- **Lemma 13.2** (`l.generator`, paper lines 4485–4488, proof 4416–4426, "The generator").

Paper: "The generator of the critical dynamics on `L²(μ)` is `𝓛 = −∂*∂`, and the smooth functions of finitely many spins with
bounded derivatives are a core for it."

Lean form. There is no canonical semigroup object; the generator of the dynamics is identified through its resolvent, which
determines the semigroup (Laplace transform of `t ↦ 𝔼[G(φ(0))F(φ(t))] = ⟨G, e^{t𝓛}F⟩`):
* `CriticalLawWellDefined g` at every `g` of the window: the literal `criticalMass g` (an `sInf`) and `criticalLaw g` (a
  `limUnder`) read below are the paper's objects there (lines 113, 123, 245, 4450); without it the clauses below hold
  vacuously for a zero measure;
* (resolvent) `(s + ∂*∂)^{-1}` exists for `s > 0` (`criticalGeneratorResolventExistsUnique`, used at lines
  5031–5038), so that the next clause is not conditional on it;
* (inclusion) `𝓛₀ ⊂ −∂*∂` on the bounded smooth cylinder functions (`criticalGeneratorCylinderCore`, the first half of the
  core argument, line 4491; proof: integration by parts against smooth cylinders under `μ` and closure);
* (generator) for every solution of the critical dynamics, all `F, G ∈ L²(μ)`, `s > 0` and `U = (s + ∂*∂)^{-1}F`:
  `t ↦ e^{-st}𝔼[G(φ(0))F(φ(t))]` is integrable on `(0,∞)` (the products being integrable at each `t ≥ 0`), and its integral is
  `⟨G, U⟩`. This says `(s − 𝓛)^{-1} = (s + ∂*∂)^{-1}`, i.e. `𝓛 = −∂*∂` with `∂` the closure of the gradient on smooth
  functions of finitely many spins (`gradGraph`).
* (core) `𝓛₀ = cylinderGenerator` on the functions `IsBoundedSmoothCylinder`: the range of `1 − 𝓛₀` on them is dense in
  `L²(μ)` (the paper's proof, line 4491: "We show that the range of `1 − 𝓛₀` is dense in `L²(μ)`"); since `𝓛₀ ⊂ 𝓛` and `𝓛`
  is self-adjoint and `≤ 0`, this is the core property; the inclusion `𝓛₀ ⊂ 𝓛` is the conjunction of the inclusion clause
  and of the generator clause. -/
def CriticalGenerator.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    CriticalLawWellDefined g ∧
    criticalGeneratorResolventExistsUnique g ∧ criticalGeneratorCylinderCore g ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ (F G : L2 (criticalLaw g)) (s : ℝ), 0 < s → ∀ U, IsGradResolvent (criticalLaw g) s F U →
        (∀ t : ℝ, 0 ≤ t → Integrable (fun w => G (φ 0 w) * F (φ t w)) P) ∧
        MeasureTheory.IntegrableOn (fun t => Real.exp (-s * t) * timePairing φ P G F t) (Set.Ioi 0) ∧
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * timePairing φ P G F t = ⟪G, U⟫_ℝ) ∧
    ∀ (F : L2 (criticalLaw g)) (ε : ℝ), 0 < ε → ∃ (S : Finset Site) (Ft : Field → ℝ), IsBoundedSmoothCylinder Ft S ∧
      eLpNorm (fun φ => F φ - (Ft φ - cylinderGenerator g S Ft φ)) 2 (criticalLaw g) < ENNReal.ofReal ε

end Phi44
