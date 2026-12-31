module

public import Phi44.Defs.S7.Admissible
public import Phi44.Defs.S7.FirstEnergy
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proposition 7.5 (`p.entry`, paper line 899): the first energy
-/

@[expose] public section

open scoped Matrix Topology
open Filter MeasureTheory

namespace Phi44

/-- **Proposition 7.5** (`p.entry`, paper lines 899–904, proof 846–887).

Paper: *Let `K` be sufficiently large depending on `b`, let `C̄ ≥ 1`, and let `0 < g ≤ g_0(b, K, C̄)`. Let `t ∈ (0, θ]` and
`|λ - t/(1 - t/64)| ≤ C̄ g`. Then, up to a constant, the energy of `φ_0` is
`H_0(φ) = ½⟨φ, (-Δ)B⁻¹φ⟩ + ∑_x v(φ(x))`, `e^{-v(u)} = ∫ e^{-32(s-u)² - λs²/2 - gs⁴/4} ds`, and `H_0` is admissible of size
`K√g`, with `ν = 1` and the mass `t` in (i).*

`φ_0` is the first observation of the field `φ` of `e.gibbs` on the torus of side `L` (level `0`), `φ_0 = Bφ + ξ` with an
independent Gaussian noise `ξ` of covariance `B/64` (line 396); its law is `firstObservationLaw L λ g`.

Form of the Lean statement.
* "Up to a constant, the energy of `φ_0` is `H_0`": the law of `φ_0` has the density `e^{-H_0}/Z` with respect to Lebesgue
  measure, i.e. it equals `volume.tilted (-H_0)`.
* Normalisers: the statement concludes that the Gibbs density `e^{-gibbsEnergy}` (normaliser of `torusGibbs`,
  read by `firstObservationLaw`), the one-site densities `e^{-32(s-u)² - λs²/2 - gs⁴/4}` (whose integrals define `v`) and
  `e^{-H_0}` (normaliser of the tilted law) are Lebesgue integrable; their integrals are then finite and positive, as the
  integrands are positive. Without these conclusions the equality of laws could hold as `0 = 0`.
* "admissible of size `K√g` with `ν = 1` and the mass `t` in (i)": `IsAdmissible` and clause (i) with the witnesses `1`, `t`.
* Order of the constants: those of Section 7.2 as in `BoundsAtEveryField.Stmt` (the proof needs `γ ≤ c` and `Λ ≥ C`, absolute,
  lines 944, 811; `θ ≤ 1/2`); then `K` (`K` after all constants of Section 7.2, as `K ≥ C/ς`, line 944; line 1655); then
  `C̄ ≥ 1`; then `g`. Neither `K` nor `g_0` depends on `L`; `L` is even (side of the torus at level `0`). -/
def FirstEnergyAdmissible.Stmt : Prop :=
  ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
  ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
  ∀ᶠ K in atTop, ∀ Cbar : ℝ, 1 ≤ Cbar → ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ (L : ℕ) [NeZero L], Even L → ∀ t ∈ Set.Ioc (0 : ℝ) θ, ∀ mass : ℝ, |mass - t / (1 - t / 64)| ≤ Cbar * g →
      Integrable (fun φ : TorusField L => Real.exp (-gibbsEnergy L mass g φ)) ∧
      (∀ u : ℝ, Integrable (fun s : ℝ => Real.exp (-32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4))) ∧
      Integrable (fun φ : TorusField L => Real.exp (-firstEnergy L mass g φ)) ∧
      firstObservationLaw L mass g = (volume : Measure (TorusField L)).tilted (fun φ => -firstEnergy L mass g φ) ∧
      IsAdmissible ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b 0 L (K * √g) (firstEnergy L mass g) ∧
      AdmBase ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b 0 L (K * √g) (firstEnergy L mass g) 1 t

end Phi44
