module

public import KPZ.Defs.Sec09b.OneInterval

/-!
# One interval seen from the others: the prior, the restored mass and the posterior

Section 9.4 (text between Lemma 9.19 and Lemma 9.20): "To isolate `I_j` we remove the noise on
`[r-1,r+1]` at each of its ends
`r` in `(0,t)`. … Write `𝔉̄` for the resulting log mass and `Ȳ^j` for the restriction of its sampled
path to `I_j`. We temporarily leave all of `I_j` free. Given the noise, the two positions at its
ends then have a law `ω_j` determined by the σ-field `𝓗_j` of the noise off `I_j`. Given also the
two positions, the path between them is a Brownian bridge independent of the outer pieces.
Restoring the noise on `[js+1,(j+1)s-1]` therefore multiplies the mass at `(x,y)` by
`e^{𝔉_{I_j}(x,y)}`. The log mass increases by `γ̄s + V_j` and the prior `ω_j` becomes the posterior
`ω̄_j`, where `V_j = log ∫ e^{𝔉_{I_j} - γ̄s} dω_j`,
`dω̄_j = e^{𝔉_{I_j} - γ̄s - V_j} dω_j`. Given the
noise and its ends `(x,y)`, `Ȳ^j` is the sampled path of `𝔉_{I_j}(x,y)`. An end at time `0` or `t`
is fixed at the origin. In particular for `n = 1`, `ω_0 = δ_{(0,0)}` and `𝔉̄ = 𝔉_s = γ̄s + V_0`."

These claims are used by Lemma 9.20 and Lemma 9.22 (Steps 1 and 3 of its proof). They are
stated here once, as a further statement.

The noise is a regular white noise (`IsRegularWhiteNoise`), for all statements of Sections 8 and 9.
The proofs evaluate the noise at random arguments (the
prior `ω_j`, a law of end points that depends on the noise off `I_j`), and only for a regular noise
do such evaluations not depend on the version of the noise. Nothing is lost: every white noise has
a regular version with the same finite-dimensional laws (`Foundations.RegularVersion`), and the
laws of the heights are the same for both (`Foundations.TwoEndedLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **The decomposition at one interval** (Section 9.4). Let `s ≥ 4`, `j < n`,
`t = ns`, `[a, b] = [js, (j+1)s]`, and let `M̄` and `M⁰` be the masses of the bridge
`P^{0,0}_{0,t}` with active sets `endsRemovedSet t a b` (the noise removed on `[r-1, r+1]` at the
ends `r ∈ (0,t)`) and `intervalFreeSet t a b` (all of `I_j` left free as well), and
`ω_j = intervalPrior`. Then

1. (the prior is determined by `𝓗_j`) `ω_j` is almost surely a probability measure, and it agrees
   almost surely with a kernel that is measurable for `𝓗_j = offSlabSigma ξ a b`;
2. (restoring the noise of `I_j`) almost surely `M̄ = M⁰ · ∫ e^{𝔉_{a,b}(x,y)} ω_j(dx, dy)`, with
   `e^{𝔉_{a,b}} = twoEndedMass`; equivalently `𝔉̄ = log M⁰ + γ̄s + V_j`;
3. (the posterior and the path on `I_j`) for every measurable `Φ ≥ 0` of the sample point and the
   path, the joint law of `(ω, Ȳ^j)` under the removed sampled law `P̄_*` is
   `P(dω) ω_j(dz) 𝒲_{[a+1,b-1]}(X) P^{z}_{a,b}(dX) / ∫ e^{𝔉_{a,b}} dω_j`:
   the ends have the posterior `ω̄_j ∝ e^{𝔉_{a,b}} ω_j`, and given them the path on `[a,b]` is the
   sampled path of `𝔉_{a,b}(x, y)`. (`Ȳ^j` is `Path.clamp a b` of the sampled path; bridges on
   `[a, b]` are constant outside `[a, b]`.)

Differences of form: the paper's "determined by `𝓗_j`" is (1), up to null sets because the noise
is linear only almost surely; the posterior is not named, (3) states the joint law it describes.
Hypotheses: `0 < d`, `0 ≤ v` (no window: the identities are exact). -/
def IntervalDecomposition.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ), 0 < d → 0 ≤ v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ s : ℝ, 4 ≤ s → ∀ n j : ℕ, j < n →
      let t : ℝ := n * s
      let a : ℝ := j * s
      let b : ℝ := (j + 1) * s
      let δ₀ : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
      ((∀ᵐ ω ∂P, IsProbabilityMeasure (intervalPrior η d v ξ t a b ω)) ∧
        ∃ κ : Ω → Measure (Plane × Plane),
          (∀ B : Set (Plane × Plane), MeasurableSet B →
            Measurable[offSlabSigma ξ a b] fun ω => κ ω B) ∧
          ∀ᵐ ω ∂P, intervalPrior η d v ξ t a b ω = κ ω) ∧
      (∀ᵐ ω ∂P, mass η d v ξ (endsRemovedSet t a b) 0 t δ₀ ω =
        mass η d v ξ (intervalFreeSet t a b) 0 t δ₀ ω *
          (∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω ∂intervalPrior η d v ξ t a b ω)) ∧
      ∀ Φ : Ω × Path → ℝ≥0∞, Measurable Φ →
        (∫⁻ p, Φ (p.1, Path.clamp a b p.2)
            ∂sampledLaw η d v P ξ (endsRemovedSet t a b) 0 t δ₀) =
          ∫⁻ ω, ((∫⁻ z, (∫⁻ X, Φ (ω, X) *
                ENNReal.ofReal (weight η d v ξ (Set.Icc (a + 1) (b - 1) ∩ Set.Icc a b) X ω)
                ∂bridge a b z.1 z.2) ∂intervalPrior η d v ξ t a b ω) /
              (∫⁻ z, twoEndedMass η d v ξ a b z.1 z.2 ω ∂intervalPrior η d v ξ t a b ω)) ∂P

end KPZ
