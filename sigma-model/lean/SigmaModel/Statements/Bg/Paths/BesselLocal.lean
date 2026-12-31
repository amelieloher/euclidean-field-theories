module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Distribution.Support
public import SigmaModel.Statements.Bg.Paths.Basic

/-!
# b.bessel-local

Theorem G is stated with Mathlib's planar Bessel space (L515–L523).
L8245–L8249 uses a periodic norm after multiplying by a compactly supported
cutoff; L8308–L8313 uses further cutoffs on nested squares. The two bounded
maps here are periodization against localized modes and reconstruction after
multiplication by a cutoff. Their composition is multiplication by the
product of the two cutoffs.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal SchwartzMap

namespace SigmaModel.Bg

/-- Multiply a periodic mode by a smooth compactly supported function. -/
noncomputable def cutoffSquareMode (a : Amb 2) (L : ℝ) (k : Fin 2 → ℤ)
    (χ : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport χ) : 𝓢(Amb 2, ℂ) :=
  (hc.mul_right (f' := squareMode a L k)).toSchwartzMap
    (show ContDiff ℝ ∞ (fun x => χ x * squareMode a L k x) from by
      have hphase : ContDiff ℝ ∞ (fun x : Amb 2 =>
          2 * Real.pi / L * ∑ j, (k j : ℝ) * (x j - a j)) := by fun_prop
      have hcomplex : ContDiff ℝ ∞ (fun x : Amb 2 =>
          ((2 * Real.pi / L * ∑ j, (k j : ℝ) * (x j - a j) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp hphase
      unfold squareMode
      fun_prop)

/-- Restrict localized distributions to one period by testing against cutoff
modes. The factor `L⁻²` matches the normalised square coefficients.
The bound depends on the side, exponent, and cutoff. Compact containment is
supplied by the choice of the square for `χ` in L8246 and L8309. -/
def BesselPeriodize.Stmt : Prop :=
  ∀ (n : ℕ) (a : Amb 2) (L ε : ℝ), 0 < L → 0 ≤ ε →
    ∀ (χ : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport χ), tsupport χ ⊆ fourierSquareInterior a L →
    let H := BesselPotentialSpace (Amb 2) (EuclideanSpace ℂ (Fin n)) (-ε) 2
    ∃ R : H →L[ℂ] FourierSpace n, ∀ u k,
      R u k = ((L ^ 2)⁻¹ * negativeWeight ε k) • u.toDistr (cutoffSquareMode a L (-k) χ hc)

/-- Reconstruct a periodic distribution as a planar distribution multiplied by
`χ`. The operator norm depends on the side, exponent, and cutoff. The
unweighted Fourier coefficients are obtained by multiplying by
`negativeWeight ε k` inverse. The pairing series is convergent for each Schwartz test.
This is the direction that transfers the path bounds and convergence from
the square in L8246 to the plane in L522. -/
def BesselLocalize.Stmt : Prop :=
  ∀ (n : ℕ) (a : Amb 2) (L ε : ℝ), 0 < L → 0 ≤ ε →
    ∀ χ : 𝓢(Amb 2, ℂ), HasCompactSupport χ → tsupport χ ⊆ fourierSquareInterior a L →
    let H := BesselPotentialSpace (Amb 2) (EuclideanSpace ℂ (Fin n)) (-ε) 2
    ∃ S : FourierSpace n →L[ℂ] H, ∀ z (g : 𝓢(Amb 2, ℂ)),
      HasSum (fun k =>
        (∫ x, χ x * squareMode a L k x * g x) • ((negativeWeight ε k)⁻¹ • z k))
        ((S z).toDistr g)

/-- Compatibility holds for any tempered distribution with weighted periodic
coefficients in ℓ². Testing the Fourier expansion of `ψ g` on the square
gives the planar pairing with `χ ψ g`. This also implements the nested
cutoff operation of L8311. -/
def BesselLocalCompatibility.Stmt : Prop :=
  ∀ (n : ℕ) (a : Amb 2) (L ε : ℝ), 0 < L → 0 ≤ ε →
    ∀ (χ ψ : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport χ), HasCompactSupport ψ →
    tsupport χ ⊆ fourierSquareInterior a L → tsupport ψ ⊆ fourierSquareInterior a L →
    let H := BesselPotentialSpace (Amb 2) (EuclideanSpace ℂ (Fin n)) (-ε) 2
    ∀ (S : FourierSpace n →L[ℂ] H),
      (∀ z (g : 𝓢(Amb 2, ℂ)), HasSum (fun k =>
        (∫ x, ψ x * squareMode a L k x * g x) • ((negativeWeight ε k)⁻¹ • z k))
        ((S z).toDistr g)) →
      ∀ (u : 𝓢'(Amb 2, EuclideanSpace ℂ (Fin n))) (z : FourierSpace n),
        (∀ k, z k = ((L ^ 2)⁻¹ * negativeWeight ε k) • u (cutoffSquareMode a L (-k) χ hc)) →
        ∀ g : 𝓢(Amb 2, ℂ), (S z).toDistr g =
          u (SchwartzMap.smulLeftCLM ℂ (fun x => χ x * ψ x) g)

/-- The periodic coefficient norm and the planar Bessel norm agree up to
positive constants on distributions supported inside the square. The
constants depend on the dimension, square, exponent and the auxiliary
cutoff, which is chosen to equal one on an open neighbourhood of the support.
L8246 and L8309 supply compact containment. Both directions include existence
of the corresponding norm, so the comparison also applies to Gaussian
distributional limits from L8297. -/
def BesselLocalEquivalence.Stmt : Prop :=
  ∀ (n : ℕ) (a : Amb 2) (L ε : ℝ), 0 < L → 0 ≤ ε →
    ∀ (χ : 𝓢(Amb 2, ℂ)) (hc : HasCompactSupport χ), tsupport χ ⊆ fourierSquareInterior a L →
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (K O : Set (Amb 2)), K ⊆ O → IsOpen O → Set.EqOn χ (fun _ => 1) O →
      ∀ u : 𝓢'(Amb 2, EuclideanSpace ℂ (Fin n)),
        Distribution.IsVanishingOn (fun g : 𝓢(Amb 2, ℂ) => u g) Kᶜ →
        let H := BesselPotentialSpace (Amb 2) (EuclideanSpace ℂ (Fin n)) (-ε) 2
        let Coeff := fun z : FourierSpace n => ∀ k,
          z k = ((L ^ 2)⁻¹ * negativeWeight ε k) • u (cutoffSquareMode a L (-k) χ hc)
        ((∃ z, Coeff z) ↔ ∃ v : H, v.toDistr = u) ∧
        ∀ (z : FourierSpace n) (v : H), Coeff z → v.toDistr = u →
          ‖v‖ ≤ C * ‖z‖ ∧ ‖z‖ ≤ D * ‖v‖

end SigmaModel.Bg
