module

public import Phi44.Defs.S8b.Waves
public import Phi44.Defs.Fnd.Defs
public import Phi44.Defs.S1011.Domains

/-!
# Background: the laws of the observations are those of the chain (paper, lines 274–284, 396, 592, 2488)

The project has no joint law of the spins and the observations `φ, φ_0, …, φ_M`; the law of `φ_m` is `levelLaw b Q M λ g m`,
the law with the density proportional to `e^{-H_m}` (`gibbsLaw (flowEnergy …)`), and the law of the spins is
`spinLaw = torusGibbs` (Section 7). The paper defines the observations by the chain (line 278: "`φ_{m+1} = Tφ_m` + noise",
line 396: "`φ_0 = (1 + Δ/64)φ` plus a Gaussian noise of covariance `(1 + Δ/64)/64`"), and `H_m` as minus the logarithm of the
density of `φ_m` (line 282: "If `e^{-H_m}` is the density of `φ_m`, then, up to an additive constant, `H_{m+1}` is (e.Rmap)").
Sections 10 and 11 use that `φ_m` *is* `T^m(Bφ + ξ_0) + ∑_{j=1}^m T^{m-j}ξ_j` with independent noises (e.Ysym, line 3065; the
coupling of Theorem C, lines 3279–3287; Theorem 11.8, Step 1, lines 3770–3777; and Section 9, e.sumY). This file states it.

`LevelLawChain.Stmt`: at every bare mass `λ` and coupling `g > 0`, on the torus of depth
`M` and side `Q b^M`,
* `levelLaw … 0` is the law of `Bφ + ξ_0` with `φ` of law `spinLaw` and an independent `ξ_0` of law `noiseLaw` (covariance
  `B/64`): `firstObservationLaw` of Section 7 (this is also a conjunct of `FirstEnergyAdmissible.Stmt`);
* for `m < M`, `levelLaw … (m + 1)` is the law of `Tψ + ξ` with `ψ` of law `levelLaw … m` (read on the side
  `b · levelSide (m + 1)`) and an independent standard Gaussian field `ξ` (`stdGaussianField`), `T = blockAvg b`.
By induction on `m` (and the independence of the noises in the product measures) this is the push-forward statement:
`levelLaw … m` is the law of `T^m(Bφ + ξ_0) + ∑_{j=1}^m T^{m-j}ξ_j` under the spin law times independent noises. The recursive
form avoids a family of noises on tori of different sides.

Proof: `e.Rmap` is the logarithm of the Gaussian convolution of `e^{-H_m}` pushed forward by `T`: for a bounded `F`,
`∫ F(Tψ + ξ) dψ dξ ∝ ∫ F(φ') ∫ e^{-H_m(ψ) - ½|Tψ - φ'|²} dψ dφ' = ∫ F(φ') e^{-H_{m+1}(φ')} dφ'` (Fubini, the slices are
integrable by `FlowDomain.Stmt`), and normalising both sides. The case m = 0 follows by the completed square at paper lines
910–914 and quartic integrability, for every bare mass and g > 0. It holds for every `λ` and `g > 0` (the normalisers are
finite, `FlowDomain.Stmt`); the tuned torus of `T : TunedFlow D g` is the case `λ = T.lam M`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44

/-- **Background B1 (the observations form the chain)** (paper lines 278–284, 396, 592, 2488). For every `b, Q ≥ 1`, depth `M`,
bare mass `λ` and `g > 0`: the law of `φ_0` is the law of `Bφ + ξ_0` (`firstObservationLaw`: `φ` with the spin law `spinLaw`,
`ξ_0` an independent centred Gaussian field of covariance `B/64`), and for `m < M` the law of `φ_{m+1}` is the law of
`Tφ_m + ξ_{m+1}`, with `φ_m` of law `levelLaw … m` (transported to the side `b · levelSide (m + 1)` of the step) and
`ξ_{m+1}` an independent standard Gaussian field.

The statement reads the spin law (`torusGibbs`, a normalised tilt of Lebesgue measure), the first energy
(through the single-site potential `v(u) = -log ∫ e^{-32(s-u)² - λs²/2 - gs⁴/4} ds`), the energies `H_m` and their laws; it
concludes, for every bare mass and `g > 0`, that `e^{-E}` of the energy `E = gibbsEnergy` of `e.gibbs` has a finite positive
normaliser, that every single-site integrand of `v` is integrable, and `FlowInDomain` (every `e^{-H_m}` normalisable, every
step in the domain of `rgStep`; this is also given by the background `FlowDomain.Stmt`). -/
def LevelLawChain.Stmt : Prop :=
  ∀ (b Q M : ℕ) [NeZero b] [NeZero Q], ∀ mass g : ℝ, 0 < g →
    HasGibbsDensity (gibbsEnergy (levelSide Q b M 0) mass g) ∧
    FlowInDomain b Q M mass g ∧
    (∀ u : ℝ, Integrable (fun s : ℝ =>
      Real.exp (-32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4))) ∧
    levelLaw b Q M mass g 0 = firstObservationLaw (levelSide Q b M 0) mass g ∧
    ∀ (m : ℕ) (h : m + 1 ≤ M),
      levelLaw b Q M mass g (m + 1) =
        (((levelLaw b Q M mass g m).map fun ψ => ψ ∘ siteCast (levelSide_succ Q b M m h).symm).prod
            (stdGaussianField (TorusSite (levelSide Q b M (m + 1))))).map
          fun p => blockAvg b (levelSide Q b M (m + 1)) *ᵥ p.1 + p.2

/-- Check of the form: where the spin law exists (`e^{-E}` normalisable), the first observation law is that of
`Bφ + ξ_0` under the spin law of the torus of depth `M`. -/
theorem firstObservationLaw_levelSide (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (_h : HasGibbsDensity (gibbsEnergy (levelSide Q b M 0) mass g)) :
    firstObservationLaw (levelSide Q b M 0) mass g =
      ((spinLaw b Q M mass g).prod (noiseLaw (levelSide Q b M 0))).map
        fun p => smoothing (levelSide Q b M 0) *ᵥ p.1 + p.2 := rfl

end Phi44
