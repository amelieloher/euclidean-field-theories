module

public import Phi44.Defs.P1b.Critical
public import Phi44.Defs.S7.FirstEnergy

/-!
# The Langevin dynamics on a torus, the box of a torus, and the kernels `𝖪_t` (paper, Section 13.1, lines 4450–4540)

Line 4378: "On the tuned torus of depth `M`, (e.langevin) with the mass `λ_M` is a finite system with smooth coefficients, and
its solution started from the Gibbs measure is stationary and reversible. We compare two solutions `φ`, `φ'` of (e.langevin) …
on `ℤ⁴` or on tori identified with boxes centred at the origin." Line 4394: "We use one white noise for all tori."

* `torusNoiseIntensity L = Leb|_{[0,∞)} ⊗ counting` on `[0,∞) × (ℤ/Lℤ)⁴`; `torusTimeSiteIndicator t x = 1_{[0,t]×{x}}`.
* `IsTorusLangevinSolution L m g μ ξ φ P`: `φ` solves `∂_tφ = Δφ − mφ − gφ³ + √2ξ` on the torus of side `L` (the same encoding
  as `Phi44.IsLangevinSolution` of `Phi44.Defs.P1b.Dynamics`: integral form, white noise, initial law `μ` independent of
  the values of the noise on `L²` (`noiseLpCoordinates`; independence of the whole map
  `h ↦ ξ(h)` would exclude solutions driven by the paper's noise), continuous paths). No growth class is needed: the system
  is finite.
* `boxCoord L` and `toTorusSite L`: the identification of the torus of side `L` with the box
  `{x ∈ ℤ⁴ : −⌊L/2⌋ ≤ x_k < L − ⌊L/2⌋}` centred at the origin (for even `L`, `[−L/2, L/2)⁴`), and the reduction `x ↦ x mod L`,
  which is a bijection from the box onto the torus.
* `restrictNoise L ξ`: the white noise of the torus cut out of the white noise `ξ` of `ℤ⁴` on the box ("one white noise for
  all tori"): `ξ_L(h) = ξ(h̃)`, `h̃(t, x) = h(t, x mod L)` on the box and `0` outside.
* `dynKernel φ P t x = 𝖪_t(x) = −∂_t 𝔼[φ(0,0)φ(t,x)]` (Lemma 13.3, line 4511; by Lemma 13.2, `𝔼[φ(0,0)φ(t,x)] =
  ⟨φ(0), e^{t𝓛}φ(x)⟩`), and `torusDynKernel` on the torus. The derivative is the right derivative (`derivWithin` on
  `[0,∞)`, as `dynLaplaceIntegrand` of Part I): the values of a solution at negative times
  are unconstrained, and the proof of Lemma 13.3 reads the kernel at `t = 0` (`𝖪_0 = δ_0`, lines 4474, 4537). Junk value `0`
  where the correlation has no right derivative; Lemma 13.3 (`Phi44.KernelAndSymbol.Stmt`) states that it has one.
* `IsLatticeWalkSolution V υ`: `υ` solves `∂_tυ = Δυ − Vυ` on `ℤ⁴` for `t ≥ 0` with `υ(0) = δ₀` (line 4474), the `ℤ⁴` analogue
  of `Phi44.IsTorusWalkSolution` of Part I (`Phi44.Statements.Foundations.P1b.Walk`). With `V = λ + 3gφ²` it is the equation of the
  first variation `υ_x(t) = ∂φ(t,x)/∂φ(0,0)` of the dynamics (line 4474).
* `torusDynSymbol φ P R j = 𝒜_R(p)` on the torus at the momentum `p = 2πj/L` (e.AR, line 219, on the torus): the inverse of
  `−∫₀^∞ e^{-t/R²} ∑ₓ e^{-ip·x} ∂_t𝔼[φ(0,0)φ(t,x)] dt` (integrand `torusLaplaceIntegrand`), complex as written. Lemma 13.3
  (`KernelTorus.Stmt`) states that the integrand is integrable and that the symbol is real and at least `R^{-2}`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The dynamics on a torus -/

/-- The intensity `Leb|_{[0,∞)} ⊗ counting` of white noise on `[0,∞) × (ℤ/Lℤ)⁴`. -/
def torusNoiseIntensity (L : ℕ) : Measure (ℝ × TorusSite L) :=
  (volume.restrict (Set.Ici (0 : ℝ))).prod Measure.count

/-- `1_{[0,t] × {x}}` on `[0,∞) × (ℤ/Lℤ)⁴`. -/
def torusTimeSiteIndicator {L : ℕ} (t : ℝ) (x : TorusSite L) : ℝ × TorusSite L → ℝ :=
  (Set.Icc 0 t ×ˢ {x}).indicator 1

/-- The drift `Δφ − mφ − gφ³` of (e.langevin) on the torus of side `L`, with the mass `m`. -/
def torusLangevinDrift (L : ℕ) [NeZero L] (m g : ℝ) (φ : TorusField L) (x : TorusSite L) : ℝ :=
  (laplacian L *ᵥ φ) x - m * φ x - g * φ x ^ 3

/-- `φ` solves (e.langevin) `∂_tφ = Δφ − mφ − gφ³ + √2ξ` on the torus of side `L` (line 4452), driven by the white noise `ξ`
on `[0,∞) × (ℤ/Lℤ)⁴`, with initial law `μ` independent of the values of `ξ` on `L²` (`noiseLpCoordinates`) and continuous
paths: for each `t ≥ 0` and site `x`, a.s. `φ(t,x) = φ(0,x) + ∫₀ᵗ (Δφ − mφ − gφ³)(s,x) ds + √2 ξ(1_{[0,t]×{x}})`. -/
structure IsTorusLangevinSolution (L : ℕ) [NeZero L] (m g : ℝ) (μ : Measure (TorusField L))
    (ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ) (φ : ℝ → Ω → TorusField L) (P : Measure Ω) : Prop where
  noise : IsWhiteNoise (torusNoiseIntensity L) ξ P
  initial_law : HasLaw (φ 0) μ P
  indep : IndepFun (φ 0) (noiseLpCoordinates (torusNoiseIntensity L) ξ) P
  continuous : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun t => φ t ω x) (Set.Ici 0)
  integral_eq : ∀ t, 0 ≤ t → ∀ x, ∀ᵐ ω ∂P,
    φ t ω x = φ 0 ω x + (∫ s in (0 : ℝ)..t, torusLangevinDrift L m g (φ s ω) x) +
      √2 * ξ (torusTimeSiteIndicator t x) ω

/-! ### Tori as boxes of `ℤ⁴`, one noise for all tori -/

/-- The site `x` of `ℤ⁴` lies in the box `−⌊L/2⌋ ≤ x_k < L − ⌊L/2⌋` centred at the origin, which represents the torus of
side `L` (line 4452: "tori identified with boxes centred at the origin"). -/
def InTorusBox (L : ℕ) (x : Site) : Prop :=
  ∀ k, -((L / 2 : ℕ) : ℤ) ≤ x k ∧ x k < (L : ℤ) - ((L / 2 : ℕ) : ℤ)

instance (L : ℕ) (x : Site) : Decidable (InTorusBox L x) := by
  unfold InTorusBox; infer_instance

/-- The reduction `x ↦ x mod L` of a site of `ℤ⁴` to the torus of side `L`. -/
def toTorusSite (L : ℕ) (x : Site) : TorusSite L := fun k => (x k : ZMod L)

/-- The white noise of the torus of side `L` cut out of the white noise `ξ` of `ℤ⁴` on the box `InTorusBox L` (line 4468, "one
white noise for all tori"): `ξ_L(h) = ξ(h̃)` with `h̃(t, x) = h(t, x mod L)` for `x` in the box and `0` outside. -/
def restrictNoise (L : ℕ) (ξ : (ℝ × Site → ℝ) → Ω → ℝ) : (ℝ × TorusSite L → ℝ) → Ω → ℝ :=
  fun h => ξ fun z => if InTorusBox L z.2 then h (z.1, toTorusSite L z.2) else 0

/-! ### Correlations, kernels and the symbol -/

/-- The kernel `𝖪_t(x) = −∂_t 𝔼[φ(0,0)φ(t,x)]` of a process on `ℤ⁴` (Lemma 13.3, line 4511), with the right derivative. -/
def dynKernel (φ : ℝ → Ω → Field) (P : Measure Ω) (t : ℝ) (x : Site) : ℝ :=
  -derivWithin (fun s => dynCorrelation φ P s x) (Set.Ici 0) t

/-- `𝔼[φ(0,0)φ(t,x)]` for a process on the torus of side `L`. -/
def torusDynCorrelation {L : ℕ} (φ : ℝ → Ω → TorusField L) (P : Measure Ω) (t : ℝ) (x : TorusSite L) : ℝ :=
  ∫ ω, φ 0 ω 0 * φ t ω x ∂P

/-- The kernel `𝖪_t(x) = −∂_t 𝔼[φ(0,0)φ(t,x)]` of a process on the torus (Lemma 13.3, line 4511), with the right
derivative. -/
def torusDynKernel {L : ℕ} (φ : ℝ → Ω → TorusField L) (P : Measure Ω) (t : ℝ) (x : TorusSite L) : ℝ :=
  -derivWithin (fun s => torusDynCorrelation φ P s x) (Set.Ici 0) t

/-- The integrand `e^{-t/R²} ∑ₓ e^{-ip·x} 𝖪_t(x)` of e.AR (line 219) on the torus of side `L` at the momentum `p = 2πj/L`
(`e^{-ip·x} = e^{-i wavePhase j x}`). -/
def torusLaplaceIntegrand {L : ℕ} [NeZero L] (φ : ℝ → Ω → TorusField L) (P : Measure Ω) (R : ℝ) (j : TorusSite L)
    (t : ℝ) : ℂ :=
  (Real.exp (-t / R ^ 2) : ℂ) *
    ∑ x : TorusSite L, Complex.exp (-(Complex.I * (wavePhase j x : ℂ))) * (torusDynKernel φ P t x : ℂ)

/-- `1/𝒜_R(p) = −∫₀^∞ e^{-t/R²} ∑ₓ e^{-ip·x} ∂_t𝔼[φ(0,0)φ(t,x)] dt = ∫₀^∞ e^{-t/R²} ∑ₓ e^{-ip·x} 𝖪_t(x) dt` on the torus of
side `L` at the momentum `p = 2πj/L` (e.AR, line 219, on the torus). -/
def torusDynSymbolInv {L : ℕ} [NeZero L] (φ : ℝ → Ω → TorusField L) (P : Measure Ω) (R : ℝ) (j : TorusSite L) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), torusLaplaceIntegrand φ P R j t

/-- The symbol `𝒜_R(p)` of the dynamics on the torus at the momentum `p = 2πj/L` (e.AR on the torus; real by Lemma 13.3). -/
def torusDynSymbol {L : ℕ} [NeZero L] (φ : ℝ → Ω → TorusField L) (P : Measure Ω) (R : ℝ) (j : TorusSite L) : ℂ :=
  (torusDynSymbolInv φ P R j)⁻¹

/-- Check: at `t > 0` the kernel is the negative two-sided derivative (`[0,∞)` is a neighbourhood of `t`). -/
theorem dynKernel_eq_neg_deriv (φ : ℝ → Ω → Field) (P : Measure Ω) {t : ℝ} (ht : 0 < t) (x : Site) :
    dynKernel φ P t x = -deriv (fun s => dynCorrelation φ P s x) t := by
  rw [dynKernel, derivWithin_of_mem_nhds (Ici_mem_nhds ht)]

/-! ### The first variation on `ℤ⁴` -/

/-- `υ` solves `∂_tυ = Δυ − Vυ` on `ℤ⁴` (right derivative at `t = 0`) with `υ(0) = δ₀` (line 4474): the `ℤ⁴` analogue of
`Phi44.IsTorusWalkSolution` of Part I. With `V = λ + 3gφ²` this is the equation of the first variation
`υ_x(t) = ∂φ(t,x)/∂φ(0,0)` of the dynamics (line 4474). -/
def IsLatticeWalkSolution (V υ : ℝ → Field) : Prop :=
  υ 0 = Pi.single 0 1 ∧ ∀ (x : Site) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (fun s => υ s x) (latticeLaplacian (υ t) x - V t x * υ t x) (Set.Ici 0) t

end Phi44
