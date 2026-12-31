module

public import Phi44.Defs.S1314.Setup
public import Phi44.Statements.Foundations.P1b.Walk
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Lemma 13.3 (`l.kernel`): the kernel and the symbol

Split into three parts, all used separately: `KernelZ4.Stmt` (part (i) on `ℤ⁴`), `KernelTorus.Stmt` (parts (i) and (ii) on a
torus, for every torus Gibbs measure), `KernelTunedLimit.Stmt` (the bound `≤ R^{-2} + C` of (e.Abounds) on the tuned tori and the
convergence of the torus kernels); `KernelAndSymbol.Stmt` is their conjunction. The background `TorusLatticeWalkComparison.Stmt`
is (e.compare) between a torus and `ℤ⁴`, used for that convergence; the background `LatticeWalkSeriesDomain.Stmt` certifies the
series `walkKernel` and `expTail` that it reads.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44

/-- `|F|` as a complex function. -/
noncomputable def absFun {ι : Type*} (F : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ := fun φ => ((‖F φ‖ : ℝ) : ℂ)

/-- **Lemma 13.3 (i) on `ℤ⁴`** (`l.kernel`, paper line 4510, proof 4459–4467). Paper: "`𝖪_t(x) = −∂_t⟨φ(0), e^{t𝓛}φ(x)⟩`. We
have `𝖪_t(x) = 𝔼[υ_x(t)] ≥ 0`, `𝖪_t(x) = 𝖪_t(−x)` and `∑_x 𝖪_t(x) ≤ 1`. So the sum in (e.AR) converges absolutely." Here
(line 4474) `υ_x(t) = ∂φ(t,x)/∂φ(0,0)` solves `∂_tυ = Δυ − Vυ`, `V = λ_c + 3gφ²`, `υ(0) = δ₀`.

Lean form and differences.
* `⟨φ(0), e^{t𝓛}φ(x)⟩ = 𝔼[φ(0,0)φ(t,x)]` (`dynCorrelation`, Lemma 13.2); the products are integrable for `t ≥ 0`, and the
  correlation has the right derivative `−𝖪_t(x)` at every `t ≥ 0` (`HasDerivWithinAt` on `[0,∞)`; at `t > 0` this is the
  two-sided derivative, `[0,∞)` being a neighbourhood). `dynKernel` is the negative right derivative.
* `𝖪_t(x) = 𝔼[υ_x(t)]`: there is a first variation `υ` (`IsLatticeWalkSolution` with `V = λ_c + 3gφ²`, pathwise, in the class
  `∑_x e^{-|x|} sup_{s≤t} υ_x(s)² < ∞` of Lemma 13.1, where it is unique since `V ≥ λ_c`), with `υ_x(t)` integrable and
  `𝖪_t(x) = 𝔼[υ_x(t)]` for `t ≥ 0`.
* ADDED (lines 4474 and 4537, used in the proof of Lemma 13.7): the start `𝖪_0 = δ₀`, and all bounds for `t ≥ 0`.
* ADDED (the paper uses it through (e.walkbound), line 4476, in Lemma 13.7, line 4691):
  `𝖪_t(x) ≤ e^{|λ_c|t} P(Poisson(8t) ≥ |x|_∞)`. The proof uses (e.walkbound) of `Phi44.WalkBounds.Stmt` (Part I).
* ADDED ("So the sum in (e.AR) converges absolutely"): the integrand `dynLaplaceIntegrand` of (e.AR) is integrable
  on `(0,∞)` for every `R > 0` and real `p` (fields of `Phi44.SymbolWellDefined`; the rest is stated in Lemmas 13.7 and 13.8). -/
def KernelZ4.Stmt : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    -- the first variation, and `𝖪_t(x) = 𝔼[υ_x(t)]`
    (∃ υ : ℝ → Ω → Field,
      (∀ᵐ ω ∂P, IsLatticeWalkSolution (fun t x => criticalMass g + 3 * g * φ t ω x ^ 2) (fun t => υ t ω) ∧
        ∀ t, weightedPathSize (fun s => υ s ω) t < ⊤) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : Site, Integrable (fun ω => υ t ω x) P ∧ dynKernel φ P t x = ∫ ω, υ t ω x ∂P) ∧
    -- the correlation and its right derivative
    (∀ t : ℝ, 0 ≤ t → ∀ x : Site, Integrable (fun ω => φ 0 ω 0 * φ t ω x) P ∧
      HasDerivWithinAt (fun s => dynCorrelation φ P s x) (-dynKernel φ P t x) (Set.Ici 0) t) ∧
    -- the start `𝖪_0 = δ₀`
    (∀ x : Site, dynKernel φ P 0 x = if x = 0 then 1 else 0) ∧
    -- positivity, symmetry, the walk bound, the sum
    (∀ t : ℝ, 0 ≤ t →
      (∀ x : Site, 0 ≤ dynKernel φ P t x ∧ dynKernel φ P t x = dynKernel φ P t (-x) ∧
        dynKernel φ P t x ≤ Real.exp (|criticalMass g| * t) * poissonTail (8 * t) (siteNormInf x)) ∧
      Summable (dynKernel φ P t) ∧ ∑' x, dynKernel φ P t x ≤ 1) ∧
    -- the integral of (e.AR) exists
    ∀ R : ℝ, 0 < R → ∀ p : Fin 4 → ℝ, IntegrableOn (dynLaplaceIntegrand φ P R p) (Set.Ioi 0)

/-- **Lemma 13.3 (i), (ii) on a torus** (`l.kernel`, paper lines 4510–4530, proof 4458–4470).

Paper: (i) as on `ℤ⁴`; (ii) "On the tuned torus, for every real `p` and every `F` in the form domain of `ℋ(p)`,
`⟨F, ℋ(p)F⟩ ≥ ⟨|F|, ℋ(0)|F|⟩ ≥ 0` (e.absF). At the momenta of the torus, `1/𝒜_R(p) = ⟨1, (ℋ(p) + R^{-2})^{-1}1⟩`, that is,
`𝒜_R(p) = min{⟨F, (ℋ(p) + R^{-2})F⟩ : F in the form domain, 𝔼[F] = 1}` (e.varA). So `𝒜_R(p) ≥ 𝒜_R(0)`, `𝒜_R(p)` increases with
`R^{-2}`, and `R^{-2} ≤ 𝒜_R(p) ≤ R^{-2} + ω(p) + λ_M + 3g𝔼[φ(0)²] ≤ R^{-2} + C` (e.Abounds)."

Lean form and differences.
* STATED FOR EVERY TORUS of side `L`, every mass and every `g > 0`, and every solution of the torus dynamics started from the
  Gibbs measure: the proof uses only `ℋ ≥ 0` (Witten Laplacian), Kato's inequality and the trial function `1`. The last bound
  `≤ R^{-2} + C`, which needs the moments of the tuned torus, is in `KernelTunedLimit.Stmt`.
* (i) as in `KernelZ4.Stmt`: the first variation `υ` (`IsTorusWalkSolution` of Part I with `V = mass + 3gφ²`) with
  `𝖪_t(x) = 𝔼[υ_x(t)]`, the right derivative at every `t ≥ 0`, the start `𝖪_0 = δ₀` (line 4537: "the value `L⁴` at `t = 0`"),
  the walk bound (used at line 4691) and `∑_x 𝖪_t(x) ≤ 1`, all for `t ≥ 0`.
* `𝒜_R(p)` on the torus is `torusDynSymbol` (e.AR with the torus dynamics), at the momenta `p = 2πj/L`; the conclusion states
  that the integrand of (e.AR) is integrable on `(0,∞)`, that `𝒜_R(p)` is real and is the minimum (`IsLeast`) of
  `hpForm + R^{-2}‖F‖²` over the form domain with `𝔼[F] = 1`; `ω = latticeSymbol` (Part I).
* ADDED (paper line 362, used at lines 4551 and 4686–4696): the number `𝒜_R(p)` is the response number of Section 12, i.e. there
  is `Z_R` with `(−𝓛 + R^{-2})Z_R = 𝒜_R(p)X` and `𝔼[∂Z_R] = ∂X` (`IsResponse`, with the wave `X = wave j` and its
  gradient `waveCoeff j`). This identifies `torusDynSymbol` with the `A_R` of every response family. -/
def KernelTorus.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ) (φ : ℝ → Ω → TorusField L),
      IsTorusLangevinSolution L mass g (torusGibbs L mass g) ξ φ P →
    -- (i): the first variation, and `𝖪_t(x) = 𝔼[υ_x(t)]`
    (∃ υ : ℝ → Ω → TorusField L,
      (∀ᵐ ω ∂P, IsTorusWalkSolution L (fun t x => mass + 3 * g * φ t ω x ^ 2) (fun t => υ t ω)) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : TorusSite L,
        Integrable (fun ω => υ t ω x) P ∧ torusDynKernel φ P t x = ∫ ω, υ t ω x ∂P) ∧
    -- (i): the correlation, its right derivative, the start
    (∀ t : ℝ, 0 ≤ t → ∀ x : TorusSite L, Integrable (fun ω => φ 0 ω 0 * φ t ω x) P ∧
      HasDerivWithinAt (fun s => torusDynCorrelation φ P s x) (-torusDynKernel φ P t x) (Set.Ici 0) t) ∧
    (∀ x : TorusSite L, torusDynKernel φ P 0 x = if x = 0 then 1 else 0) ∧
    -- (i): positivity, symmetry, the walk bound, the sum
    (∀ t : ℝ, 0 ≤ t →
      (∀ x : TorusSite L, 0 ≤ torusDynKernel φ P t x ∧ torusDynKernel φ P t x = torusDynKernel φ P t (-x) ∧
        torusDynKernel φ P t x ≤ Real.exp (|mass| * t) * poissonTail (8 * t) (torusDistInf x 0)) ∧
      ∑ x, torusDynKernel φ P t x ≤ 1) ∧
    -- (ii), e.absF
    (∀ (p : Fin 4 → ℝ) (F : TorusField L → ℂ) (G : TorusField L → TorusSite L → ℂ),
      HpFormDomain L (torusGibbs L mass g) F G → ∃ G', HpFormDomain L (torusGibbs L mass g) (absFun F) G' ∧
        hpForm L (torusGibbs L mass g) mass g 0 (absFun F) G' ≤ hpForm L (torusGibbs L mass g) mass g p F G ∧
        0 ≤ hpForm L (torusGibbs L mass g) mass g 0 (absFun F) G') ∧
    -- (ii), e.varA, e.Abounds, monotonicity, and the response number
    ∀ R : ℝ, 0 < R → ∀ j : TorusSite L,
      IntegrableOn (torusLaplaceIntegrand φ P R j) (Set.Ioi 0) ∧
      (torusDynSymbol φ P R j).im = 0 ∧
      IsLeast {v : ℝ | ∃ F G, HpFormDomain L (torusGibbs L mass g) F G ∧ meanC (torusGibbs L mass g) F = 1 ∧
          v = hpForm L (torusGibbs L mass g) mass g (torusMomentum j) F G +
            (R ^ 2)⁻¹ * (sqNorm (torusGibbs L mass g) F).toReal} (torusDynSymbol φ P R j).re ∧
      (R ^ 2)⁻¹ ≤ (torusDynSymbol φ P R j).re ∧
      (torusDynSymbol φ P R j).re ≤ (R ^ 2)⁻¹ + latticeSymbol (torusMomentum j) + mass +
          3 * g * ∫ ψ, ψ 0 ^ 2 ∂torusGibbs L mass g ∧
      (torusDynSymbol φ P R 0).re ≤ (torusDynSymbol φ P R j).re ∧
      (∀ R' : ℝ, R ≤ R' → (torusDynSymbol φ P R' j).re ≤ (torusDynSymbol φ P R j).re) ∧
      ∃ Z Gz, IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) R (torusDynSymbol φ P R j).re Z Gz

/-- **Background: the walk series are the paper's objects** (paper lines 4474–4482, used with
`TorusLatticeWalkComparison.Stmt` at line 4539). `walkKernel t z = P(y_t = z)` for the walk `y` with
generator `Δ` and jump rate `8` started at the origin (line 4474), and `expTail t ρ = ∑_{k≥ρ}(8t)^k/k!` (line 4481), are real
`tsum`s, which are `0` when the series do not converge. This asserts, for `t ≥ 0`: the series of `walkKernel t z` converges to
it (Poisson(`8t`) number of jumps, `walkCount k z / 8^k` the probability that `k` jumps end at `z`) and it is `≥ 0`; the
`walkKernel t` sum to `1` over `ℤ⁴` (a probability distribution, `∑_z walkCount k z = 8^k`); the series of `expTail t ρ`
converges to it; and `s ↦ walkKernel s z` is continuous on `[0,∞)` (so the time integral of
`TorusLatticeWalkComparison.Stmt` is an integral of a continuous function). Proof: `walkCount k z ≤ 8^k`, the exponential
series (`Real.summable_pow_div_factorial`) as a majorant, uniform on bounded times, and Tonelli. -/
def LatticeWalkSeriesDomain.Stmt : Prop :=
  (∀ z : Site, ContinuousOn (fun s => walkKernel s z) (Set.Ici 0)) ∧
  ∀ t : ℝ, 0 ≤ t →
    (∀ z : Site, 0 ≤ walkKernel t z ∧
      HasSum (fun k : ℕ => Real.exp (-(8 * t)) * (8 * t) ^ k / (k.factorial : ℝ) *
        ((walkCount k z : ℝ) / 8 ^ k)) (walkKernel t z)) ∧
    HasSum (walkKernel t) 1 ∧
    ∀ ρ : ℕ,
      HasSum (fun k : ℕ => if ρ ≤ k then (8 * t) ^ k / (k.factorial : ℝ) else 0) (expTail t ρ)

/-- **Background: (e.compare) between a torus and `ℤ⁴`** (paper line 4481, used at line 4539 in the proof of Lemma 13.3 (i):
"By Lemma 13.1 and (e.compare), `𝖪_t(x)` on the tori converges to `𝔼[υ_x(t)]` on `ℤ⁴`"). Paper:
"For two dynamics with masses `λ, λ'` and potentials `V, V'`, we split the paths according to whether they leave the ball of
radius `ρ` before the time `t`, and get `∑_x 𝔼|υ_x − υ'_x|(t) ≤ e^{(|λ|+|λ'|)t}(t sup_{t'≤t, |z|_1≤ρ} 𝔼|V − V'|(t',z) +
2∑_{k≥ρ}(8t)^k/k!)`."

Lean form and differences. `Phi44.WalkBounds.Stmt` (Part I) compares a torus with a killed box; at line 4539 the second
dynamics lives on `ℤ⁴`, where the first variation is `IsLatticeWalkSolution` (unique in the class `weightedPathSize < ∞` of
Lemma 13.1). This statement is the comparison of a torus of side `L > 2ρ + 2` with `ℤ⁴`, pathwise and POINTWISE at the
sites `|x|_1 ≤ ρ` (the use reads one fixed site, uniformly for bounded times), with the walk-weighted time integral of
`|V − V'|` over the ball `|z|_1 ≤ ρ` (which lies in `box ρ`) in place of `t sup 𝔼|V − V'|`, which it implies after taking
expectations (`∑_z P(y_{t'} = z) ≤ 1`). The potentials are continuous and bounded below on `[0,∞)` only (the values of a
solution at negative times are unconstrained). Proof: the Feynman–Kac representation (e.walkbound) of both solutions,
coupled through one walk up to its exit from the ball; paths that stay inside have equal endpoints under `x ↦ x mod L`
(since `L > 2ρ + 2`), and the difference of their weights is at most the exponential prefactor times `∫₀ᵗ|V − V'|`; paths
that leave need at least `ρ` jumps and contribute the Poisson tail twice. ADDED: the
integrand `D` of the time integral is interval integrable on `[0,t]` (it is continuous there), so that the integral is the
paper's and can be integrated against the coupled realizations at line 4539; the series `walkKernel`, `expTail` are certified
by `LatticeWalkSeriesDomain.Stmt`. -/
def TorusLatticeWalkComparison.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (ρ : ℕ), 2 * ρ + 2 < L →
    ∀ (lam lam' : ℝ) (V υ : ℝ → TorusField L) (V' υ' : ℝ → Field),
      (∀ x, ContinuousOn (fun t => V t x) (Set.Ici 0)) →
      (∀ t, 0 ≤ t → ∀ x, lam ≤ V t x) → IsTorusWalkSolution L V υ →
      (∀ x, ContinuousOn (fun t => V' t x) (Set.Ici 0)) →
      (∀ t, 0 ≤ t → ∀ x, lam' ≤ V' t x) → IsLatticeWalkSolution V' υ' →
      (∀ t, 0 ≤ t → weightedPathSize υ' t < ⊤) →
      ∀ t : ℝ, 0 ≤ t →
        let D := fun s : ℝ => ∑ z ∈ (box ρ).filter (fun z => siteDistOne z 0 ≤ ρ),
          walkKernel s z * |V s (toTorusSite L z) - V' s z|
        IntervalIntegrable D volume 0 t ∧
          ∀ x : Site, siteDistOne x 0 ≤ ρ →
            |υ t (toTorusSite L x) - υ' t x| ≤
              Real.exp ((|lam| + |lam'|) * t) * ((∫ s in (0 : ℝ)..t, D s) + 2 * expTail t ρ)

/-- **Lemma 13.3, tuned tori** (`l.kernel`, paper lines 4511, 4522–4529 and proof 4458–4470): the last bound of (e.Abounds),
`λ_M + 3g𝔼[φ(0)²] ≤ C`, and "As `M → ∞` the torus kernels converge to that of `ℤ⁴`, uniformly for bounded `t`".

Lean form: in the setup of Sections 13–14 (`TunedSetup.Eventually`); `C` depends on the setup only (`C(F)` via
moments), then `g` small. Convergence: for every solution of the critical dynamics on `ℤ⁴` and every family of stationary
solutions on the tuned tori of depth `M ≥ 1` (each on its own probability space: the kernel depends on the law only; the tuned
masses of `T : TunedFlow D g` are constrained at `M ≥ 1` only), every time horizon
`t₀ ≥ 0` and site `x`, `sup_{t∈[0,t₀]} |𝖪^M_t(x mod L) − 𝖪_t(x)| → 0` (`t = 0` included). The proof uses
Lemma 13.1, the stationarity of the torus dynamics (`TorusLangevinStationaryReversible.Stmt`) and (e.compare) between a torus
and `ℤ⁴` (`TorusLatticeWalkComparison.Stmt`: the comparison of `Phi44.WalkBounds.Stmt` is between a
torus and a killed box, not the second domain at line 4539). -/
def KernelTunedLimit.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
    (∀ M : ℕ, 1 ≤ M → T.lam M + 3 * g * ∫ ψ, ψ 0 ^ 2 ∂T.gibbs M ≤ C) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
    ∀ (Ωs : ℕ → Type) [∀ M, MeasurableSpace (Ωs M)] (Ps : ∀ M, Measure (Ωs M)) [∀ M, IsProbabilityMeasure (Ps M)]
      (ξs : ∀ M, (ℝ × TorusSite (D.side M) → ℝ) → Ωs M → ℝ) (φs : ∀ M, ℝ → Ωs M → TorusField (D.side M)),
      (∀ M, 1 ≤ M → IsTorusLangevinSolution (D.side M) (T.lam M) g (T.gibbs M) (ξs M) (φs M) (Ps M)) →
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : Site,
        Tendsto (fun M => ⨆ t ∈ Set.Icc 0 t₀,
          ENNReal.ofReal |torusDynKernel (φs M) (Ps M) t (toTorusSite (D.side M) x) - dynKernel φ P t x|) atTop (𝓝 0)

/-- **Lemma 13.3** (`l.kernel`, paper lines 4509–4530, "The kernel and the symbol"): the conjunction of its three parts. -/
def KernelAndSymbol.Stmt : Prop := KernelZ4.Stmt ∧ KernelTorus.Stmt ∧ KernelTunedLimit.Stmt

end Phi44
