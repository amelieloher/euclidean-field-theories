module

public import Phi44Eps.Defs.S18A.StaticCorrelation
public import Phi44Eps.Defs.S17.Definitions
public import Phi44Eps.Defs.S15.CriticalLimit

/-!
# Section 18.1 and 18.2: the cost of a block, the limit of the static correlation (paper, lines 7567–7815)

* `BlockDiffusionFacts.partProcess.Stmt`, `.partSpectral.Stmt`, `.partResolvent.Stmt`: the facts of lines 7571–7594 on the diffusion of a block, without constants.
* `BlockSizes.Stmt`: e.exist.V and e.exist.var, used in the proofs of 18.1 and 18.2.
* `CostComparison.Stmt`: e.exist.slow for tori.
* `BlockCost.Stmt`: Proposition 18.1.
* `FrozenDriftApproximation.Stmt`: Step 1 of the proof of Proposition 18.2 (e.exist.discrete).
* `FrozenCorrStationary.Stmt`: Steps 2 to 4 of that proof.
* `StaticCorrStationary.Stmt`: Proposition 18.2.

`staticCorr N ε g lam r K ω` is `S_{r,K}(ω)`, and `R = r e^K`. The names `K` (block length, a real number) and `K₀ : GoodTorusConstants` are different things.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Matrix InnerProductSpace Topology

namespace Phi44Eps

/-! ### The diffusion of a block -/

/-- **The diffusion of a block** (unnumbered facts, lines 7571–7583). Paper: "Let `(h(t))_{t≥0}` be the stationary diffusion which is reversible for this law and has the mobility `D_{r,R}`"; "`f(h_r) = 𝔼_R[⟨v,φ⟩ | h_r]`"; "Since `f(h_r)`
has mean zero".

Form. No constants: every torus, every mass, `0 < r < R`. The solution exists; every solution is stationary and reversible, and its time correlation is `blockTimeCorr`, the number in the definition of `S_{r,K}`. The denominator `𝔼[f(h_r)²]` is
positive (rule J). That `f` is the conditional mean is Lemma 9.7(i) (`ObservationTower.Stmt` of Section 16). -/
def BlockDiffusionFacts.partProcess.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r R : ℝ), ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsFerroParam g (-lam) → 0 < r → r < R →
    let μ := blockObsLaw N ε g lam r R
    let f := farPrediction N ε g lam r R
    IsProbabilityMeasure μ ∧ (blockWindow N ε r R).PosDef ∧ (∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp f p μ) ∧ ∫ h, f h ∂μ = 0 ∧ 0 < ∫ h, f h ^ 2 ∂μ ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : TorusSite N → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → TorusField N),
      IsProbabilityMeasure P ∧ IsBlockDiffusion N ε g lam r R W φ P) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : TorusSite N → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → TorusField N),
      IsBlockDiffusion N ε g lam r R W φ P → IsStationaryProcess φ P ∧ IsReversibleProcess φ P ∧
        ∀ t : ℝ≥0, Integrable (fun ω => f (φ 0 ω) * f (φ t ω)) P ∧ observableCorr φ P f f t = blockTimeCorr N ε g lam r R t

/-- **The spectral measure of the static correlation** (e.exist.slope, line 7588, and line 7590). Paper: "By the spectral theorem there is a probability measure `μ` on `[0,∞)` such that `S_{r,K}(ω) = ∫ ω/(ω+x) μ(dx)`, and hence
`0 ≤ ω ∂_ω S_{r,K}(ω) ≤ ¼`. Since `f(h_r)` has mean zero and only constants have energy zero, `S_{r,K}` increases from `0` to `1`."

Form. `μ({0}) = 0` is the reason why `S → 0` as `ω ↓ 0`; it is asserted. The integral over `t` in the definition of `S` converges. -/
def BlockDiffusionFacts.partSpectral.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r K : ℝ), ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsFerroParam g (-lam) → 0 < r → 0 < K →
    let S := staticCorr N ε g lam r K
    (∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Set.Iic 0) = 0 ∧ ∀ ω : ℝ, 0 < ω → S ω = ∫ x, ω / (ω + x) ∂ν) ∧
    (∀ ω : ℝ, 0 < ω → IntegrableOn (fun t => Real.exp (-ω * t) * blockTimeCorr N ε g lam r (r * Real.exp K) t) (Set.Ioi 0) ∧
      DifferentiableAt ℝ S ω ∧ 0 ≤ ω * deriv S ω ∧ ω * deriv S ω ≤ 1 / 4) ∧
    StrictMonoOn S (Set.Ioi 0) ∧ Tendsto S (𝓝[>] 0) (𝓝 0) ∧ Tendsto S atTop (𝓝 1)

/-- **The static correlation and the resolvent** (e.exist.max, line 7592, and the identity of line 7674). Paper: "for every `u` in the domain of `𝒬`,
`(𝔼_R[f(h_r)u(h_r)])² ≤ S_{r,K}(ω) 𝔼_R[f(h_r)²] (𝔼_R[u(h_r)²] + ω⁻¹ 𝒬(u))`", where `𝒬(u) = 𝔼_R[⟨∂u(h_r), D_{r,R} ∂u(h_r)⟩]`; and for the resolvent `w₀` of the diffusion at the rate `ω`, applied to `f`:
"`𝔼_R[w₀(h_r)²] + ω⁻¹𝒬(w₀) = 𝔼_R[f(h_r)w₀(h_r)] = S_{r,K}(ω) 𝔼_R[f(h_r)²]`".

Form. `w₀ = ω(ω - 𝓛)⁻¹ f` is `diffusionResolvent`. `V` is the gradient `∂u`. -/
def BlockDiffusionFacts.partResolvent.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r K ω : ℝ), ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsFerroParam g (-lam) → 0 < r → 0 < K → 0 < ω →
    let R := r * Real.exp K
    let μ := blockObsLaw N ε g lam r R
    let f := farPrediction N ε g lam r R
    let Ef : ℝ := ∫ h, f h ^ 2 ∂μ
    let Q : Lp (EuclideanSpace ℝ (TorusSite N)) 2 μ → ℝ := fun V => ∫ h, (V h).ofLp ⬝ᵥ (blockWindow N ε r R *ᵥ (V h).ofLp) ∂μ
    let w₀ : Lp ℝ 2 μ := diffusionResolvent (blockRoot N ε r R) μ ω (farClass N ε g lam r R)
    (∀ u V, InFormDomain μ u V → (∫ h, f h * u h ∂μ) ^ 2 ≤ staticCorr N ε g lam r K ω * Ef * ((∫ h, u h ^ 2 ∂μ) + ω⁻¹ * Q V)) ∧
    ∫ h, f h * w₀ h ∂μ = staticCorr N ε g lam r K ω * Ef ∧
    ∃ V₀, InFormDomain μ w₀ V₀ ∧ (∫ h, w₀ h ^ 2 ∂μ) + ω⁻¹ * Q V₀ = ∫ h, f h * w₀ h ∂μ

/-! ### Sizes -/

/-- **Sizes in a block** (intermediate statement: e.exist.V, line 7618, and e.exist.var, line 7623; the proofs of 18.1 and 18.2 use them). Paper: with `v̂ = K_R^{1/2}δ₀`, `v = K_R^{1/2}v̂` and `V = Var_R(⟨v,φ⟩)`,
"`cR⁻³ ≤ |v|² ≤ |v̂|² ≤ CR⁻³` and `cR^{α-3} ≤ V ≤ CR^{α-3}`", "`V - 𝔼_R[f(h_r)²] = 𝔼_R[⟨v,G_r(h_r)v⟩] ≤ χ_r|v|² ≤ Ce^{-αK}V`".

Form. For `4s₀ ≤ r ≤ R` on a torus that is good up to `CR`; `e^{-αK} = (r/R)^α`. The constants are absolute (line 5982) and do not depend on `ḡ`, `s₀`. -/
def BlockSizes.Stmt : Prop :=
  ForObsSettings fun _ C M _ Rmax =>
    ∀ r R : ℝ, 4 * M.s₀ ≤ r → r ≤ R → C * R ≤ Rmax →
      let v := farWave M.N R
      let V : ℝ := Var[fun φ => v ⬝ᵥ φ; torusCutLaw M.N M.ε M.g M.lam R 0]
      let Ef : ℝ := ∫ h, farPrediction M.N M.ε M.g M.lam r R h ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R
      v = M.smooth R *ᵥ halfSmoothKernel M.N R ∧
      C⁻¹ * R ^ (-3 : ℝ) ≤ sqNorm v ∧ sqNorm v ≤ sqNorm (halfSmoothKernel M.N R) ∧ sqNorm (halfSmoothKernel M.N R) ≤ C * R ^ (-3 : ℝ) ∧
      C⁻¹ * R ^ (M.α - 3) ≤ V ∧ V ≤ C * R ^ (M.α - 3) ∧
      0 ≤ V - Ef ∧ V - Ef ≤ C * (r / R) ^ M.α * V

/-! ### Growth of the cost on a torus -/

/-- **The cost grows slowly** (e.exist.slow, line 7829, on tori). Paper: "For `4s₀ ≤ r ≤ R` and tori that are good up to `CR` we have `c N_r ≤ N_R ≤ C (R/r)^{Cḡ} N_r` and `c ≤ N_r < ∞`".

Form. Inequalities in `[0,∞]`, with `c = C⁻¹`. The constant `C₀` in the exponent is that of Proposition 16.8(ii) and does not depend on `Λ`; so `C₀ḡ` is as small as one likes. -/
def CostComparison.Stmt : Prop :=
  ∀ K₀ : GoodTorusConstants, ∃ C₀ : ℝ, 0 < C₀ ∧ ForJunctionSettingsWith K₀ fun C J M Rmax =>
    ∀ r R : ℝ, 4 * M.s₀ ≤ r → r ≤ R → C * R ≤ Rmax →
      M.cost r ≤ .ofReal C * M.cost R ∧ M.cost R ≤ .ofReal (C * (R / r) ^ (C₀ * J.gbar)) * M.cost r ∧ .ofReal C⁻¹ ≤ M.cost r ∧ M.cost r < ⊤

/-! ### Proposition 18.1 -/

/-- **Proposition 18.1, The cost of a block** (`p.exist.block`, line 7598). Paper: "There are absolute constants `C` and `K_min` such that the following holds for `K ≥ K_min` and `r ≥ 4s₀`, on every torus that is good up to `Cre^K`. If `ω > 0`
satisfies `1/16 ≤ S_{r,K}(ω) ≤ 1/8`, then `|log(N_{re^K}/N_r) + αK + log ω| ≤ C + C log(1+K)`."

Form. One number serves as `C` and as `K_min`: the statement is monotone in both. It is chosen after `k` and `Λ` (lines 7565, 7688, 7716) and depends neither on `s₀` nor on `ε`, `g`, `r`, `K`. That the two costs are positive and finite is asserted,
so that the logarithm is the paper's (rule J). -/
def BlockCost.Stmt : Prop :=
  ∀ K₀ : GoodTorusConstants, ForJunctionSettingsWith K₀ fun C _ M Rmax =>
    ∀ r K ω : ℝ, 4 * M.s₀ ≤ r → C ≤ K → C * (r * Real.exp K) ≤ Rmax → 0 < ω → staticCorr M.N M.ε M.g M.lam r K ω ∈ Set.Icc (1 / 16 : ℝ) (1 / 8) →
      M.cost r ∈ Set.Ioo 0 ⊤ ∧ M.cost (r * Real.exp K) ∈ Set.Ioo 0 ⊤ ∧
      |Real.log ((M.cost (r * Real.exp K)).toReal / (M.cost r).toReal) + M.α * K + Real.log ω| ≤ C + C * Real.log (1 + K)

/-! ### Proposition 18.2 -/

/-- **The recursion with a frozen drift** (intermediate statement: e.exist.discrete, line 7770, Step 1 of the proof of Proposition 18.2). Paper: "for every `J ≥ 1`,
`|S_{r,K}(ω) - ∑_{j<J} (e^{-ωjσ} - e^{-ω(j+1)σ}) 𝔼[f(h^{(0)})f(h^{(j)})]/𝔼[f(h^{(0)})²]| ≤ e^{-ωJσ} + C_K σ^{1/2} e^{2Jσ}`. The right side does not depend on `r`, on `g` or on the torus."

Form. `0 < σ ≤ 1`, and `𝔼[f(h^{(0)})f(h^{(j)})]` is `frozenCorr`. `K ≥ K_min` as in Proposition 18.2: the lower bound of `𝔼[f(h^{(0)})²]` needs it. `C_K` depends on `K` (and on `K₀`), the thresholds `ḡ₀`, `R_*`, `ε_*` do not. The torus is good up to
`C_K re^K`. -/
def FrozenDriftApproximation.Stmt : Prop :=
  ∀ K₀ : GoodTorusConstants, ∃ (Kmin : ℝ) (C : ℝ → ℝ), (∀ K, 0 < C K) ∧ ∃ gbar₀ : ℝ, 0 < gbar₀ ∧ ∀ᶠ Rstar in atTop, ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (M : ObsModel) (gbar Rmax : ℝ), gbar ≤ gbar₀ → ObsSetting K₀ Rstar εstar gbar Rmax M →
      ∀ K r ω σ : ℝ, Kmin ≤ K → 4 * M.s₀ ≤ r → C K * (r * Real.exp K) ≤ Rmax → 0 < ω → 0 < σ → σ ≤ 1 → ∀ J : ℕ, 1 ≤ J →
        let F : ℕ → ℝ := frozenCorr M.N M.ε M.g M.lam r (r * Real.exp K) σ
        |staticCorr M.N M.ε M.g M.lam r K ω - ∑ j ∈ Finset.range J, (Real.exp (-ω * (j * σ)) - Real.exp (-ω * ((j + 1) * σ))) * (F j / F 0)| ≤
          Real.exp (-ω * (J * σ)) + C K * √σ * Real.exp (2 * (J * σ))

/-- **The frozen correlations converge** (intermediate statement: Steps 2 to 4 of the proof of Proposition 18.2, line 7812). Paper: "it follows that `r^{3-α} 𝔼[f(h^{(0)})f(h^{(j)})]` converges. […] So the limit depends only on `ε`, `K`, `σ` and `j`. For `j = 0` it is
positive".

Form. The limit is written as in Proposition 18.2; the paper says "along every sequence of lengths and tori with e.exist.W". The number `ρ` is chosen before the coupling. The factor `r^{3-α}` is kept, so that the case `j = 0` has a content. -/
def FrozenCorrStationary.Stmt : Prop :=
  ∃ Kmin εstar : ℝ, 0 < Kmin ∧ 0 < εstar ∧ ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ K σ : ℝ, Kmin ≤ K → 0 < σ → σ ≤ 1 → ∃ ρ : ℕ → ℝ, 0 < ρ 0 ∧ ∀ g : ℝ≥0∞, 0 < g →
    ∀ (j : ℕ) (η : ℝ), 0 < η → ∀ᶠ r : ℝ in atTop, CloseToCriticality ε g fun lam n => |r ^ (3 - alphaExp ε) * frozenCorr n ε g lam r (r * Real.exp K) σ j - ρ j| ≤ η

/-- **Proposition 18.2, The static correlation becomes stationary** (`p.exist.limit`, line 7728). Paper: "Let `0 < ε < ε_*`, `K ≥ K_min` and `ω > 0`. There is a number `S_K(ω)`, which depends on `ε`, `K` and `ω` only, such that for every `0 < g ≤ ∞`,
`lim_{r→∞} limsup_{λ↓λ_c} limsup_{n→∞} |S_{r,K}(ω) - S_K(ω)| = 0`."

Form. The iterated limit is written out: for every accuracy `η > 0` and all large `r` (depending on `ε`, `K`, `ω`, `g`, `η`) the bound `η` holds close to criticality (line 5459). This is equivalent, and it does not read a limsup of real numbers
that might be unbounded. `K_min` and `ε_*` do not depend on `K`, `ω`. No number of Sections 16 and 17 occurs, since `S_{r,K}` does not depend on `s₀`. -/
def StaticCorrStationary.Stmt : Prop :=
  ∃ Kmin εstar : ℝ, 0 < Kmin ∧ 0 < εstar ∧ ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ K : ℝ, Kmin ≤ K → ∀ ω : ℝ, 0 < ω → ∃ S : ℝ, ∀ g : ℝ≥0∞, 0 < g →
    ∀ η : ℝ, 0 < η → ∀ᶠ r : ℝ in atTop, CloseToCriticality ε g fun lam n => |staticCorr n ε g lam r K ω - S| ≤ η

end Phi44Eps
