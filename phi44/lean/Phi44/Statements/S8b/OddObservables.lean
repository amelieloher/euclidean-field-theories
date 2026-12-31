module

public import Phi44.Defs.S8b.Waves
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Lemmas 8.19–8.21 (`l.subgauss`, `l.odd`, `l.oddstep`, paper lines 2491–2584)

Setting of Section 8.5 (line 2468): `λ = λ⁺_{n,M}(θ')` for a stop `(n, θ')`, and `m ≤ n`. Ruling D7: `λ` is any
mass with `IsStopMass … C̄ K' λ` (exactly one exists, by Theorem 8.15 `TunedMass.Stmt`), and `g_m` the coupling of any family
of coordinates at `λ` (`IsFlowCoords` on `{λ}`; they exist and are unique by Theorem 8.15). The law of `φ_m`
is `levelLaw` (density `∝ e^{-H_m}`), that of the spins `spinLaw`.

Domain. The laws are literal formulas (the zero measure where a
normaliser fails), and so are the conditional expectations (Bochner integrals). Each statement below concludes what it reads:
that the laws are probability measures, that the waves are in `L²` with positive norm (the reciprocal in `Π_Y^⊥`), and in
Lemma 8.21 that `H_m` is in the domain of the step and `F` is integrable under every conditional law. At every bare mass this
is also `FlowDomain.Stmt` (`Statements/Background/FlowDomain.lean`).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace Phi44

/-- **Lemma 8.19** (`l.subgauss`, paper lines 2491–2493, proof 2423–2432).

Paper: *For all sites `x`, all `j ≤ n` and `s ≥ 2`, `E[|φ_j(x)|^s]^{1/s} + E[|φ(x)|^s]^{1/s} ≤ C√s`.*

Form of the Lean statement. `SubGaussianMoments` bounds each of the two terms by `C√s` (equivalent up to the factor `2` in `C`),
with lower integrals, at `λ = λ⁺_{n,M}(θ')`. The conclusion also states that the laws of `φ_j`, `j ≤ n`, and of the spins
are probability measures (D8: lower integrals against the zero measure would be `0`). Order (constants report: "small(F); ∃C; C(F) uniform in `s`"): `b`, `θ`, `Q`, `C̄`,
`K'`; then `C` (independent of `g`); then `g`. The constants of Section 7.2 and `K` do not appear and are chosen in the
proof. -/
def LevelMoments.Stmt : Prop :=
  ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ᶠ Cbar in atTop, ∀ᶠ K' in atTop, ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
  ∀ (M : ℕ) (s : Stop b θ M) (mass : ℝ), IsStopMass b Q M θ g s.n s.θ' Cbar K' mass →
    (∀ j ≤ s.n, IsProbabilityMeasure (levelLaw b Q M mass g j)) ∧ IsProbabilityMeasure (spinLaw b Q M mass g) ∧
    SubGaussianMoments b Q M C mass g s.n

/-- **Lemma 8.20** (`l.odd`, paper lines 2506–2514, proof 2484–2512).

Paper: *Let `g` be sufficiently small, and let `r ∈ (0, ϱ'/2]` and `N ≥ 1`; the smallness of `g` does not depend on `r` and
`N`. Let `λ = λ⁺_{n,M}(θ')` for a stop `(n, θ')`, let `0 ≤ m ≤ n`, and let `Y` be the wave of `φ_m` with a momentum `q`. Let `F`
be an odd smooth function of the fields at level `m` such that `F(φ(· + y)) = e^{-iq·y}F(φ)` for every translation `y` of its
torus, and such that for all fields `|∂³F(φ)| ≤ K_F(ℓ_m/L)²⟦1⟧_r(·; Nφ)`. Then `‖Π_Y^⊥F‖ ≤ CK_F`, where `C` depends on `r` and
`N`.*

Form of the Lean statement.
* `F` is complex valued; its hypotheses are `IsOddObservable j r N K_F F` (smooth, odd, the translation character of `Y`, the
  bound on `∂³F` entry by entry). The norm is in `L²` of the law of `φ_m`, as a lower integral: `‖Π_Y^⊥F‖² ≤ (CK_F)²`. The
  conclusion also states `F ∈ L²`, which the paper uses (line 2576), and that the law of `φ_m` is a probability measure
  and `Y ∈ L²` with `‖Y‖ > 0`, which make `⟨Y, F⟩ ‖Y‖⁻²` in `Π_Y^⊥` true integrals and a true reciprocal.
* Order: `ϱ'` (the rate of the paper), `b`, `θ`, `Q`, `C̄`, `K'`; then the threshold `g₀` of `g`, before `r` and `N` ("the
  smallness of `g` does not depend on `r` and `N`"); then `r`, `N`; then `C`, independent of `g` (constants report: `C(F, r, N)`);
  then `g ≤ g₀`. -/
def OddObservable.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ᶠ Cbar in atTop, ∀ᶠ K' in atTop, ∃ g₀ > (0 : ℝ),
  ∀ r ∈ Set.Ioc (0 : ℝ) (ϱ' / 2), ∀ Ngr : ℝ, 1 ≤ Ngr → ∃ C > (0 : ℝ), ∀ g ∈ Set.Ioc (0 : ℝ) g₀,
  ∀ (M : ℕ) (s : Stop b θ M) (mass : ℝ), IsStopMass b Q M θ g s.n s.θ' Cbar K' mass → ∀ m ≤ s.n,
  IsProbabilityMeasure (levelLaw b Q M mass g m) ∧
  ∀ (j : TorusSite (levelSide Q b M m)) (KF : ℝ) (F : TorusField (levelSide Q b M m) → ℂ),
    IsOddObservable j r Ngr KF F →
    MemLp (wave j) 2 (levelLaw b Q M mass g m) ∧ 0 < sqNorm (levelLaw b Q M mass g m) (wave j) ∧
    MemLp F 2 (levelLaw b Q M mass g m) ∧
    sqNorm (levelLaw b Q M mass g m)
        (perpPart (levelLaw b Q M mass g m) (wave j) F) ≤
      ENNReal.ofReal ((C * KF) ^ 2)

/-- **Lemma 8.21** (`l.oddstep`, paper lines 2528–2534, proof 2464–2482).

Paper: *Let `m < n`, and let `F` satisfy the hypotheses of Lemma 8.20 and `∂F(0) = 0`. Then `E[F|φ_{m+1}]` satisfies the
hypotheses of Lemma 8.20 at level `m + 1`, with the momentum `bq` and with `min(2r, ϱ'/2)`, `max(N/2, 1)` and `CK_F` in place
of `r`, `N` and `K_F`. Here `C` depends on `r` and `N`. If `r = ϱ'/2` and `N = 1`, one can take `(C_G/b + Cg_m)K_F` with an
absolute constant `C_G`.*

Form of the Lean statement.
* `F` lives on the side `b * levelSide (m+1)` of the step, and `E[F|φ_{m+1}] = condExpStep b H_m F`, the
  expectation under the law of `φ_m` given `φ_{m+1}` (line 2537: "`𝒫_m = E[·|φ_{m+1}]` is `E_1[·|φ']` of Lemma 8.6").
* The momentum `bq` at level `m + 1` is `foldMomentum j` (the index modulo the side of level `m + 1`).
* `λ` is any mass with `IsStopMass`, and `g_m = gm m λ` for any family of coordinates at `λ` (`IsFlowCoords` on
  `{λ}`; they exist and are unique by Theorem 8.15).
* Domain: the conclusion first states that `H_m` is in the domain of the step
  (`StepDomain`, so the laws given `φ_{m+1}` are probability laws) and that `F` is integrable under each of them, so that
  `condExpStep b H_m F` is the conditional expectation.
* Order of the constants: the rate `ϱ'`, then `C_G`, then `b` and the rest as in
  `OddObservable.Stmt`. "Absolute" means "independent of `b`" (line 590); `C_G` comes from the proof of Lemma 8.9 at the rate
  `ϱ'` (line 2545), and it cannot be chosen before `ϱ'`: the cubic observable `F(φ) = κ∑_z(∑_x e^{-r|z-x|}φ(x))³` with
  `r = ϱ'/2` forces `C_G ≥ c ϱ'^{-8}`. In the paper `ϱ'` is fixed before `b` (lines 801–809), so `C_G` is absolute
  there; the uses need only `b` after `C_G` (line 2578: `C_G/b ≤ 1/4`; line 2677: `K_0 = 2max(1, C_G)`). -/
def OddObservableStep.Stmt : Prop :=
  ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∃ CG > (0 : ℝ), ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
  ∀ᶠ Cbar in atTop, ∀ᶠ K' in atTop, ∃ g₀ > (0 : ℝ),
  ∀ r ∈ Set.Ioc (0 : ℝ) (ϱ' / 2), ∀ Ngr : ℝ, 1 ≤ Ngr → ∃ C > (0 : ℝ), ∀ g ∈ Set.Ioc (0 : ℝ) g₀,
  ∀ (M : ℕ) (s : Stop b θ M) (mass : ℝ), IsStopMass b Q M θ g s.n s.θ' Cbar K' mass → ∀ m < s.n,
  ∀ (j : TorusSite (b * levelSide Q b M (m + 1))) (KF : ℝ) (F : TorusField (b * levelSide Q b M (m + 1)) → ℂ),
    IsOddObservable j r Ngr KF F → fderiv ℝ F 0 = 0 →
    StepDomain b (levelSide Q b M (m + 1)) (stepEnergy b Q M mass g m) ∧
    (∀ φ' : TorusField (levelSide Q b M (m + 1)),
      Integrable F (conditionalLaw b (stepEnergy b Q M mass g m) φ')) ∧
    IsOddObservable (foldMomentum j : TorusSite (levelSide Q b M (m + 1))) (min (2 * r) (ϱ' / 2)) (max (Ngr / 2) 1)
      (C * KF) (condExpStep b (stepEnergy b Q M mass g m) F) ∧
    (r = ϱ' / 2 → Ngr = 1 → ∀ ν rr gm : ℕ → ℝ → ℝ, IsFlowCoords b Q M θ g s.sched s.n {mass} ν rr gm →
      IsOddObservable (foldMomentum j : TorusSite (levelSide Q b M (m + 1))) (ϱ' / 2) 1
        ((CG / b + C * gm m mass) * KF)
        (condExpStep b (stepEnergy b Q M mass g m) F))

end Phi44
