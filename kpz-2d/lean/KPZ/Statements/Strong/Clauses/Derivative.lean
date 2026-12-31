module

public import KPZ.Statements.Strong.TheoremC
public import KPZ.Statements.Sec11.Derivative

/-!
# Paper 2, Proposition 10.6: the derivative in a strong limit, with its last sentence

Source: `paper-strong/sections/10-uniqueness.tex:376–382` (`p.derivative`); the exponent and its
vanishing set are discussed at `:371–374`.

Draft-4 Proposition 11.18 (`strong_limit_derivative_disk_cost_converges`) has the convergence in
law, the nonnegativity of the loss and the attainment of its minimum on the closed disk. Paper 2
adds: "The right side is nonnegative, and `h_t(y) − h_s(x) − 𝓛_{s,t}(x,y)` vanishes exactly at the
points `x` where the maximum in (e.max) is attained." This file states the proposition with that
sentence.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set

namespace KPZ.Strong

/-- The last sentence of Proposition 10.6 of paper 2, for one realisation `Z = (𝓛, h)` and one
observation `d = (s, t, y, U)`: the right side `min_{x ∈ Ū} {h_t(y) − h_s(x) − 𝓛_{s,t}(x,y)}` is
nonnegative, and `x ↦ h_t(y) − h_s(x) − 𝓛_{s,t}(x,y)` (`derivativeRate Z d`) vanishes exactly at
the points `x` where the maximum of `x ↦ h_s(x) + 𝓛_{s,t}(x,y)` is attained; there is such a
point. -/
def DerivativeRateVanishes (Z : Landscape × LimitHeight) (d : DerivativeDisk) : Prop :=
  0 ≤ sInf (derivativeRate Z d '' Metric.closedBall d.center d.radius) ∧
  (∀ x : Plane, derivativeRate Z d x = 0 ↔
    ∀ x' : Plane,
      Z.2 (d.times.1.1, x') + landscapeValue Z.1 d.times.1.1 d.times.1.2 d.times.2 x' d.endpoint ≤
        Z.2 (d.times.1.1, x) +
          landscapeValue Z.1 d.times.1.1 d.times.1.2 d.times.2 x d.endpoint) ∧
  ∃ x : Plane, derivativeRate Z d x = 0

/-- The conclusion of Proposition 10.6 of paper 2 along a sequence `S` with strong limit `Z`:
the conclusion of Proposition 11.18 of the combined paper (`strong_limit_derivative_disk_cost_converges.Stmt`,
copied verbatim: positive disk masses, nonnegative loss with attained minimum, and the joint
convergence in law for finite lists), and, almost surely and simultaneously for every
observation `d`, the last sentence (`DerivativeRateVanishes`). -/
def DerivativeConclusion {η : Mollifier} {Cw : ℝ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Landscape × LimitHeight)
    (S : ℕ → StationaryScale η Cw) : Prop :=
  ((∀ d : DerivativeDisk,
      (∀ᶠ n in atTop, ∀ᵐ ω ∂(S n).toKernelScale.P,
        let law := derivativeStartLaw (S n) d ω
        let U := {z | ∃ x ∈ Metric.ball d.center d.radius,
          z - (S n).toKernelScale.radius η • x ∈ lattice (S n).side}
        IsProbabilityMeasure law ∧ 0 < law U ∧ law U ≤ 1) ∧
      ∀ᵐ ω ∂P,
        (∀ x : Plane, 0 ≤ derivativeRate (Z ω) d x) ∧
        IsLeast (derivativeRate (Z ω) d '' Metric.closedBall d.center d.radius)
          (sInf (derivativeRate (Z ω) d '' Metric.closedBall d.center d.radius))) ∧
    ∀ (k m j : ℕ) (times : Fin k → OrderedTimes) (heightTimes : Fin m → ℝ)
      (disks : Fin j → DerivativeDisk),
      TendstoInDistribution
        (fun n (ω : (S n).toKernelScale.Ω) =>
          ((fun i => (S n).toKernelScale.continuousSlice η (times i) ω),
            (fun i => (S n).heightSlice (heightTimes i) ω),
            fun i => if 2 ≤ (S n).T * ((disks i).times.1.2 - (disks i).times.1.1) then
              derivativeDiskCost (S n) (disks i) ω else 0)) atTop
        (fun ω => ((fun i => kernelSlice (Z ω).1 (times i)),
          (fun i => limitHeightSlice (Z ω).2 (heightTimes i)),
          fun i => sInf (derivativeRate (Z ω) (disks i) ''
            Metric.closedBall (disks i).center (disks i).radius)))
        (fun n => (S n).toKernelScale.P) P) ∧
  ∀ᵐ ω ∂P, ∀ d : DerivativeDisk, DerivativeRateVanishes (Z ω) d

/-- **Proposition 10.6 of paper 2** (The derivative in a strong limit), for sequences in a window
`𝔉_±(Cw)`.

`paper-strong/sections/10-uniqueness.tex:376–382`: "Let `(𝓛^T, h^T) → (𝓛, h)` in law along a
sequence as above, let `s < t` and `y ∈ ℝ²`, and let `m^T` be the derivative of `F_1(H_{Tt}, 𝔯(T)y)`
with respect to `H_{Ts}` for the given noise, a probability density on the torus. For every open
disk `U ⊂ ℝ²`, `-(1/A(T)) log ∫_{𝔯(T)U} m^T(x) dx → min_{x ∈ Ū} {h_t(y) − h_s(x) − 𝓛_{s,t}(x,y)}` in
law, jointly with `(𝓛^T, h^T) → (𝓛, h)` and for finitely many `s, t, y, U`. The right side is
nonnegative, and `h_t(y) − h_s(x) − 𝓛_{s,t}(x,y)` vanishes exactly at the points `x` where the
maximum in (e.max) is attained."

Lean form. The convergence is that of Proposition 11.18 of the combined paper (see its docstring:
`derivativeStartLaw` represents `m^T`, a disk is a `DerivativeDisk`). The last sentence is
`DerivativeRateVanishes`, almost surely for all `s < t`, `y` and `U` at once; it adds that a
maximiser exists (Theorem 8.1(i)). -/
def DerivativeWindow.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) (S : ℕ → StationaryScale η Cw),
    StrongLimitAlong P Z S → DerivativeConclusion P Z S

/-- **Proposition 10.6 of paper 2**, as printed: for sequences in units of `R_*` (cutoff
`starCutoff v`, strengths `v ≤ V`, the window `𝔉_±(max V 1)` as in `IsStarStrongLimit`). Same
encoding as `DerivativeWindow.Stmt`. -/
def Derivative.Stmt : Prop :=
  ∀ (η : Mollifier) (V : ℝ), 0 < V →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) (S : ℕ → StationaryScale η (max V 1)),
    StrongLimitAlong P Z S → (∀ n, (S n).d = starCutoff (S n).v ∧ (S n).v ≤ V) →
    DerivativeConclusion P Z S

end KPZ.Strong
