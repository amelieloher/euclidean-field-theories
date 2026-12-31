module

public import KPZ.Statements.Sec11.Limit
public import KPZ.Statements.Transform
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The joint limit of logarithmic derivative masses -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ

variable {η : Mollifier} {Cw : ℝ}

/-- One observation of the derivative in Proposition 11.18. An open disk has positive radius. -/
structure DerivativeDisk where
  /-- The starting and observation times, in increasing order. -/
  times : OrderedTimes
  /-- The point where the smoothed height is differentiated. -/
  endpoint : Plane
  /-- The centre of the observing disk. -/
  center : Plane
  /-- The disk radius in the rescaled units. -/
  radius : ℝ
  /-- The disk is nonempty. -/
  radius_pos : 0 < radius

/-- The probability law of the starting point of the derivative path, projected onto the torus
(see (8.5)). Its planar density is the end-smoothed transition
kernel times `exp H_S`, divided by its integral. Anchoring `H_S` gives the same ratio.
`FlowDerivative` identifies this law with the derivative. The theorem below gives positive
disk mass almost surely, so the real logarithm is valid. -/
def derivativeStartLaw (S : StationaryScale η Cw) (d : DerivativeDisk)
    (ω : S.toKernelScale.Ω) : Measure Plane :=
  let a := S.T * d.times.1.1
  let b := S.T * d.times.1.2
  let y := S.toKernelScale.radius η • d.endpoint
  let unnormalised := volume.withDensity fun x =>
    transitionKernel η S.d S.v S.ξ (Icc a b) a (b + 1) x y ω *
      ENNReal.ofReal (Real.exp (S.H a ω x))
  Measure.map (torusRep S.side) ((unnormalised univ)⁻¹ • unnormalised)

/-- Negative rescaled log mass on the image of the disk.
The corresponding periodic set is used on the representative plane. -/
def derivativeDiskCost (S : StationaryScale η Cw) (d : DerivativeDisk)
    (ω : S.toKernelScale.Ω) : ℝ :=
  let mass := derivativeStartLaw S d ω
    {z | ∃ x ∈ Metric.ball d.center d.radius, z - S.toKernelScale.radius η • x ∈ lattice S.side}
  (-Real.log mass.toReal) / S.toKernelScale.size η S.T

/-- The nonnegative maximisation loss `𝒥^y_(s,t)(x)`. -/
def derivativeRate (Z : Landscape × LimitHeight) (d : DerivativeDisk) (x : Plane) : ℝ :=
  Z.2 (d.times.1.2, d.endpoint) - Z.2 (d.times.1.1, x) -
    landscapeValue Z.1 d.times.1.1 d.times.1.2 d.times.2 x d.endpoint

/-- **Proposition 11.18.** For every open disk the
negative rescaled logarithm of its torus mass converges in law to the minimum loss on the
closed disk, jointly for any finite list of observations and with the strong-limit fields.

The derivative is represented by its starting-point law. The disk mass is explicitly positive
and at most one for all large indices almost surely. The compact real infimum in the limit
is explicitly attained, and the loss is nonnegative. Joint convergence is in the same finite-list
sense as in Theorem 11.1. Prefix terms may be set to zero before the duration guard for the
kernels. -/
def strong_limit_derivative_disk_cost_converges.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) (S : ℕ → StationaryScale η Cw),
    StrongLimitAlong P Z S →
    (∀ d : DerivativeDisk,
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
        (fun n => (S n).toKernelScale.P) P

end KPZ
