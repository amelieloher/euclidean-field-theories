module

public import SigmaModel.Defs.Point.Correlation
public import SigmaModel.Defs.Excess.Spectral
public import SigmaModel.Statements.Bg.Lattice.TorusPaths

/-! # u.s1719.corr-positive, e.point.tail and t.point/ii–iii (L7806–L7873)
Work with the normalized row spectra from Excess and the scalar correlation of the main theorem.
For the plane, the estimates for each pair of sites are passed through the correlation limit.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

/-- u.s1719.corr-positive, L7811 and L7848. Use the expansion in survey §3.5 and
`Bg.HarmonicZonal.Stmt`. The exponential series is dominated on compact spin space.
Each site's monomial integral is nonnegative by phase and sign symmetries.
On the plane use the continuity of the bounded two-spin test and local convergence. -/
def PointPositive.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a β : ℝ), 0 < a → 0 < β → ∀ (l : ℕ), 1 ≤ l →
    ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
      IsModelLaw n a β R μ → ∀ x y : Site R R, 0 ≤ corrHarmonic μ l 0 x y

/-- e.point.tail, L7815–L7829. The pressure window controls the shortened trace,
and `CountTrace.Stmt` gives the uniform excited-state gap for large widths. The
nonnegative eigenvalue powers are summable at time at least two by `CountRealTime.Stmt`. -/
def PointTailSpectrum.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a →
    ∃ c C R₀ β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < R₀ ∧ 0 < β₀ ∧
    ∀ (β p : ℝ) (hβ : 0 < β), β₀ ≤ β → IsPressure n β p →
    ∀ (R : ℕ) [NeZero R] (hR : 3 ≤ R), a * rBeta n β ≤ R →
    ∀ (D : CountFamily n), let S := D β hβ R hR
    (R₀ * rBeta n β ≤ R → ∀ i, i ≠ S.top → S.weight i ≤ Real.exp (-c / rBeta n β)) ∧
    ∀ t : ℕ, 3 ≤ t → 3 * R ≤ 4 * t → t ≤ R → 1 + S.excited t ≤ C

/-- e.point.tail, L7813–L7833. Shorten the axial period after Hilbert–Schmidt
Cauchy–Schwarz removes the transverse translate. Use `PointTailSpectrum.Stmt`,
`RowTrace.Stmt` and `Bg.TraceTwoInsertion.Stmt`. Orthogonal invariance and
simplicity of the positive top mode annihilate its harmonic diagonal. The
trace with insertions is absolutely convergent on legal integer periods.
The shorter side is legal, including when the amount deleted is zero. -/
def PointTailShorten.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ R : ℕ, ∀ [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
    ∀ (x y : Site R R),
      let k := (y.1 - x.1).valMinAbs.natAbs
      (y.2 - x.2).valMinAbs.natAbs ≤ k →
      let m := k / 4
      let t := R - 2 * m
      ∃ h : NeZero t, 3 ≤ t ∧ 3 * R ≤ 4 * t ∧ 2 * (k - m) ≤ t ∧
        letI := h
        corrHarmonic (torusLaw β R R n) l 0 x y ≤
          C * Real.exp (-(c * siteDist x y / rBeta n β)) *
            corrHarmonic (torusLaw β t R n) l 0 0 ((↑(k - m) : ZMod t), 0)

/-- e.point.tail, L7834 and L7838–L7841. Each spectral term with positive
weights is convex in the real axial separation. The zero weights contribute only
at the endpoints. The finite trace formula gives finite squared line averages. -/
def PointAxialMonotone.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (l : ℕ), 1 ≤ l → ∀ β : ℝ, 0 < β →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w →
    ∀ (u v : ℕ), u ≤ v → 2 * v ≤ t →
      let μ := torusLaw β t w n
      corrHarmonic μ l 0 0 ((v : ZMod t), 0) ≤ corrHarmonic μ l 0 0 ((u : ZMod t), 0)

/-- e.point.tail, L7836–L7847. Fix the margin for moment sixteen, then fix a depth
below the grid top using the prescribed cutoff fraction. Use `SpinMeanCloseness.Stmt`
on a line, l.mass.sides, e.mass.one and `CountWindow.Stmt` for the two changes
of law. The average is a bounded finite sum of spin tensors. -/
def PointTailLine.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a ε : ℝ), 0 < a → 0 < ε → ε ≤ min 1 (a / 8) →
    ∀ (l : ℕ), 1 ≤ l → ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∃ (d : ℕ), 1 ≤ d ∧ (d : ℝ) ≤ ε * rBeta n β / 16 ∧
    ∀ (t R : ℕ) [NeZero t] [NeZero R], 3 ≤ t → 3 ≤ R →
      a * rBeta n β ≤ R → 3 * R ≤ 4 * t → t ≤ R →
      let μ := torusLaw β t R n
      (∫ q, ‖(d : ℝ)⁻¹ • ∑ u ∈ Finset.range d,
        harmonic l (q ((u : ZMod t), 0) : Amb n)‖ ^ 2 ∂μ) ≤ C * β ^ (-harmonicExponent n l)

/-- e.point.tail, L7806–L7848. Use `PointTailShorten.Stmt`, `PointAxialMonotone.Stmt`
and `PointTailLine.Stmt`; exchange axes if needed. The bounds for the plane follow
from `PointCorrelationLimit.Stmt` at time zero. `PointPositive.Stmt` supplies the sign. -/
def PointTail.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a ε : ℝ), 0 < a → 0 < ε → ε ≤ min 1 (a / 8) →
    ∀ (l : ℕ), 1 ≤ l → ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → ∀ (R : ℕ) (μ : Measure (Config (Site R R) n))
      [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
      ∀ x y : Site R R, ε * rBeta n β ≤ siteDist x y →
        corrHarmonic μ l 0 x y ≤
          C * β ^ (-harmonicExponent n l) * Real.exp (-(c * siteDist x y / rBeta n β))

/-- t.point/i, L7800–L7804, passage to the plane. `PointCorrelationLimit.Stmt`
and the eventual equality of projected graph distances pass the closed relative
inequality pointwise. For fixed β every sufficiently large torus is eligible. -/
def PointRelativePlane.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∀ (C B₀ : ℝ), 1 ≤ B₀ →
    (∀ (β : ℝ) (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
      PointRelativeLaw (torusLaw β R R n) l β C B₀) →
    ∀ β : ℝ, ∀ (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ],
      IsPlaneLimit β μ → PointRelativeLaw μ l β C B₀

/-- t.point/ii, L7850–L7854. Use the relative law in the annulus of fixed weak
scale and `PointTail.Stmt` outside it. Use `Bg.TorusShellSum.Stmt` and the
annular site count, with all positive terms dominated by summable radial weights. -/
def PointSusceptibility.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∀ (A B₀ : ℝ), 1 ≤ B₀ →
    (∀ β : ℝ, ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
      IsModelLaw n a β R μ → PointRelativeLaw μ l β A B₀) →
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ (R : ℕ) (μ : Measure (Config (Site R R) n))
        [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
        Summable (fun y : Site R R => corrHarmonic μ l 0 0 y) ∧
        c * (rBeta n β ^ 2 * β ^ (-harmonicExponent n l)) ≤
          ∑' y : Site R R, corrHarmonic μ l 0 0 y ∧
        ∑' y : Site R R, corrHarmonic μ l 0 0 y ≤
          C * (rBeta n β ^ 2 * β ^ (-harmonicExponent n l))

/-- e.point.F, L7856–L7865, also cited in Paper 2 at L855–L860. Pick a fixed
`ε` so that the relative estimate at `ε r_β` has error at most one half.
The stiffness there is fixed, and the logarithmic upper bound at smaller times is
integrable. `ModelHeatSemigroup.Stmt` supplies continuity and monotonicity. -/
def PointTimeAnchor.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∀ (A B₀ : ℝ), 1 ≤ B₀ →
    (∀ β : ℝ, ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
      IsModelLaw n a β R μ → PointRelativeLaw μ l β A B₀) →
    ∃ ε c C β₀ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ (R : ℕ) (μ : Measure (Config (Site R R) n))
        [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
        let T := ε ^ 2 * tBeta n β
        let v := fun t => corrHarmonic μ l t (0 : Site R R) 0
        let b := β ^ (-harmonicExponent n l)
        c * b ≤ v T ∧ v T ≤ C * b ∧ IntervalIntegrable v volume 0 T ∧
        c * (tBeta n β * b) ≤ (∫ t in (0 : ℝ)..T, v t) ∧
        (∫ t in (0 : ℝ)..T, v t) ≤ C * (tBeta n β * b)

/-- t.point/iii, L7867–L7872. Use `PointTimeAnchor.Stmt` and
`ModelHeatSemigroup.Stmt` for continuity, positivity and monotonicity. The logarithmic
majorant on the initial interval is integrable and the threshold precedes `K`. -/
def PointTimeIntegral.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∀ (A B₀ : ℝ), 1 ≤ B₀ →
    (∀ β : ℝ, ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
      IsModelLaw n a β R μ → PointRelativeLaw μ l β A B₀) →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ K : ℝ, 0 < K → ∃ c C : ℝ, 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ (R : ℕ) (μ : Measure (Config (Site R R) n))
        [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
        IntervalIntegrable (fun t => corrHarmonic μ l t (0 : Site R R) 0) volume 0 (K * tBeta n β) ∧
        c * (tBeta n β * β ^ (-harmonicExponent n l)) ≤
          ∫ t in (0 : ℝ)..K * tBeta n β, corrHarmonic μ l t (0 : Site R R) 0 ∧
        ∫ t in (0 : ℝ)..K * tBeta n β, corrHarmonic μ l t (0 : Site R R) 0 ≤
          C * (tBeta n β * β ^ (-harmonicExponent n l))

end SigmaModel
