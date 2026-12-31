module

public import KPZ.Defs.Products
public import KPZ.Defs.Disk
public import Mathlib.Probability.Moments.Variance

/-!
# The smoothed height `F_s`, the height `H^•` grown from a smoothed point, and `A(T)`

Section 2 (2.3), Section 2.3 (2.14), and Section 8.2 (8.4).

`A(T)` is defined literally by (2.14): `A(T) = 1 + sd[F_1(H^•_{T-1}, 0)]` for `T ≥ 2` and `A = 1`
on `[1, 2)`, on the plane, in units of `R_e` (cutoff `exitCutoff η v u⋆`). It is computed for a
given white noise `ξ` on a given probability space; `Foundations.GrowthSizeWellDefined` says that
it does not depend on them and that `A(T) = A^∞(T)`, where `A^l(t-s) = 1 + sd[𝔉^l_{s,t}(x,y)]`
(`twoEndedGrowthSize`, Section 8.2, Section 8.3); `Foundations.GrowthObservable` says that the
observable `F_1(H^•_{T-1}, 0)` is square integrable and equals `log p_T(0) + 𝔉_T` almost surely,
so that the standard deviation is that of a square integrable variable.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- The smoothed height `F_s(H, x) = log ∫ p_s(x - y) e^{H(y)} dy`.

Section 2, (2.3): "`F_s(H,x) = max_m {∫ H dm - ∫ log(m/p_s(x-·)) dm}` ... By the
Donsker–Varadhan formula it is attained at `p_s(x-·) e^{H - F_s(H,x)}`, so that
`F_s(H,x) = log ∫ p_s(x-y) e^{H(y)} dy`." The closed form is the definition; the variational
formula is `Foundations.DonskerVaradhan`.

Domain: used for `s > 0` and measurable `H` with `p_s(x-·) e^H` integrable. The maximum is attained
if `H p_s(x-·) e^H` is integrable too. Both hold for `H` continuous and periodic, or continuous and
of sublinear growth. If `p_s(x-·) e^H` is not integrable, Lean's integral is `0` and
`F_s(H, x) = 0`, a value without meaning. -/
def smoothedHeight (s : ℝ) (H : Plane → ℝ) (x : Plane) : ℝ :=
  Real.log (∫ y, heatKernel s (x - y) * Real.exp (H y))

/-- The solution `H^•` on the plane started at time `1` from `H^•_1 = log p_1`, defined by the
Feynman–Kac formula: `e^{H^•_t(y)} = ∫ Π^{[1,t]}_{1,t}(x,y) p_1(x) dx` for `t > 1`.

Section 2.3: "let `H^•` be the solution of (2.2) on the whole plane for times `t ≥ 1`
with `H^•_1 = log p_1`, defined by the Feynman–Kac formula (8.4)"; Section 8.2:
"`e^{H_t(y)} = ∫ Π^{[s,t]}_{s,t}(x,y) e^{H_s(x)} dx` ... On the plane this defines `H_t` for
bounded `e^{H_s}`, in particular for `H_s = log p_1(x - ·)`." At `t = 1` the operator of zero
duration is the identity (Section 8.2). The noise is white noise on `ℝ × ℝ²`
(`l = ∞`). Where the integral is infinite (a null set of `(y, ω)`) Lean's `toReal` gives `0`.
Used for `t ≥ 1`. -/
def pointHeight (η : Mollifier) (d v : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) (y : Plane) (ω : Ω) : ℝ :=
  if t = 1 then Real.log (heatKernel 1 y)
  else Real.log (∫⁻ x, transitionKernel η d v ξ (Set.Icc 1 t) 1 t x y ω *
    ENNReal.ofReal (heatKernel 1 x)).toReal

/-- The size of the fluctuations, `A(T) = 1 + sd[F_1(H^•_{T-1}, 0)]` for `T ≥ 2`, and `A(T) = 1`
for `T < 2`; in units of `R_e`, on the plane.

Section 2.3, (2.14): "In units of `R_e` ... set `A(T) = 1 + sd[F_1(H^•_{T-1}, 0)]`
(`T ≥ 2`) ... We set `A(T) = 1` for `1 ≤ T < 2`". The paper does not use `T < 1`. In units of
`R_e` the cutoff is `d = ε/R_e = exitCutoff η v u⋆` and `l = ∞`; `A` depends on `η`, `v`, `u⋆` and
`T`, and is computed here with the white noise `ξ` under `P`. The standard deviation is
`√Var`. Lean's variance is `0` for an almost everywhere strongly measurable variable that is not
square integrable; the observable here is measurable and square integrable
(`Foundations.GrowthObservable`), so this is the usual variance. `A ≥ 1` is an algebraic fact and
says nothing about integrability. -/
def growthSize (η : Mollifier) (v uStar : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) : ℝ :=
  if T < 2 then 1
  else 1 + Real.sqrt (variance (fun ω =>
    smoothedHeight 1 (fun y => pointHeight η (exitCutoff η v uStar) v ξ (T - 1) y ω) 0) P)

/-- The size of the fluctuations of the two-ended height, `A^l(r) = 1 + sd[𝔉^l_{s,t}(x,y)]` for
`t - s = r`, evaluated at `(s, t, x, y) = (0, r, 0, 0)`.

Section 8.3: "In particular the law at a point depends only on `t-s`. We write
`A^l(t-s) = 1 + sd[𝔉^l_{s,t}(x,y)]`, so `A^∞ = A` in units of `R_e`." The value at any other
`(s, t, x, y)` with `t - s = r` is the same by `Foundations.TwoEndedInvariance`; the variable is
square integrable by `Foundations.TwoEndedIntegrable`; `A^∞ = A` is
`Foundations.GrowthSizeWellDefined`. Used for `r ≥ 2`. -/
def twoEndedGrowthSize (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (r : ℝ) : ℝ :=
  1 + Real.sqrt (variance (twoEndedHeight η d v ξ 0 r 0 0) P)

end KPZ
