module

public import KPZ.Defs.ValueAlong
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The smoothed height `F_s` and the maximiser `m^x_s`: calculus, measurability, decay

These are deterministic facts about `smoothedHeight` and `maximiser` that the paper uses without a
numbered statement: Section 2 (2.3) (the maximiser), Section 5.1 ("The heat equation for `e^{F_s}`
gives `∂_s F_s = ½(ΔF_s + |∇F_s|²)`"), Lemma 7.1 (the decay in `s`) and Section 10.1 (10.1).
They are used in Corollary 5.3, Propositions 5.10 and 5.13, Lemmas 6.1, 7.1 and 10.7, and in
`StationarySmallStrength`. Their measurability in `(s, h, x)` is used by every statement that
integrates the energy `|m̄_t|²_w` in time or a smoothed height over the stationary law. No noise
enters.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Laplacian RealInnerProductSpace

namespace KPZ.Foundations

/-- **Calculus of the smoothed height.** For a bounded continuous height `h` and `s > 0`:
1. `m^x_s(h)` is a probability measure, for every centre `x`;
2. `F_s(h, ·)` is `C^∞`, and `l`-periodic when `h` is (for every `l`);
3. `F_s(F_t(h), x) = F_{s+t}(h, x)` for `t > 0`;
4. `∂_s F_s(h, x) = ½(ΔF_s + |∇F_s|²)(h, x)`;
5. `∇F_s(h, x) · e = s⁻¹ ∫ (y - x) · e m^x_s(h)(dy)`;
6. `∫ |y - x|² m^x_s(h)(dy) = 2s + s² (ΔF_s + |∇F_s|²)(h, x)`, a finite number;
7. `h' ≤ h + c` implies `F_s(h', x) ≤ F_s(h, x) + c` (`h'` bounded continuous).

Section 5.1: "The heat equation for `e^{F_s}` gives `∂_s F_s = ½(ΔF_s + |∇F_s|²)`"; see also
Section 2 ("the value at time `s` ... of the solution of (2.2) without noise"; "The maximiser ...
is a probability density"), Sections 6.1 and 10.1. From 7 with constants:
`inf h ≤ F_s(h, ·) ≤ sup h`, `F_s(h + c) = F_s(h) + c` and `osc F_s(h) ≤ osc h`.
A periodic height is bounded (`HeightBasics`). -/
def SmoothedHeightCalculus.Stmt : Prop :=
  ∀ h : Height, (∃ C : ℝ, ∀ x, |h x| ≤ C) → ∀ s : ℝ, 0 < s →
    (∀ x, IsProbabilityMeasure (maximiser s h x)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (smoothedHeight s h) ∧
    (∀ l : ℝ≥0∞, IsPeriodic l h → IsPeriodic l (smoothedHeight s h)) ∧
    (∀ t : ℝ, 0 < t → ∀ x, smoothedHeight s (smoothedHeight t h) x = smoothedHeight (s + t) h x) ∧
    (∀ x, HasDerivAt (fun r => smoothedHeight r h x)
      ((Δ (smoothedHeight s h) x + ‖fderiv ℝ (smoothedHeight s h) x‖ ^ 2) / 2) s) ∧
    (∀ x e : Plane, fderiv ℝ (smoothedHeight s h) x e =
      s⁻¹ * ∫ y, ⟪y - x, e⟫ ∂maximiser s h x) ∧
    (∀ x : Plane, Integrable (fun y : Plane => ‖y - x‖ ^ 2) (maximiser s h x) ∧
      (∫ y, ‖y - x‖ ^ 2 ∂maximiser s h x) =
        2 * s + s ^ 2 * (Δ (smoothedHeight s h) x + ‖fderiv ℝ (smoothedHeight s h) x‖ ^ 2)) ∧
    ∀ h' : Height, (∃ C : ℝ, ∀ x, |h' x| ≤ C) → ∀ c : ℝ, (∀ x, h' x ≤ h x + c) →
      ∀ x, smoothedHeight s h' x ≤ smoothedHeight s h x + c

/-- **Measurability of the smoothed height, the maximiser and the energy.**
1. `(s, h, x) ↦ F_s(h, x)` is measurable;
2. `(s, h, x) ↦ m^x_s(h)` is measurable into measures;
3. `(s, h, x, y) ↦ ⟨m^x_s(h), w^l * m^y_s(h)⟩` is measurable (`x = y`: the energy `|m^x_s(h)|²_w`);
4. for `s > 0`, `0 < l < ∞` and a centre `x`, there is a Markov kernel from heights to the plane
   whose value at every `l`-periodic `h` is `m^x_s(h)`.

All real `s` and all heights are allowed: for `s ≤ 0` or unbounded `h` the formulas have
meaningless values, but depend measurably on the data. With `JointTime` (the flow is jointly
measurable in time, initial height and noise) this gives the `(t, h, ω)`-measurability of `𝒴_t`
and `|m̄_t|²_w`, needed to integrate them in time and over `μ` (Lemma 5.8, Proposition 5.10,
Corollary 5.11). Item 4 makes the endpoint laws `m^y_{t+b}(H) ⊗ δ_y` of a random height kernels
(`StationaryRemoval`, Step 3 of the proof of Proposition 10.4). -/
def MaximiserMeasurable.Stmt : Prop :=
  Measurable (fun p : (ℝ × Height) × Plane => smoothedHeight p.1.1 p.1.2 p.2) ∧
  Measurable (fun p : (ℝ × Height) × Plane => maximiser p.1.1 p.1.2 p.2) ∧
  (∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 < l →
    Measurable (fun p : (ℝ × Height) × (Plane × Plane) =>
      pairing η d v l (maximiser p.1.1 p.1.2 p.2.1) (maximiser p.1.1 p.1.2 p.2.2))) ∧
  ∀ s : ℝ, 0 < s → ∀ l : ℝ≥0∞, 0 < l → l < ⊤ → ∀ x : Plane,
    ∃ κ : Kernel Height Plane, IsMarkovKernel κ ∧
      ∀ h : Height, IsPeriodic l h → κ h = maximiser s h x

/-- **Exponential decay in the smoothing time.** For `0 < l < ∞` there are `C` and `c > 0`,
depending only on `l`, such that for `s ≥ 1`, EVERY continuous `l`-periodic `h` and all `x, y`:
`|F_s(h, x) - F_s(h, y)| ≤ C e^{-cs}`, `|∇F_s(h, x)| ≤ C e^{-cs}`, and
`|∫ f dm^x_s(h) - ∫ f dm^y_s(h)| ≤ C e^{-cs}` for every measurable `l`-periodic `f` with `|f| ≤ 1`.

Lemma 7.1: "For `s ≥ 1` the spectral gap gives `l² p_s = 1 + O(e^{-cs})` uniformly ...
For any continuous `h`, `|F_s(h,x) - F_s(h,y)| + ‖m^x_s(h) - m^y_s(h)‖_TV ≤ C e^{-cs}` (`s ≥ 1`)";
proof of Corollary 5.3: "`|∇F_S(H_0,0)| ≤ ‖∇ log p_S‖_∞ → 0`". The total variation is that of
measures on `𝕋_l`: it is tested against periodic functions, since the lifts of `maximiser` to the
plane have width `√s` and approach each other only like `s^{-1/2}`. The constant is not uniform in
`l` (`c = O(l^{-2})`). -/
def SmoothedHeightMixing.Stmt : Prop :=
  ∀ l : ℝ≥0∞, 0 < l → l < ⊤ → ∃ C c : ℝ, 0 < c ∧ ∀ s : ℝ, 1 ≤ s →
  ∀ h : Height, IsPeriodic l h → ∀ x y : Plane,
    |smoothedHeight s h x - smoothedHeight s h y| ≤ C * Real.exp (-c * s) ∧
    ‖fderiv ℝ (smoothedHeight s h) x‖ ≤ C * Real.exp (-c * s) ∧
    ∀ f : Plane → ℝ, Measurable f → IsPeriodic l f → (∀ z, |f z| ≤ 1) →
      |(∫ z, f z ∂maximiser s h x) - ∫ z, f z ∂maximiser s h y| ≤ C * Real.exp (-c * s)

end KPZ.Foundations
