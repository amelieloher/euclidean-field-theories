module

public import Phi44Eps.Defs.P1b.Noise
public import Phi44Eps.Defs.P1b.Process
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The Langevin equation for a general interaction (paper, e.langevin, line 361, and Section 15.5, lines 5661–5713)

`∂ₜφ(t,x) = −(Aφ + mφ + gφ³)(t,x) + √2 ξ(t,x)` for a field on any countable set `X`, any matrix `A` on `X`, a mass `m` and a finite
coupling `g`. The critical dynamics is the case `X = ℤ³`, `A = (−Δ)^{α/2}`, `m = λ_c` (`Phi44Eps.IsCriticalDynamics`); the dynamics on a
torus and in a finite set is the same definition with a finite `X`.

What a solution is.
* The noise is additive, so the equation is an integral equation for every single path of the noise
  (`IsLangevinPath`). The paper uses it in this way: uniqueness (Step 1, line 5693) compares two solutions with the same
  noise path, at almost every `ω`. So no filtration and no adaptedness enters the definition; "exactly one solution" is
  pathwise uniqueness for a given noise and initial field, in the class below, and existence is claimed for every given initial
  field and noise (line 5711: the solution is a function of them).
* The class of line 364: the sums `∑_y |A(0,y) φ(t,y)|` are integrable in `t` on bounded intervals. For the equation at the
  site `x` to make sense one needs this for `A(x,y)` at every `x`, which is what `interaction_integrable` says. For the kernel of
  the paper the condition at the site `0` implies that at every site, because `A(x,y)` and `A(0,y)` are comparable
  (e.vol.weight, line 5668); this is the background statement `Phi44Eps.InteractionClassAtOrigin.Stmt`.
* Continuity in time at every site is part of the notion of a solution of a stochastic equation. It makes `φ³` locally
  integrable, so all integrals below converge.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Phi44Eps

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- The drift `−(Aφ + mφ + gφ³)(x)` of e.langevin (line 361). -/
noncomputable def langevinDrift (A : X → X → ℝ) (m g : ℝ) (φ : X → ℝ) (x : X) : ℝ :=
  -((∑' y, A x y * φ y) + m * φ x + g * φ x ^ 3)

/-- `u` solves e.langevin (line 361) for one path `w` of the noise, where `w x t = ξ([0,t] × {x})`: `u` is continuous at every site,
the sums `∑_y |A(x,y) u(t,y)|` are integrable in `t` on bounded intervals (line 364), and
`u(t,x) = u(0,x) − ∫₀ᵗ (Au + mu + gu³)(s,x) ds + √2 w(x,t)` for all `t ≥ 0` and `x`. -/
structure IsLangevinPath (A : X → X → ℝ) (m g : ℝ) (w : X → ℝ≥0 → ℝ) (u : ℝ≥0 → X → ℝ) : Prop where
  continuous : ∀ x, Continuous fun t => u t x
  interaction_integrable : ∀ (x : X) (T : ℝ≥0),
    ∫⁻ s in Set.Icc (0 : ℝ) T, ∑' y, ‖A x y * u s.toNNReal y‖ₑ < ⊤
  integral_eq : ∀ (t : ℝ≥0) (x : X),
    u t x = u 0 x + (∫ s in (0 : ℝ)..t, langevinDrift A m g (u s.toNNReal) x) + √2 * w x t

/-- `φ` is a solution of e.langevin (line 361) with the interaction `A`, the mass `m` and the coupling `g`, driven by the noise `W`,
in the class of line 364: almost every path solves the integral equation. -/
def IsLangevinSolution (A : X → X → ℝ) (m g : ℝ) (W : X → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → X → ℝ)
    (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, IsLangevinPath A m g (noisePath W ω) (fun t => φ t ω)

/-- The setting of Theorem F (line 357): `W` is a white noise, and `φ₀` is a random field with the law `μ` that is independent of
the noise. -/
structure IsNoiseWithInitialField (μ : Measure (X → ℝ)) (W : X → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → X → ℝ)
    (P : Measure Ω) : Prop where
  noise : IsSiteNoise W P
  initial_law : HasLaw φ₀ μ P
  indep : IndepFun φ₀ (noisePath W) P

/-- `φ` is the dynamics e.langevin with the interaction `A`, the mass `m` and the coupling `g` which starts from a field with the law
`μ`, independent of the noise `W`. -/
structure IsLangevinFrom (A : X → X → ℝ) (m g : ℝ) (μ : Measure (X → ℝ)) (W : X → ℝ≥0 → Ω → ℝ)
    (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) : Prop where
  data : IsNoiseWithInitialField μ W (φ 0) P
  solution : IsLangevinSolution A m g W φ P

/-- `Q` is a law of the paths of the dynamics e.langevin (interaction `A`, mass `m`, coupling `g`) which starts from the law `μ`,
seen through the map `π` of fields. For `π = id` it is the law of the field itself; for a torus `π` is the periodic continuation
to `ℤ³` (line 5674). -/
def IsLangevinPathLaw {Y : Type*} (A : X → X → ℝ) (m g : ℝ) (μ : Measure (X → ℝ)) (π : (X → ℝ) → Y → ℝ)
    (Q : Measure C(ℝ≥0, Y → ℝ)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : X → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → X → ℝ),
    IsProbabilityMeasure P ∧ IsLangevinFrom A m g μ W φ P ∧ HasPathLaw (fun t ω => π (φ t ω)) P Q

end Phi44Eps
