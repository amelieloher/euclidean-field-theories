module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Derivatives of functions of the height

The objects of the Helffer–Sjöstrand equations (2.4), (2.5) and (2.6): the space `C(𝕋_l)`, the
derivative `n_t` in the initial height of a conditional expectation, the energy `|n|²_w`, the
generator `𝔏` of the height, and the Gibbs measure `m_∞` of a height.

`C(𝕋_l)` with the supremum norm is the space `PeriodicHeight l` of bounded continuous `l`-periodic
functions on the plane. A derivative in the height is a Fréchet derivative on this space, that is a
continuous linear functional on `C(𝕋_l)`, which is the same as a finite signed measure on `𝕋_l`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

namespace KPZ

variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The subspace of `l`-periodic functions in the space of bounded continuous functions on the
plane. -/
def periodicSubmodule (l : ℝ≥0∞) : Submodule ℝ (Plane →ᵇ ℝ) where
  carrier := {g | IsPeriodic l g}
  add_mem' := fun {f g} hf hg a ha x => by
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, hf a ha x, hg a ha x]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c f hf a ha x => by
    simp only [BoundedContinuousFunction.coe_smul, hf a ha x]

/-- `C(𝕋_l)` with the supremum norm: the bounded continuous `l`-periodic functions on the plane.

Proposition 5.1: "a continuously differentiable function on `C(𝕋_l)` that is Lipschitz in the
supremum norm". For finite `l` every continuous periodic function is bounded. -/
def PeriodicHeight (l : ℝ≥0∞) : Type := periodicSubmodule l

instance : NormedAddCommGroup (PeriodicHeight l) :=
  inferInstanceAs (NormedAddCommGroup (periodicSubmodule l))

instance : NormedSpace ℝ (PeriodicHeight l) :=
  inferInstanceAs (NormedSpace ℝ (periodicSubmodule l))

instance : CompleteSpace (PeriodicHeight l) := by
  have h : IsClosed {g : Plane →ᵇ ℝ | IsPeriodic l g} := by
    have e : {g : Plane →ᵇ ℝ | IsPeriodic l g} = ⋂ a ∈ lattice l, ⋂ x, {g | g (x + a) = g x} := by
      ext g; simp [IsPeriodic]
    rw [e]
    exact isClosed_biInter fun a _ => isClosed_iInter fun x =>
      isClosed_eq (continuous_eval_const _) (continuous_eval_const _)
  exact IsClosed.completeSpace_coe (s := {g : Plane →ᵇ ℝ | IsPeriodic l g}) (hs := h)

/-- A function of the height, as a function on `C(𝕋_l)`. -/
def onTorus (l : ℝ≥0∞) (Φ : Height → ℝ) (g : PeriodicHeight l) : ℝ := Φ g.1.toContinuousMap

/-- The element of `C(𝕋_l)` given by `f`, and `0` if `f` is not continuous, bounded and
periodic. -/
def toPeriodic (l : ℝ≥0∞) (f : Plane → ℝ) : PeriodicHeight l :=
  open Classical in if hf : ∃ g : PeriodicHeight l, ⇑g.1 = f then hf.choose else 0

/-- `n_t(h)`: the derivative at `h` of `h ↦ E[Φ(H_t) | H_0 = h]`, a continuous linear functional on
`C(𝕋_l)`. At `t = 0` it is the derivative of `Φ`.

Section 2: "let `n_t` be the derivative in `H_0` of the conditional expectation
`E[Φ(H_t) | H_0]`". Lean's derivative is `0` where the function is not differentiable; the
statements which use `fieldDeriv` include the differentiability. -/
def fieldDeriv (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (Φ : Height → ℝ) (h : Height) :
    PeriodicHeight l →L[ℝ] ℝ :=
  fderiv ℝ (onTorus l fun g => ∫ ω, Φ (flow η d v ξ 0 t g ω) ∂P) (toPeriodic l h)

/-- `|n|²_w = ∬ w(y - z) n(dy) n(dz)` for a functional `n` on `C(𝕋_l)`: `n` is applied to
`z ↦ w^l(y - z)`, and then to the resulting function of `y`.

(2.5) in Section 2. If `n` is integration against a finite measure `m`, this is
`pairing η d v l m m`. -/
def dualEnergy (l : ℝ≥0∞) (n : PeriodicHeight l →L[ℝ] ℝ) : ℝ :=
  n (toPeriodic l fun y => n (toPeriodic l fun z => torusPotential η d v l (y - z)))

/-- `𝔏F(h) = a`: the generator of the height, applied to a function `F` of the full height, has the
value `a` at `h`. This means that `F(H_δ)` is integrable for small `δ > 0` and that
`δ⁻¹(E[F(H_δ) | H_0 = h] - F(h)) → a` as `δ ↓ 0`.

Section 2: "the generator `𝔏` of `H` acts on functions of the full height". -/
def HasGenerator (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (F : Height → ℝ) (h : Height) (a : ℝ) :
    Prop :=
  (∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), Integrable (fun ω => F (flow η d v ξ 0 δ h ω)) P) ∧
  Filter.Tendsto (fun δ : ℝ => δ⁻¹ * ((∫ ω, F (flow η d v ξ 0 δ h ω) ∂P) - F h))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds a)

/-- `m_∞(h) = e^h / ∫_{𝕋_l} e^h`, the limit of the maximiser `m_s(h)` as `s → ∞`, as a probability
measure on the fundamental cell. Used for finite `l > 0` and periodic `h`. -/
def gibbs (l : ℝ≥0∞) (h : Plane → ℝ) : Measure Plane :=
  (volume.restrict (cell l)).withDensity fun y =>
    ENNReal.ofReal (Real.exp (h y) / ∫ x in cell l, Real.exp (h x))

end KPZ
