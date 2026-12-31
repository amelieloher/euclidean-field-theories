module

public import YMFlow.Defs.Measure
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# The block average: random choices, noise, the law of the next field; the linear map `T + ∇ψ`

sections/02-construction.tex:10-14: "The *block average of $U$ with parameter~$\gamma$* is the random field $V$
on the coarse torus given by $V_e\coloneqq\zeta_e\,Q_e(U,\omega)$. Here $\zeta=(\zeta_e)$ and
$\omega=(\omega_z)$ are independent of each other and of~$U$. The variables $\zeta_e\in\SU$, one for
each link~$e$ of the coarse torus, are independent with density proportional to
$\exp(-\gamma\rho(\zeta_e))$ with respect to Haar measure. The variables~$\omega_z$, one for each point
and each link~$z$ of the coarse torus, are independent and uniform on~$[0,1]$."
sections/02-construction.tex:26-30 (part (iv) of Axiom a.average): "$(TA)_{(y,i)}\coloneqq\sum_{z}w(z)
\sum_{j=0}^{b-1}A_{(by+z+je_i,\,i)}$. The weight $w$ is the law of the sum of $r$ independent uniform
points of the cube $\{-\nf{(b-1)}2,\ldots,\nf{(b-1)}2\}^4$".
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow

variable {N : ℕ}

/-- The indices of the random choices: the points and the links of the coarse torus
(sections/02-construction.tex:14). -/
abbrev Site (Lc : ℕ+) := Pt (Torus Lc) ⊕ Link (Torus Lc)

/-- The position of an index: the point itself, or the base point of the link; used for the distance in
(i) (sections/02-construction.tex:20, "the variables~$\omega_z$ within distance $R_0b$ of the link~$e$"). -/
def Site.base {Lc : ℕ+} : Site Lc → Pt (Torus Lc)
  | .inl y => y
  | .inr l => l.1

/-- The random choices `ω = (ω_z)`, with values in `[0,1]` (sections/02-construction.tex:14). -/
abbrev Ω (Lc : ℕ+) := Site Lc → unitInterval

/-- The law of the random choices: independent and uniform on `[0,1]` (sections/02-construction.tex:14). -/
def omegaLaw (Lc : ℕ+) : Measure (Ω Lc) := Measure.pi fun _ => volume

/-- The law of one noise variable `ζ_e`: density proportional to `exp(-γ ρ(ζ))` with respect to Haar
measure (sections/02-construction.tex:14). The normaliser lies in `(0, ∞)` for every real `γ`
(`isProbabilityMeasure_noiseLaw` in `lean/tests/Tests.lean`); the flow uses `γ = β_m > 0`. -/
def noiseLaw (N : ℕ) (γ : ℝ) : Measure (SU N) :=
  let w : SU N → ENNReal := fun V => ENNReal.ofReal (Real.exp (-γ * rho V))
  ((∫⁻ V, w V ∂haarSU N)⁻¹) • (haarSU N).withDensity w

/-- The law of the noise field `ζ`, independent over the coarse links (sections/02-construction.tex:14). -/
def noiseField (N : ℕ) (Lc : ℕ+) (γ : ℝ) : Measure (Field (Torus Lc) (SU N)) :=
  Measure.pi fun _ => noiseLaw N γ

/-- The law of the block average with parameter `γ` of a random field with law `μ` on the torus of
side `Lf = b Lc`, for given measurable functions `Q` (sections/02-construction.tex:10-18): the image of
`μ ⊗ noise ⊗ choices` under `(U, ζ, ω) ↦ (ζ_e Q_e(U, ω))_e`. The proof `_hQ` that `Q` is jointly
measurable is an argument, so that the law is formed only for measurable `Q`; then the map is
measurable and the image is a genuine image measure (`isProbabilityMeasure_blockLaw` in
`lean/tests/Tests.lean`), not Mathlib's value `0` for a map which is not almost everywhere
measurable. -/
def blockLaw {b : ℕ} {Lc Lf : ℕ+} (_h : (Lf : ℕ) = b * Lc)
    (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N))
    (_hQ : Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q p.1 p.2) (γ : ℝ)
    (μ : Measure (Field (Torus Lf) (SU N))) : Measure (Field (Torus Lc) (SU N)) :=
  (μ.prod ((noiseField N Lc γ).prod (omegaLaw Lc))).map
    fun p => fun e => p.2.1 e * Q p.1 p.2.2 e

/-! ## The linear map `A ↦ T A + ∇ψ_A` (part (iv) of Axiom a.average) -/

/-- The cube `{-(b-1)/2, …, (b-1)/2}⁴` of points of `ℤ⁴` (sections/02-construction.tex:30), with
integer division. It is used only for the block factor of a construction, an odd `b ≥ 3`, where it
has `b⁴` points; the formula is defined for every natural number `b`. -/
def centredCube (b : ℕ) : Finset (Pt ℤ) :=
  Fintype.piFinset fun _ : Dir => Finset.Icc (-(((b : ℤ) - 1) / 2)) (((b : ℤ) - 1) / 2)

/-- The linear map `T` of part (iv) of Axiom a.average: `(T A)_(y,i) = ∑_z w(z) ∑_{j<b} A_(by+z+je_i, i)`
(sections/02-construction.tex:28), with `w` the law of the sum of `r` independent uniform points
`c_1, …, c_r` of the cube (sections/02-construction.tex:30), written as the average over
`(c_1, …, c_r)`. It is used only for the block factor `b` (odd, `b ≥ 3`) and the number `r ≥ 4` of a
construction; the formula is defined for all natural numbers `b`, `r`. -/
def Tmap (b r : ℕ) (A : Field ℤ (Lie N)) (e : Link ℤ) : Lie N :=
  ((centredCube b).card : ℝ)⁻¹ ^ r •
    ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), ∑ j ∈ Finset.range b,
      A (coarseZ b e.1 + ∑ k, c k + (j : ℤ) • unit e.2, e.2)

/-- The correction `ψ_A(y) = ∑_f ψ(f) A_{f + by}`, the sum over the links `f` within distance `R₀ b` of
the origin: a linear function of the variables of `A` within distance `R₀ b` of `by`
(sections/02-construction.tex:26), given by one real kernel `ψ` for all `y` and acting in the same
way on each component. It is used only with the parameters of a construction. -/
def psiMap (b R₀ : ℕ) (ψ : Link ℤ → ℝ) (A : Field ℤ (Lie N)) (y : Pt ℤ) : Lie N :=
  ∑ f ∈ ballLinks (R₀ * b), ψ f • A (f.1 + coarseZ b y, f.2)

/-- The derivative of the block average at the flat field, `A ↦ T A + ∇ψ_A`:
`(T A + ∇ψ_A)_(y,i) = (T A)_(y,i) + ψ_A(y + e_i) - ψ_A(y)` (sections/02-construction.tex:26). It is
used only with the parameters of a construction (odd `b ≥ 3`, `r ≥ 4`); the formula is defined for
all natural numbers `b`, `r`, `R₀`. -/
def Tbar (b r R₀ : ℕ) (ψ : Link ℤ → ℝ) (A : Field ℤ (Lie N)) (e : Link ℤ) : Lie N :=
  Tmap b r A e + (psiMap b R₀ ψ A e.tgt - psiMap b R₀ ψ A e.1)

end YMFlow
