module

public import YMFlow.Paper.Defs.HS

/-!
# The least energies in a cube (Section 13, x.cubeproblem)

The paper, sections/13-cube.tex:115-143 (Subsection s.cubeproblem). Defined here:
* the space `𝔡_R` of the vector fields of `𝔡(μ)` which vanish outside a set of links and are functions
  of these links (13:117), for any set of links (`InFdOn`) and for the internal links of `[-R,R]⁴`
  (`InFdCube`);
* the energy inner product `⟨𝖷,𝖷'⟩_{𝓗}` and the energy norm (13:119);
* the solution `𝖷_F = 𝓗⁻¹∂F` (13:121) and its orthogonal projection `𝖷_{F,R}` onto `𝔡_R` (13:121), as
  predicates (both are unique almost everywhere, which is a statement);
* the minimum `min_{𝖷 ∈ 𝔡_R} E[|∂*𝖷 - f|² + |d𝖷|²]` of (e.projection) (13:139-141);
* the plaquettes `p_s` and signs `ε_s` of the decomposition of `U^♮_e` used in (e.rootcurl) (13:207-214).
`cgm^D_{m,R}` itself is `leastEnergyIn` (`Flow.cgmDir`); `𝐉_{m,R}` of (e.dualdifference) is
`Flow.Jdefect`. No object `E_G` occurs in the paper.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow

variable {N : ℕ} {L : ℕ+}

section CubeDefs

variable (μ : Measure (Field (Torus L) (SU N)))

/-- `𝖷 ∈ 𝔡_S` (13:117, "the set of vector fields $\mathsf X\in\fd(\mu_m)$ which vanish outside the
internal links of $Y_R$ and are functions of these links", here for any set `S` of links): `𝖷 ∈ 𝔡(μ)`
(`InFd`), `𝖷(U)_e = 0` for `e ∉ S`, and `𝖷` depends only on the links of `S` (Core `DependsOn`). It
is the condition under the infimum of `leastEnergyIn`, without the normalisation. -/
def InFdOn (S : Set (Link (Torus L))) (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : Prop :=
  InFd μ X ∧ (∀ U e, e ∉ S → X U e = 0) ∧ DependsOn X S

/-- `𝖷 ∈ 𝔡_R` (13:117): `InFdOn` for the internal links of the cube `Y_R = [-R,R]⁴` (`internalLinks`,
`centredCubeT`). The paper's space for an integer `R ≥ 2` with `2R + 1 < L/ℓ_m` and `μ = μ_m`. -/
def InFdCube (R : ℕ) (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : Prop :=
  InFdOn μ (internalLinks (centredCubeT R)) X

/-- The energy inner product `⟨𝖷,𝖷'⟩_{𝓗} = ⟨𝖷,𝓗𝖷'⟩` (13:119), by polarisation of the energy (
`hsEnergy`): `(⟨𝖷+𝖷',𝓗(𝖷+𝖷')⟩ - ⟨𝖷-𝖷',𝓗(𝖷-𝖷')⟩)/4`. The paper's inner product for `𝖷, 𝖷' ∈ 𝔡(μ)` and
`IsHSLaw μ`: then both energies are finite and the energy is the quadratic form of (e.hsform). -/
def hsInner (X X' : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : ℝ :=
  ((hsEnergy μ (X + X')).toReal - (hsEnergy μ (X - X')).toReal) / 4

/-- The energy norm `‖𝖷‖_{𝓗} = ⟨𝖷,𝖷⟩_{𝓗}^{1/2}` (13:119), the paper's for `𝖷 ∈ 𝔡(μ)` and `IsHSLaw μ`. -/
def hsNorm (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : ℝ :=
  Real.sqrt (hsEnergy μ X).toReal

/-- `𝖷 = 𝖷_F = 𝓗⁻¹∂F` (13:121, "it is represented by the solution $\mathsf X_F=\cH_m^{-1}\partial F$"):
`IsHSInverse` for the gradient vector field `U ↦ ∂F(U)` (M1 `lieGrad`, 02:106), the classical gradient of the
smooth `F = ρ(V(p))` of 13:115 (for `F ∈ H¹` the gradient is the weak one, `HS.IsWeakGrad`). Unique almost
everywhere. -/
def IsSolutionXF (F : Field (Torus L) (SU N) → ℝ) (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) :
    Prop :=
  IsHSInverse μ (fun U => lieGrad F U) X

/-- `𝖸` is the orthogonal projection of `𝖷` onto `𝔡_S` for the energy inner product (13:121): the law is one of
Section 2.3 (`IsHSLaw`) and `𝖷 ∈ 𝔡(μ)` (`InFd`), so that the energies are finite and `hsInner` is
the inner product (otherwise `hsInner` reads `⊤.toReal = 0`), `𝖸 ∈ 𝔡_S` and
`⟨𝖷 - 𝖸, 𝖹⟩_{𝓗} = 0` for every `𝖹 ∈ 𝔡_S`. -/
def IsHSProjOn (S : Set (Link (Torus L))) (X Y : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : Prop :=
  IsHSLaw μ ∧ InFd μ X ∧ InFdOn μ S Y ∧ ∀ Z, InFdOn μ S Z → hsInner μ (X - Y) Z = 0

/-- `𝖸 = 𝖷_{F,R}` (13:121, "Let $\mathsf X_{F,R}$ be the orthogonal projection of~$\mathsf X_F$ onto~$\fd_R$"):
the orthogonal projection onto `𝔡_R` of a solution `𝖷_F`. Unique almost everywhere. -/
def IsSolutionXFR (F : Field (Torus L) (SU N) → ℝ) (R : ℕ)
    (Y : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) : Prop :=
  ∃ X, IsSolutionXF μ F X ∧ IsHSProjOn μ (internalLinks (centredCubeT R)) X Y

/-- The minimum `min_{𝖷 ∈ 𝔡_S} E[|∂*𝖷 - f|² + |d𝖷|²]` of (e.projection) (13:139-141), an infimum in `ℝ≥0∞`
over `𝖷 ∈ 𝔡_S` and the square integrable witnesses `g = ∂*𝖷`, `G = d𝖷` (unique almost everywhere under
`IsHSLaw μ`, as in `hsEnergy`). Domain: `μ` is a law of Section 2.3
(`IsHSLaw μ`) and `f ∈ L²(μ)` (`MemLp f 2 μ`; 13:141 reads `f = α(F - E_mF)` with the bounded `F`), which
statements reading it assert; there it is the paper's minimum, for `S` the internal links of `Y_R`,
`μ = μ_m` and `f = α(F - E_mF)` (13:135), where it is attained at `𝖷_{f,R}`. -/
def cubeResidual (S : Set (Link (Torus L))) (f : Field (Torus L) (SU N) → ℝ) : ℝ≥0∞ :=
  ⨅ (X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)) (g : Field (Torus L) (SU N) → ℝ)
    (G : Field (Torus L) (SU N) → TwoForm L N)
    (_ : InFdOn μ S X ∧ IsDivergence μ X g ∧ IsExtDeriv X G ∧ MemLp G 2 μ),
    ∫⁻ U, ENNReal.ofReal ((g U - f U) ^ 2 + twoNormSq (G U)) ∂μ

end CubeDefs

/-! ## The plaquettes of a link in the rooted tree gauge (13:207-214, x.rootcomparisons) -/

/-- The plaquettes `p_s` and the signs `ε_s` of `U^♮_e = Π_{s=1}^{n_e} U^♮(p_s)^{ε_s}` (13:207-214) for the link
`e = (z + y, i)` in the tree gauge rooted at `z` (`rootedField`), in coordinates relative to `z`, in the
order of the product: the link moves one step towards the origin in the last direction `i' > i` with
`y_{i'} ≠ 0`; the plaquette spanned by the two steps has its two other links in the tree, and the step
multiplies `U^♮_e` by its holonomy from the lower corner (sign `1`, `y_{i'} < 0`) or by its inverse (sign
`-1`, `y_{i'} > 0`). It stops at a link of the tree (no such `i'`) or after `fuel` steps. -/
def rootSteps : ℕ → Pt ℤ → Dir → List (Plaq ℤ × ℤ)
  | 0, _, _ => []
  | f + 1, y, i =>
    match ([3, 2, 1, 0] : List Dir).find? (fun i' => decide (i < i' ∧ y i' ≠ 0)) with
    | none => []
    | some i' =>
      if h : i < i' then
        if 0 < y i' then ((y - unit i', ⟨(i, i'), h⟩), -1) :: rootSteps f (y - unit i') i
        else ((y, ⟨(i, i'), h⟩), 1) :: rootSteps f (y + unit i') i
      else []

/-- **The decomposition of (e.rootcurl)** (13:211-214): the list of the `(p_s, ε_s)`, `s = 1, …, n_e`, for the
link `e = (z + y, i)` of the torus, with the plaquettes `p_s` as plaquettes of the torus. Every step lowers
`Σ_k |y_k|` by one, so `Σ_k |y_k|` steps reach the tree (`n_e ≤ 3r` for the internal links of `Y_r`). -/
def rootDecomp (z : Pt (Torus L)) (y : Pt ℤ) (i : Dir) : List (Plaq (Torus L) × ℤ) :=
  (rootSteps (∑ k, (y k).natAbs) y i).map fun q => ((z + proj L q.1.1, q.1.2), q.2)

end YMFlow
