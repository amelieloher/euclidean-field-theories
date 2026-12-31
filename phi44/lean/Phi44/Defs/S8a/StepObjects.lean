module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S7b.ConditionalLaw

/-!
# The Gaussian objects of one step (paper, Section 8.2, lines 1786–1812, 1855–1869)

One step goes from the level `m`, of side `b * N'`, to the level `m + 1`, of side `N'` (a convention under which
`m < M` is built into the types). The chain is at the stiffness `ν` and the mass `t` at level `m`, so at the
mass `b²t` at level `m + 1` (line 1659).

* `levelZeroCov b m N ν t = 𝒞_m = J_{0,m} C_m J_{0,m}*` (lines 1661–1665), the covariance of `E_{ν,t}[φ_0 | φ_m]`, a kernel on the
  level zero of the torus of side `N` at level `m`, whose side is `b^(m-0) * N` (`condMean`).
* `stepDecrease b m N' ν t k = D^{(k)}_m = 𝒞_m^k - 𝒞_{m+1}^k` entry by entry (line 1790), on the level zero of side
  `b^(m+1-0) * N'`; `𝒞_m` is moved there by `siteCast` (`b^(m-0) * (b N') = b^(m+1-0) * N'`).
* `stepN b m N' ν t = N_m = -(9/4) ∂⁴ ∑_{x,y} D^{(2)}_m(x,y) (J_{0,m+1}φ')(x)² (J_{0,m+1}φ')(y)²` (line 1794), a tensor at
  level `m + 1` "which does not depend on `φ'`": the fourth derivative of a homogeneous quartic polynomial, taken at `φ' = 0`.
* `stepS b m N' ν t = 𝒮_m = J_{0,m+1}* D^{(3)}_m J_{0,m+1}` (line 1794).
* `betaCoef`, `betaPrimeCoef`: `β_m = -(ν²/6) N̄_m / P̄_{m+1}` and `β'_m = 6ν⁴ 𝗉_{m+1}(𝒮_m)/(-𝗌(∂_ν C_{m+1}⁻¹))`
  (`e.beta`, lines 1797–1800), as functions of `(ν, t)`; the paper evaluates them at `ν = ν_m`, `t = t_m`.
* `contractJ b m N' ν t F = J_m^{(k)} F` (line 1812): every index of `F` contracted with `J_m(y, ·)`
  (`contract`).
* The decomposition of lines 1855–1869 at level `m` (side `N`): `massQuad = Q_1 = ½⟨φ, ∂_t C_m⁻¹ φ⟩`,
  `refQuad = ½⟨φ, C_m⁻¹ φ⟩`, `quarticPart = V_4 = (ν²g/4) ∑_x (h(x)⁴ - 6𝒞_m(x,x) h(x)²)` with `h = J_{0,m}φ`,
  `expandRemainder H = V_r` of Lemma 8.5 (`H - H(0) - ½⟨φ, C_m⁻¹φ⟩ - V_4`), `stepVr = V_r` of line 1863 (the `V_r` of
  Lemma 8.5 for `H - V_2`), and `stepV = V = V_2 + V_4 + V_r = H - H(0) - ½⟨φ, C_m⁻¹φ⟩`.
* `interpEnergy s = ½⟨φ, C_m⁻¹φ⟩ + sV`: the law of line 1867 is `conditionalLaw b (interpEnergy …) φ'`, the
  paper's `E_s[·|φ']`.

Domains. The inverses, the conditional laws and the denominators `P̄_{m+1}`, `-𝗌(∂_ν C_{m+1}⁻¹)` are literal
formulas here; the statements that read them conclude the positivity of the matrices and denominators and the integrability of
the densities (`StepKernels.Stmt`, `GaussianStepTerms.Stmt`, `InterpolatedStep.Stmt`, `OneStep.partA.Stmt`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Phi44

/-- The bijection between the sites of two tori with equal sides. -/
def siteCast {n n' : ℕ} (h : n = n') : TorusSite n ≃ TorusSite n' := Equiv.cast (congrArg TorusSite h)

/-- The level zero of the torus whose level `m` has side `b * N'` is the level zero of the torus whose level `m + 1` has side
`N'`. -/
theorem levelZero_side_eq (b m N' : ℕ) : b ^ (m - 0) * (b * N') = b ^ (m + 1 - 0) * N' := by
  simp only [Nat.sub_zero, pow_succ]; ring

variable (b : ℕ) [NeZero b]

section Level

variable (m N : ℕ) [NeZero N] (ν t : ℝ)

/-- `𝒞_m = J_{0,m} C_m(ν, t) J_{0,m}*` (paper lines 1661–1665), the covariance of `E_{ν,t}[φ_0 | φ_m]`, on the level zero (side
`b^(m-0) * N`) of the torus of side `N` at level `m`. -/
noncomputable def levelZeroCov : Matrix (TorusSite (b ^ (m - 0) * N)) (TorusSite (b ^ (m - 0) * N)) ℝ :=
  condMean b 0 m N ν t * refCov b m N ν t * (condMean b 0 m N ν t)ᵀ

/-- `Q_1(φ) = ½⟨φ, ∂_t C_m⁻¹ φ⟩` (paper line 1859). -/
noncomputable def massQuad (φ : TorusField N) : ℝ := 1 / 2 * (φ ⬝ᵥ (refInvDerivT b m N ν t *ᵥ φ))

/-- `½⟨φ, C_m⁻¹(ν, t) φ⟩`. -/
noncomputable def refQuad (φ : TorusField N) : ℝ := 1 / 2 * (φ ⬝ᵥ ((refCov b m N ν t)⁻¹ *ᵥ φ))

/-- The quartic term `(ν²g/4) ∑_x ((J_{0,m}φ)(x)⁴ - 6𝒞_m(x,x)(J_{0,m}φ)(x)²)` (paper lines 1825, 1859: `V_4`). -/
noncomputable def quarticPart (g : ℝ) (φ : TorusField N) : ℝ :=
  ν ^ 2 * g / 4 * ∑ x, ((condMean b 0 m N ν t *ᵥ φ) x ^ 4 -
    6 * levelZeroCov b m N ν t x x * (condMean b 0 m N ν t *ᵥ φ) x ^ 2)

/-- `V_r = H - H(0) - ½⟨φ, C_m⁻¹φ⟩ - V_4` of Lemma 8.5 (paper line 1825), for the stiffness `ν`, the mass `t` and the
coupling `g` of the coordinates. -/
noncomputable def expandRemainder (g : ℝ) (H : TorusField N → ℝ) (φ : TorusField N) : ℝ :=
  H φ - H 0 - refQuad b m N ν t φ - quarticPart b m N ν t g φ

/-- `V_r = H - H(0) - ½⟨φ, C_m⁻¹φ⟩ - V_2 - V_4` with `V_2 = ν r Q_1` (paper lines 1863–1865): the `V_r` of Lemma 8.5 for the
energy
`H - V_2`. -/
noncomputable def stepVr (r g : ℝ) (H : TorusField N → ℝ) : TorusField N → ℝ :=
  expandRemainder b m N ν t g (fun φ => H φ - ν * r * massQuad b m N ν t φ)

/-- `V = V_2 + V_4 + V_r = H - H(0) - ½⟨φ, C_m⁻¹φ⟩` (paper line 1865). -/
noncomputable def stepV (H : TorusField N → ℝ) (φ : TorusField N) : ℝ :=
  H φ - H 0 - refQuad b m N ν t φ

/-- The energy `½⟨φ, C_m⁻¹φ⟩ + sV(φ)` of the interpolating law `E_s[·|φ']` (paper line 1867). -/
noncomputable def interpEnergy (H : TorusField N → ℝ) (s : ℝ) (φ : TorusField N) : ℝ :=
  refQuad b m N ν t φ + s * stepV b m N ν t H φ

end Level

section Step

variable (m N' : ℕ) [NeZero N'] (ν t : ℝ)

/-- `D^{(k)}_m(x, y) = 𝒞_m(x, y)^k - 𝒞_{m+1}(x, y)^k` (paper line 1790), with `𝒞_m` at `(ν, t)` and `𝒞_{m+1}` at `(ν, b²t)`, on
the level zero (side `b^(m+1-0) * N'`). -/
noncomputable def stepDecrease (k : ℕ) : Matrix (TorusSite (b ^ (m + 1 - 0) * N')) (TorusSite (b ^ (m + 1 - 0) * N')) ℝ :=
  Matrix.of fun x y =>
    levelZeroCov b m (b * N') ν t ((siteCast (levelZero_side_eq b m N')).symm x)
        ((siteCast (levelZero_side_eq b m N')).symm y) ^ k -
      levelZeroCov b (m + 1) N' ν ((b : ℝ) ^ 2 * t) x y ^ k

/-- `N_m = -(9/4) ∂⁴ ∑_{x,y} D^{(2)}_m(x,y) (J_{0,m+1}φ')(x)² (J_{0,m+1}φ')(y)²` (paper line 1794), a tensor with four
indices at level `m + 1`; the polynomial is homogeneous of degree four, so the derivative does not depend on `φ'` and is
taken at `φ' = 0`. -/
noncomputable def stepN (xs : Fin 4 → TorusSite N') : ℝ :=
  -(9 / 4) * derivEntry 4 (fun φ' : TorusField N' =>
      ∑ x, ∑ y, stepDecrease b m N' ν t 2 x y * (condMean b 0 (m + 1) N' ν ((b : ℝ) ^ 2 * t) *ᵥ φ') x ^ 2 *
        (condMean b 0 (m + 1) N' ν ((b : ℝ) ^ 2 * t) *ᵥ φ') y ^ 2) 0 xs

/-- `𝒮_m = J_{0,m+1}* D^{(3)}_m J_{0,m+1}` (paper line 1794), a matrix at level `m + 1`. -/
noncomputable def stepS : Matrix (TorusSite N') (TorusSite N') ℝ :=
  (condMean b 0 (m + 1) N' ν ((b : ℝ) ^ 2 * t))ᵀ * stepDecrease b m N' ν t 3 *
    condMean b 0 (m + 1) N' ν ((b : ℝ) ^ 2 * t)

/-- The first coefficient of the flow, `β_m = -(ν²/6) N̄_m / P̄_{m+1}` (`e.beta`, paper lines 1797–1800). -/
noncomputable def betaCoef : ℝ :=
  -(ν ^ 2 / 6) * tensorTotal (stepN b m N' ν t) / tensorTotal (quarticProfile b (m + 1) N' ν ((b : ℝ) ^ 2 * t))

/-- The second coefficient of the flow, `β'_m = 6ν⁴ 𝗉_{m+1}(𝒮_m)/(-𝗌(∂_ν C_{m+1}⁻¹))` (`e.beta`, paper lines 1797–1800), with
`𝗉_{m+1}` and `C_{m+1}` at `(ν, b²t)`. -/
noncomputable def betaPrimeCoef : ℝ :=
  6 * ν ^ 4 * shapeDefect b (m + 1) N' ν ((b : ℝ) ^ 2 * t) (stepS b m N' ν t) /
    -secondMoment (refInvDerivNu b (m + 1) N' ν ((b : ℝ) ^ 2 * t))

/-- `J_m^{(k)} F`: every index `y` of the tensor `F` at level `m` contracted with `J_m(y, ·)` (paper line 1812). -/
noncomputable def contractJ {k : ℕ} (F : (Fin k → TorusSite (b * N')) → ℝ) (ys : Fin k → TorusSite N') : ℝ :=
  contract (fun _ => refJ b m N' ν t) F ys

end Step

end Phi44
